/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Units
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.LocalField.Units.ContinuousHom
import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous characters of $`\mathbb{Q}_p^x`

Every $`x \in \mathbb{Q}_p^x` is uniquely $`x = p^v(x) u` with $`u \in \mathbb{Z}_p^x`. The unit
part $`u = x |x|`, where $`|x| = p^{-v(x)}` is the normalized absolute value, is the continuous
character

```
x ↦ x |x| : ℚ_pˣ → ℤ_pˣ                (`TauCeti.padicUnitPart p`),
```

written $`x|x|` by Colmez. It sends $`p` to $`1` and is the identity on $`\mathbb{Z}_p^x`. Under
local class field theory normalized by geometric Frobenius it corresponds to the cyclotomic
character.

Consequently a continuous character $`\delta : \mathbb{Q}_p^x \to G` with values in a commutative
topological group $`G` is determined by $`\delta(p)` and by its restriction to $`\mathbb{Z}_p^x`,
and every such pair occurs:

```
δ = μ_{δ(p)} · (δ|_{ℤ_pˣ} ∘ x|x|),     (ℚ_pˣ →ₜ* G) ≃* G × (ℤ_pˣ →ₜ* G),
```

where $`\mu_a` is the unramified character $`x \mapsto a^v(x)`
({name}`TauCeti.unramifiedCharacter`). This is Colmez's description of the character group
$`\hat{T}(\Lambda)` of $`\mathbb{Q}_p^x` with values in the units $`G = \Lambda^x` of a commutative
topological ring $`\Lambda`, where the second factor is the weight space
{name (scope := "TauCeti.NumberTheory.Padics.WeightSpace.Basic")}`TauCeti.WeightSpace`
of $`p` and $`\Lambda`.
Commutativity of $`G` is needed for the product of two characters to be a character.

## Main definitions

* {forward}`TauCeti.padicIntUnitsInclusion` $`p`: the inclusion $`\mathbb{Z}_p^x \to \mathbb{Q}_p^x`
  as a continuous homomorphism.
* {forward}`TauCeti.padicUnitPart` $`p`: the character $`x \mapsto x |x|` of $`\mathbb{Q}_p^x` with
  values in $`\mathbb{Z}_p^x`.
* {forward}`TauCeti.padicUnitsCharacterEquiv` $`p` $`G`: the splitting a multiplicative isomorphism
  between the continuous homomorphisms $`\mathbb{Q}_p^x \to G` and $`G \times {}`(continuous
  homomorphisms $`\mathbb{Z}_p^x \to G`), $`\delta \mapsto (\delta(p), \delta|_{\mathbb{Z}_p^x})`.

## Main results

* {forward}`TauCeti.padicUnitPart_apply_of_eq`: if $`x = p^k u` with $`u \in \mathbb{Z}_p^x`, then
  $`x |x| = u`.
* {forward}`TauCeti.coe_eq_zpow_valuation_mul_padicUnitPart`: $`x = p^v(x) \cdot x |x|`, and its
  form {forward}`TauCeti.padicPrimeUnit_zpow_mul_padicIntUnitsInclusion_padicUnitPart` in
  $`\mathbb{Q}_p^x`.
* {forward}`TauCeti.padicUnits_hom_ext`: a homomorphism out of $`\mathbb{Q}_p^x` is determined by
  its value at $`p` and its restriction to $`\mathbb{Z}_p^x`.
* {forward}`ContinuousMonoidHom.eq_unramifiedCharacter_mul_comp_padicUnitPart`:
  $`\delta = \mu_{\delta(p)} \cdot (\delta|_{\mathbb{Z}_p^x} \circ x|x|)`.
* {forward}`ContinuousMonoidHom.eq_padicIntUnitsInclusion_comp_padicUnitPart`: a continuous
  homomorphism from a compact monoid into $`\mathbb{Q}_p^x` factors through its unit-part character.

## References

* P. Colmez, _Représentations de $`\operatorname{GL}_2(\mathbb{Q}_p)` et
  $`(\varphi, \Gamma)`-modules_, Astérisque 330 (2010), Introduction §1.
* P. Colmez, _Représentations triangulines de dimension 2_, Astérisque 319 (2008), §0.1.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- The inclusion $`\mathbb{Z}_p^x \to \mathbb{Q}_p^x` of the units of the {lean}`p`-adic integers,
as a continuous homomorphism. -/
def padicIntUnitsInclusion : ℤ_[p]ˣ →ₜ* ℚ_[p]ˣ :=
  ⟨Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom,
    Continuous.units_map _ continuous_subtypeVal⟩

variable {p}

/-- The inclusion $`\mathbb{Z}_p^x \to \mathbb{Q}_p^x` is the identity on underlying {lean}`p`-adic
numbers. -/
@[simp]
theorem coe_padicIntUnitsInclusion_apply (u : ℤ_[p]ˣ) :
    ((padicIntUnitsInclusion p u : ℚ_[p]ˣ) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) :=
  (rfl)

variable (p) in
/-- *Colmez's character $`x|x|`*: the unit part $`x |x| = x p^{-v(x)}` of $`x \in \mathbb{Q}_p^x`,
as a continuous character $`\mathbb{Q}_p^x \to \mathbb{Z}_p^x`. It sends {lean}`p` to $`1` and is
the identity on $`\mathbb{Z}_p^x` ({forward}`TauCeti.padicUnitPart_apply_of_eq`). -/
def padicUnitPart : ℚ_[p]ˣ →ₜ* ℤ_[p]ˣ where
  toFun x := PadicInt.mkUnits ((PadicInt.norm_coe _).trans (Padic.norm_unitPart x.ne_zero))
  map_one' := Units.ext <| PadicInt.ext <| by simp
  map_mul' x y := Units.ext <| PadicInt.ext <| by
    simp only [Units.val_mul, PadicInt.coe_mul, PadicInt.mkUnits_eq, Padic.coe_unitPart,
      Padic.valuation_mul x.ne_zero y.ne_zero, neg_add,
      zpow_add₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℚ_[p]) ≠ 0)]
    ring
  continuous_toFun := by
    refine Units.isOpenEmbedding_val.isEmbedding.continuous_iff.2 <|
      PadicInt.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 ?_
    exact (Units.continuous_val.mul
      ((continuous_of_discreteTopology (f := fun n : ℤ ↦ (p : ℚ_[p]) ^ (-n))).comp
        Padic.continuous_valuation_units)).congr fun x ↦
      ((PadicInt.mkUnits_eq _).trans (Padic.coe_unitPart _)).symm

/-- The unit part of {lean}`x` is $`x p^{-v(x)}`. -/
@[simp]
theorem coe_padicUnitPart_apply (x : ℚ_[p]ˣ) :
    ((padicUnitPart p x : ℤ_[p]) : ℚ_[p]) = x * (p : ℚ_[p]) ^ (-(x : ℚ_[p]).valuation) :=
  (PadicInt.mkUnits_eq ((PadicInt.norm_coe _).trans (Padic.norm_unitPart x.ne_zero))).trans
    (Padic.coe_unitPart _)

/-- On nonzero {lean}`p`-adic numbers, the unit part {name}`TauCeti.padicUnitPart` is the total unit
part {name}`Padic.unitPart`. -/
theorem coe_padicUnitPart_eq_unitPart (x : ℚ_[p]ˣ) :
    ((padicUnitPart p x : ℤ_[p]ˣ) : ℤ_[p]) = Padic.unitPart (x : ℚ_[p]) :=
  PadicInt.ext ((coe_padicUnitPart_apply x).trans (Padic.coe_unitPart _).symm)

/-- *Every nonzero {lean}`p`-adic number is $`p^v(x)` times its unit part.* -/
theorem coe_eq_zpow_valuation_mul_padicUnitPart (x : ℚ_[p]ˣ) :
    (x : ℚ_[p]) = (p : ℚ_[p]) ^ (x : ℚ_[p]).valuation * (padicUnitPart p x : ℤ_[p]) := by
  rw [coe_padicUnitPart_apply, ← Padic.coe_unitPart]
  exact Padic.eq_zpow_valuation_mul_unitPart _

/-- *The unit part of $`p^k u` is {lean}`u`.* In particular $`x|x|` sends {lean}`p` to $`1` and is
the identity on $`\mathbb{Z}_p^x`. -/
theorem padicUnitPart_apply_of_eq {x : ℚ_[p]ˣ} {k : ℤ} {u : ℤ_[p]ˣ}
    (hx : (x : ℚ_[p]) = (p : ℚ_[p]) ^ k * (u : ℤ_[p])) : padicUnitPart p x = u := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Units.ext <| PadicInt.ext ?_
  rw [coe_padicUnitPart_apply, Padic.valuation_eq_of_eq_zpow_mul hx, hx, zpow_neg]
  field_simp

/-- $`x|x|` sends {lean}`p` to $`1`. -/
@[simp]
theorem padicUnitPart_padicPrimeUnit : padicUnitPart p (padicPrimeUnit p) = 1 :=
  padicUnitPart_apply_of_eq (k := 1) (by simp)

/-- $`x|x|` is the identity on $`\mathbb{Z}_p^x`. -/
@[simp]
theorem padicUnitPart_padicIntUnitsInclusion (u : ℤ_[p]ˣ) :
    padicUnitPart p (padicIntUnitsInclusion p u) = u :=
  padicUnitPart_apply_of_eq (k := 0) (by simp)

/-- *Every $`x \in \mathbb{Q}_p^x` is $`p^v(x)` times its unit part*, as an identity in
$`\mathbb{Q}_p^x`. -/
theorem padicPrimeUnit_zpow_mul_padicIntUnitsInclusion_padicUnitPart (x : ℚ_[p]ˣ) :
    padicPrimeUnit p ^ (x : ℚ_[p]).valuation * padicIntUnitsInclusion p (padicUnitPart p x) =
      x :=
  Units.ext <| by simpa using (coe_eq_zpow_valuation_mul_padicUnitPart x).symm

/-- Multiplying by a unit of $`\mathbb{Z}_p` does not change the valuation. -/
theorem valuation_coe_padicIntUnitsInclusion_mul (u : ℤ_[p]ˣ) (x : ℚ_[p]ˣ) :
    ((padicIntUnitsInclusion p u * x : ℚ_[p]ˣ) : ℚ_[p]).valuation = (x : ℚ_[p]).valuation := by
  simp [PadicInt.valuation_eq_zero_of_isUnit u.isUnit]

/-- The unramified character $`\mu_a` of $`\mathbb{Q}_p^x` is trivial on $`\mathbb{Z}_p^x`. -/
theorem unramifiedCharacter_padicIntUnitsInclusion {G : Type*} [Group G] [TopologicalSpace G]
    (a : G) (u : ℤ_[p]ˣ) : unramifiedCharacter ℚ_[p] a (padicIntUnitsInclusion p u) = 1 := by
  simp [PadicInt.valuation_eq_zero_of_isUnit u.isUnit]

/-- *Homomorphisms out of $`\mathbb{Q}_p^x`.* A homomorphism from $`\mathbb{Q}_p^x` to a monoid is
determined by its value at {lean}`p` and its restriction to $`\mathbb{Z}_p^x`. -/
theorem padicUnits_hom_ext {M : Type*} [Monoid M] {f g : ℚ_[p]ˣ →* M}
    (hp : f (padicPrimeUnit p) = g (padicPrimeUnit p))
    (hu : ∀ u : ℤ_[p]ˣ, f (padicIntUnitsInclusion p u) = g (padicIntUnitsInclusion p u)) :
    f = g := by
  -- Pass to the units of `M`, where integer powers make sense.
  suffices f.toHomUnits = g.toHomUnits from
    MonoidHom.ext fun x ↦ congrArg Units.val (DFunLike.congr_fun this x)
  ext1 x
  rw [← padicPrimeUnit_zpow_mul_padicIntUnitsInclusion_padicUnitPart x, map_mul, map_mul,
    map_zpow, map_zpow]
  exact congr_arg₂ (· ^ _ * ·) (Units.ext hp) (Units.ext (hu _))

end TauCeti

namespace ContinuousMonoidHom

open TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- A continuous homomorphism from a compact monoid into the p-adic field units takes values
in the integral units. It factors through its unit-part character. -/
theorem eq_padicIntUnitsInclusion_comp_padicUnitPart {M : Type*} [Monoid M] [TopologicalSpace M]
    [CompactSpace M] (ψ : M →ₜ* ℚ_[p]ˣ) :
    ψ = (padicIntUnitsInclusion p).comp ((padicUnitPart p).comp ψ) := by
  refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
  have hv : (normalizedValuation ℚ_[p] (ψ g)).toAdd = 0 :=
    congrArg Multiplicative.toAdd (ψ.normalizedValuation_apply_eq_one_of_compactSpace g)
  rw [Padic.toAdd_normalizedValuation_eq_valuation] at hv
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply]
  rw [coe_eq_zpow_valuation_mul_padicUnitPart (ψ g), hv, zpow_zero, one_mul,
    coe_padicIntUnitsInclusion_apply]

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [ContinuousMul G]

/-- *Decomposition of a character of $`\mathbb{Q}_p^x`.* A continuous character {lean}`δ` of
$`\mathbb{Q}_p^x` is the product of the unramified character of $`\delta(p)` and its restriction to
$`\mathbb{Z}_p^x` composed with $`x|x|`: $`\delta(x) = \delta(p)^v(x) \cdot \delta(x |x|)`. -/
theorem eq_unramifiedCharacter_mul_comp_padicUnitPart (δ : ℚ_[p]ˣ →ₜ* G) :
    δ = unramifiedCharacter ℚ_[p] (δ (padicPrimeUnit p)) *
      (δ.comp (padicIntUnitsInclusion p)).comp (padicUnitPart p) := by
  refine ContinuousMonoidHom.toMonoidHom_injective <| padicUnits_hom_ext ?_ fun u ↦ ?_
  · simp
  · simp [PadicInt.valuation_eq_zero_of_isUnit u.isUnit]

end ContinuousMonoidHom

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G] [TopologicalSpace G] [ContinuousMul G]

variable (p G) in
/-- *Colmez's description of the characters of $`\mathbb{Q}_p^x`.* A continuous character of
$`\mathbb{Q}_p^x` with values in a commutative topological group {lean}`G` is the same as a pair of
an element $`\delta(p) \in G` and a continuous character $`\delta|_{\mathbb{Z}_p^x}` of
$`\mathbb{Z}_p^x`; the inverse sends $`(a, \kappa)` to $`\mu_a \cdot (\kappa \circ x|x|)`. For
$`G = \Lambda^x` the second factor is the weight space
{name (scope := "TauCeti.NumberTheory.Padics.WeightSpace.Basic")}`TauCeti.WeightSpace`
of $`p` and $`\Lambda`. -/
def padicUnitsCharacterEquiv : (ℚ_[p]ˣ →ₜ* G) ≃* G × (ℤ_[p]ˣ →ₜ* G) where
  toFun δ := (δ (padicPrimeUnit p), δ.comp (padicIntUnitsInclusion p))
  invFun aκ := unramifiedCharacter ℚ_[p] aκ.1 * aκ.2.comp (padicUnitPart p)
  left_inv δ := δ.eq_unramifiedCharacter_mul_comp_padicUnitPart.symm
  right_inv aκ := by
    refine Prod.ext (by simp) (ContinuousMonoidHom.ext fun u ↦ ?_)
    simp [PadicInt.valuation_eq_zero_of_isUnit u.isUnit]
  map_mul' δ δ' := Prod.ext rfl (ContinuousMonoidHom.ext fun _ ↦ rfl)

/-- The first component of {name}`TauCeti.padicUnitsCharacterEquiv` is the value at {lean}`p`. -/
@[simp]
theorem padicUnitsCharacterEquiv_apply_fst (δ : ℚ_[p]ˣ →ₜ* G) :
    (padicUnitsCharacterEquiv p G δ).1 = δ (padicPrimeUnit p) :=
  (rfl)

/-- The second component of {name}`TauCeti.padicUnitsCharacterEquiv` is the restriction to
$`\mathbb{Z}_p^x`. -/
@[simp]
theorem padicUnitsCharacterEquiv_apply_snd (δ : ℚ_[p]ˣ →ₜ* G) :
    (padicUnitsCharacterEquiv p G δ).2 = δ.comp (padicIntUnitsInclusion p) :=
  (rfl)

/-- The inverse of {name}`TauCeti.padicUnitsCharacterEquiv` sends $`(a, \kappa)` to
$`\mu_a \cdot (\kappa \circ x|x|)`. -/
@[simp]
theorem padicUnitsCharacterEquiv_symm_apply (aκ : G × (ℤ_[p]ˣ →ₜ* G)) :
    (padicUnitsCharacterEquiv p G).symm aκ =
      unramifiedCharacter ℚ_[p] aκ.1 * aκ.2.comp (padicUnitPart p) :=
  (rfl)

end TauCeti
