/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Basic
public import TauCeti.NumberTheory.Padics.WeightSpace.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Prod
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import TauCeti.RingTheory.Norm.Congruence
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.CompactOpen
import scripts.DocRoles

set_option doc.verso true

/-!
# Geometric and arithmetic Hilbert weights and the inverse-norm pullback

Let $`K` be a number field, $`p` a prime, and
$`O_p = \mathbb{Z}_p \otimes_{\mathbb{Z}} \mathcal{O} K` the integral $`p`-adic algebra
({name}`TauCeti.NumberField.PadicIntegralAlgebra` applied to $`K` and $`p`). For any topological
monoid $`R`:

* a *geometric weight* over $`R` is a continuous character $`\kappa` from $`O_p^\times` to
  $`R^\times` ({name}`TauCeti.NumberField.PadicIntegralAlgebra.GeometricWeight` applied to $`K`,
  $`p` and $`R`);
* an *arithmetic weight* over $`R` is a continuous character $`\chi` from
  $`O_p^\times \times \mathbb{Z}_p^\times` to $`R^\times`
  ({name}`TauCeti.NumberField.PadicIntegralAlgebra.ArithmeticWeight` applied to $`K`, $`p` and
  $`R`).

When $`R` is a commutative topological monoid with continuous multiplication, arithmetic weights
correspond multiplicatively to pairs $`(w, t)` of a geometric weight $`w` from $`O_p^\times` to
$`R^\times` and a central weight $`t` from $`\mathbb{Z}_p^\times` to $`R^\times`, via
{name}`ContinuousMonoidHom.coprod` and {name}`ContinuousMonoidHom.coprodEquiv`.

The norm $`N_p : O_p \to \mathbb{Z}_p` is continuous for the module topology
({name (scope := "TauCeti.Topology.Algebra.Algebra.Norm")}`TauCeti.continuous_algebraNorm`), so it
induces a continuous homomorphism
{name}`TauCeti.NumberField.PadicIntegralAlgebra.normUnitsContinuous` from
$`O_p^\times` to $`\mathbb{Z}_p^\times` preserving the principal unit filtrations
({name (full := TauCeti.NumberField.PadicIntegralAlgebra.normUnitsContinuous_mem_unitsPrincipal)}`normUnitsContinuous_mem_unitsPrincipal`).
The *inverse-norm group homomorphism*
({forward}`TauCeti.NumberField.PadicIntegralAlgebra.inverseNormHom` applied to $`K` and $`p`) is

```
O_pˣ →ₜ* O_pˣ × ℤ_pˣ,      x ↦ (x ^ 2, N_p(x)⁻¹).
```

Precomposing an arithmetic weight $`\chi` with
{forward (full := TauCeti.NumberField.PadicIntegralAlgebra.inverseNormHom)}`inverseNormHom` applied
to $`K` and $`p` defines the continuous *weight pullback*
{forward}`TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback`, which, applied to $`K`,
$`p` and $`R`, is a continuous homomorphism from
{forward}`TauCeti.NumberField.PadicIntegralAlgebra.ArithmeticWeight` to
{forward}`TauCeti.NumberField.PadicIntegralAlgebra.GeometricWeight` (both applied to $`K`, $`p` and
$`R`). On a pair $`(w, t)` it produces the geometric weight

```
κ(x) = w(x) ^ 2 · t(N_p(x))⁻¹      (`inverseNormPullback_coprod`).
```

After extending scalars to a characteristic-zero topological field $`E` over $`\mathbb{Z}_p` in
which $`K` splits, every embedding (ring homomorphism) $`\sigma` from $`K` to $`E` lifts
continuously to a character of $`O_p^x`
({name (full := TauCeti.NumberField.PadicIntegralAlgebra.liftUnitsHom)}`liftUnitsHom`), giving the
*algebraic weights* $`x \mapsto \prod_{\sigma} \sigma(x)^k_{\sigma}`
({forward (full := TauCeti.NumberField.PadicIntegralAlgebra.algebraicWeight)}`algebraicWeight`). The
norm character is the parallel algebraic weight with exponent $`1`
({forward (full := TauCeti.NumberField.PadicIntegralAlgebra.algebraicWeight_const)}`algebraicWeight_const`),
so pulling back an algebraic arithmetic pair $`(a_{\sigma}, v)` yields the algebraic geometric
weight with exponents $`2 a_{\sigma} - v`
({forward (full := TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback_coprod_algebraicWeight)}`inverseNormPullback_coprod_algebraicWeight`).

On a global unit $`\eta \in (\mathcal{O} K)^x` of norm $`1` — in particular on every totally
positive unit
({forward (full := TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback_coprod_unitsMap_algebraMap_of_isTotallyPositive)}`inverseNormPullback_coprod_unitsMap_algebraMap_of_isTotallyPositive`)
and on every congruence unit $`\eta \equiv 1 (\operatorname{mod}(N, \mathcal{O}, K))` for an integer
$`N` not dividing $`2`, such as $`N \ge 4`, with no total-positivity or prime-to-$`p` hypothesis
({forward (full := TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback_coprod_unitsMap_algebraMap_of_congruent_one)}`inverseNormPullback_coprod_unitsMap_algebraMap_of_congruent_one`)
— the norm coordinate is $`1`, so the central weight factor $`t` cancels and
$`\kappa(1 \otimes \eta) = w(1 \otimes \eta)^2`. When $`N(\eta) = -1`, the central factor
contributes $`t(-1)^{-1}`
({forward (full := TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_neg_one)}`inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_neg_one`).

For $`K = \mathbb{Q}`, the canonical equivalence $`O_p \simeq \mathbb{Z}_p` of
$`\mathbb{Z}_p`-algebras
({forward_lean (ns := TauCeti.NumberField.PadicIntegralAlgebra)}`ratAlgEquiv`) induces a continuous
isomorphism $`O_p^\times \simeq \mathbb{Z}_p^\times` of topological monoids
({forward_lean (ns := TauCeti.NumberField.PadicIntegralAlgebra)}`ratUnitsEquiv`) identifying
$`\operatorname{normUnitsContinuous}(\mathbb{Q}, p)` with the identity,
{forward}`TauCeti.NumberField.PadicIntegralAlgebra.inverseNormHom` applied to $`\mathbb{Q}` and
$`p` with $`a \mapsto (a^2, a^{-1})`, and
{forward}`TauCeti.NumberField.PadicIntegralAlgebra.GeometricWeight` applied to $`\mathbb{Q}`, $`p`
and $`R` with {name}`TauCeti.WeightSpace` applied to $`p` and $`R`
({forward (full := TauCeti.NumberField.PadicIntegralAlgebra.geometricWeightRatEquiv)}`geometricWeightRatEquiv`).

## Main definitions

* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.GeometricWeight`: continuous characters
  from $`O_p^\times` to $`R^\times`.
* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.ArithmeticWeight`: continuous characters
  from $`O_p^\times \times \mathbb{Z}_p^\times` to $`R^\times`.
* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.inverseNormHom`: the continuous homomorphism
  $`x \mapsto (x^2, N_p(x)^{-1})`.
* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback`: precomposition by
  {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.inverseNormHom)}`inverseNormHom`, as a
  continuous homomorphism from
  {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.ArithmeticWeight)}`ArithmeticWeight` to
  {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.GeometricWeight)}`GeometricWeight`
  (both applied to $`K`, $`p` and $`R`).
* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.algebraicWeight`: the algebraic geometric
  weight $`x \mapsto \prod_{\sigma} \sigma(x)^k_{\sigma}`.
* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.geometricWeightRatEquiv`: the $`K = \mathbb{Q}`
  identification with {name}`TauCeti.WeightSpace` applied to $`p` and $`R`.

## Main results

* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback_coprod`:
  $`\kappa = w^2 \cdot (t \circ N_p)^{-1}`.
* {forward (full := TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback_coprod_unitsMap_algebraMap_of_congruent_one)}`PadicIntegralAlgebra.inverseNormPullback_coprod_unitsMap_algebraMap_of_congruent_one`:
  cancellation of the central weight factor on congruence units
  $`\eta \equiv 1 (\operatorname{mod}(N))`.
* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.algebraicWeight_const`: over a splitting field,
  the norm character to the $`v`-th power is the parallel algebraic weight $`v`.
* {forward}`TauCeti.NumberField.PadicIntegralAlgebra.inverseNormPullback_coprod_algebraicWeight`:
  pulling back an algebraic arithmetic weight $`(a_{\sigma}, v)` gives exponents
  $`2 a_{\sigma} - v`.

## References

* C. Birkbeck, B. Heuer, C. Williams, *Overconvergent Hilbert modular forms via perfectoid
  modular varieties*, Ann. Inst. Fourier 73 (2023), §6.1 (Definitions 6.1–6.2, pp. 1756–1757) and
  §9.1 (pp. 1780–1782).
* F. Andreatta, A. Iovita, V. Pilloni, _The adic, cuspidal, Hilbert eigenvarieties_, Res. Math.
  Sci. 3 (2016), §2 (pp. 6–9).
-/

public section

open scoped NumberField

namespace TauCeti.NumberField.PadicIntegralAlgebra

/-! ### Geometric and arithmetic weights -/

section Weights

variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]

/-- A *geometric Hilbert weight* over {lean}`R`: a continuous character from $`O_p^\times` to
$`R^\times`. -/
abbrev GeometricWeight (R : Type*) [Monoid R] [TopologicalSpace R] : Type _ :=
  (PadicIntegralAlgebra K p)ˣ →ₜ* Rˣ

/-- An *arithmetic Hilbert weight* over {lean}`R`: a continuous character from
$`O_p^\times \times \mathbb{Z}_p^\times` to $`R^\times`. When {lean}`R` is commutative with
continuous multiplication, arithmetic weights correspond to pairs $`(w, t)` of a geometric weight
$`w` and a $`\mathbb{Z}_p^x`-weight $`t` via {name}`ContinuousMonoidHom.coprod` and
{name}`ContinuousMonoidHom.coprodEquiv`. -/
abbrev ArithmeticWeight (R : Type*) [Monoid R] [TopologicalSpace R] : Type _ :=
  (PadicIntegralAlgebra K p)ˣ × ℤ_[p]ˣ →ₜ* Rˣ

end Weights

/-! ### The inverse-norm homomorphism and weight pullback -/

section InverseNorm

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- The *inverse-norm group homomorphism* from $`O_p^\times` to
$`O_p^\times \times \mathbb{Z}_p^\times`, $`x \mapsto (x^2, N_p(x)^{-1})`. Pulling back an
arithmetic weight $`(w, t)` along this homomorphism gives the geometric weight
$`\kappa(x) = w(x)^2 \cdot t(N_p(x))^{-1}`. -/
noncomputable def inverseNormHom :
    (PadicIntegralAlgebra K p)ˣ →ₜ* (PadicIntegralAlgebra K p)ˣ × ℤ_[p]ˣ :=
  (ContinuousMonoidHom.id _ ^ 2).prod (normUnitsContinuous K p)⁻¹

variable {K p}

@[simp]
theorem inverseNormHom_apply (x : (PadicIntegralAlgebra K p)ˣ) :
    inverseNormHom K p x = (x ^ 2, (normUnitsContinuous K p x)⁻¹) := by
  simp [inverseNormHom]

@[simp]
theorem fst_comp_inverseNormHom :
    (ContinuousMonoidHom.fst _ _).comp (inverseNormHom K p) =
      ContinuousMonoidHom.id (PadicIntegralAlgebra K p)ˣ ^ 2 :=
  ContinuousMonoidHom.ext fun x ↦ by simp

@[simp]
theorem snd_comp_inverseNormHom :
    (ContinuousMonoidHom.snd _ _).comp (inverseNormHom K p) = (normUnitsContinuous K p)⁻¹ :=
  ContinuousMonoidHom.ext fun x ↦ by simp

theorem inverseNormHom_neg_one :
    inverseNormHom K p (-1) = (1, (-1 : ℤ_[p]ˣ) ^ Module.finrank ℚ K) := by
  simp [Units.ext_iff]

/-- On a scalar unit $`a \in \mathbb{Z}_p^x`, the inverse-norm map sends {lean}`a` to
$`(a^2, a^{-[K : \mathbb{Q}]})`. -/
theorem inverseNormHom_unitsMap_algebraMap_padicInt (a : ℤ_[p]ˣ) :
    inverseNormHom K p
        (Units.map (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) : ℤ_[p] →* _) a) =
      (Units.map (algebraMap ℤ_[p] (PadicIntegralAlgebra K p) : ℤ_[p] →* _) (a ^ 2),
        (a ^ Module.finrank ℚ K)⁻¹) := by
  simp [map_pow]

/-- On the image of a global unit $`u \in (\mathcal{O} K)^x` of norm $`1`, the second coordinate of
{name}`inverseNormHom` is $`1`. -/
theorem inverseNormHom_unitsMap_algebraMap_of_norm_eq_one {u : (𝓞 K)ˣ}
    (hu : Algebra.norm ℤ (u : 𝓞 K) = 1) :
    inverseNormHom K p
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) (u ^ 2), 1) := by
  simp [normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one hu, map_pow]

/-- {name}`inverseNormHom` maps the principal unit group $`H_r` into $`H_r \times U^r`. -/
theorem inverseNormHom_mem_principalUnits_prod {r : ℕ} {u : (PadicIntegralAlgebra K p)ˣ}
    (hu : u ∈ principalUnits K p r) :
    inverseNormHom K p u ∈ (principalUnits K p r).prod (TauCeti.unitsPrincipal p r) := by
  rw [Subgroup.mem_prod]
  exact ⟨by simpa using Subgroup.pow_mem _ hu 2,
    by simpa using Subgroup.inv_mem _ (normUnitsContinuous_mem_unitsPrincipal hu)⟩

variable (K p)

/-- *Weight pullback along the inverse-norm homomorphism*: precomposing an arithmetic weight $`\chi`
from $`O_p^\times \times \mathbb{Z}_p^\times` to $`R^\times` with $`x \mapsto (x^2, N_p(x)^{-1})`
produces a geometric weight from $`O_p^\times` to $`R^\times`, as a continuous group homomorphism
for the compact-open topology. -/
noncomputable def inverseNormPullback (R : Type*) [CommMonoid R] [TopologicalSpace R]
    [ContinuousMul R] : ArithmeticWeight K p R →ₜ* GeometricWeight K p R :=
  ContinuousMonoidHom.compLeft Rˣ (inverseNormHom K p)

variable {K p}

section Pullback

variable {R : Type*} [CommMonoid R] [TopologicalSpace R] [ContinuousMul R]

@[simp]
theorem inverseNormPullback_apply (χ : ArithmeticWeight K p R)
    (x : (PadicIntegralAlgebra K p)ˣ) :
    inverseNormPullback K p R χ x = χ (x ^ 2, (normUnitsContinuous K p x)⁻¹) := by
  simp [inverseNormPullback]

/-- *Two-character evaluation formula.* Pulling back the arithmetic weight $`(w, t)` gives the
geometric weight $`\kappa = w^2 \cdot (t \circ N_p)^{-1}`. -/
@[simp]
theorem inverseNormPullback_coprod (w : GeometricWeight K p R) (t : WeightSpace p R) :
    inverseNormPullback K p R (w.coprod t) =
      w ^ 2 * (t.comp (normUnitsContinuous K p))⁻¹ :=
  ContinuousMonoidHom.ext fun x ↦ by simp

/-- Pulling back a weight with trivial central coordinate gives $`w^2`. -/
theorem inverseNormPullback_coprod_one (w : GeometricWeight K p R) :
    inverseNormPullback K p R (w.coprod (1 : WeightSpace p R)) = w ^ 2 := by
  simp

/-- *Pure norm-character formula.* Pulling back a weight with trivial first coordinate gives
$`(t \circ N_p)^{-1}`. -/
theorem inverseNormPullback_one_coprod (t : WeightSpace p R) :
    inverseNormPullback K p R ((1 : GeometricWeight K p R).coprod t) =
      (t.comp (normUnitsContinuous K p))⁻¹ := by
  simp

/-- Weight pullback commutes with postcomposition by any continuous homomorphism of unit groups
(in particular with {name}`ContinuousMonoidHom.unitsMap` of a continuous ring homomorphism). -/
theorem comp_inverseNormPullback {S : Type*} [CommMonoid S] [TopologicalSpace S] [ContinuousMul S]
    (φ : Rˣ →ₜ* Sˣ) (χ : ArithmeticWeight K p R) :
    φ.comp (inverseNormPullback K p R χ) = inverseNormPullback K p S (φ.comp χ) :=
  ContinuousMonoidHom.ext fun x ↦ by simp

/-- On a global unit of norm $`1`, weight pullback kills the second coordinate. -/
theorem inverseNormPullback_unitsMap_algebraMap_of_norm_eq_one (χ : ArithmeticWeight K p R)
    {u : (𝓞 K)ˣ} (hu : Algebra.norm ℤ (u : 𝓞 K) = 1) :
    inverseNormPullback K p R χ
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      χ (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) (u ^ 2), 1) := by
  simp only [inverseNormPullback_apply,
    normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one hu, inv_one, map_pow]

/-- On a global unit of norm $`1`, the central weight factor cancels:
$`\kappa(1 \otimes u) = w(1 \otimes u)^2`. -/
theorem inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_one (w : GeometricWeight K p R)
    (t : WeightSpace p R) {u : (𝓞 K)ˣ} (hu : Algebra.norm ℤ (u : 𝓞 K) = 1) :
    inverseNormPullback K p R (w.coprod t)
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      w (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) ^ 2 := by
  simp [normUnitsContinuous_unitsMap_algebraMap_eq_one_of_norm_eq_one hu]

/-- On a global unit of norm $`-1`, the central weight factor contributes $`t(-1)^{-1}`. -/
theorem inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_neg_one
    (w : GeometricWeight K p R) (t : WeightSpace p R) {u : (𝓞 K)ˣ}
    (hu : Algebra.norm ℤ (u : 𝓞 K) = -1) :
    inverseNormPullback K p R (w.coprod t)
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      w (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) ^ 2 *
        (t (-1))⁻¹ := by
  simp [normUnitsContinuous_unitsMap_algebraMap_eq_neg_one_of_norm_eq_neg_one hu]

/-- On a totally positive global unit, the central weight factor cancels:
$`\kappa(1 \otimes u) = w(1 \otimes u)^2`. -/
theorem inverseNormPullback_coprod_unitsMap_algebraMap_of_isTotallyPositive
    (w : GeometricWeight K p R) (t : WeightSpace p R) {u : (𝓞 K)ˣ}
    (hu : NumberField.IsTotallyPositive ((u : 𝓞 K) : K)) :
    inverseNormPullback K p R (w.coprod t)
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      w (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) ^ 2 :=
  inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_one w t
    (Units.norm_eq_one_of_isTotallyPositive u hu)

/-- *Cancellation of the central weight factor on congruence units.* For any integer {lean}`N` not
dividing $`2` (in particular any $`N \ge 4`) and any global unit
$`u \equiv 1 (\operatorname{mod}(N, \mathcal{O}, K))`, weight pullback kills the second coordinate
without a total-positivity or prime-to-{lean}`p` hypothesis. -/
theorem inverseNormPullback_unitsMap_algebraMap_of_congruent_one (χ : ArithmeticWeight K p R)
    {u : (𝓞 K)ˣ} {N : ℤ} (hN : ¬ N ∣ (2 : ℤ)) (hu : (u : 𝓞 K) - 1 ∈ Ideal.span {(N : 𝓞 K)}) :
    inverseNormPullback K p R χ
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      χ (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) (u ^ 2), 1) :=
  inverseNormPullback_unitsMap_algebraMap_of_norm_eq_one χ
    (Units.norm_eq_one_of_congruent_one u hN hu)

/-- *Cancellation of the central weight factor on congruence units (pair form).* For any integer
{lean}`N` not dividing $`2` (in particular any $`N \ge 4`) and any global unit
$`u \equiv 1 (\operatorname{mod}(N, \mathcal{O}, K))`, $`\kappa(1 \otimes u) = w(1 \otimes u)^2`,
independent of {lean}`t`, with no total-positivity or prime-to-{lean}`p` hypothesis. -/
theorem inverseNormPullback_coprod_unitsMap_algebraMap_of_congruent_one
    (w : GeometricWeight K p R) (t : WeightSpace p R) {u : (𝓞 K)ˣ} {N : ℤ}
    (hN : ¬ N ∣ (2 : ℤ)) (hu : (u : 𝓞 K) - 1 ∈ Ideal.span {(N : 𝓞 K)}) :
    inverseNormPullback K p R (w.coprod t)
        (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) =
      w (Units.map (algebraMap (𝓞 K) (PadicIntegralAlgebra K p) : 𝓞 K →* _) u) ^ 2 :=
  inverseNormPullback_coprod_unitsMap_algebraMap_of_norm_eq_one w t
    (Units.norm_eq_one_of_congruent_one u hN hu)

end Pullback

end InverseNorm

/-! ### Algebraic weights and the exponent formula $`2 a_{\sigma} - v` -/

section AlgebraicWeights

section SplittingField

variable (K : Type*) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
  (E : Type*) [Field E] [CharZero E] [Algebra ℤ_[p] E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousMul E] [ContinuousSMul ℤ_[p] E]

/-- The *algebraic geometric weight* $`x \mapsto \prod_{\sigma} \sigma(x)^k_{\sigma}` on $`O_p^x`
with integer exponents {lean}`k : (K →+* E) → ℤ`, valued in a characteristic-zero topological
$`\mathbb{Z}_p`-algebra field {lean}`E`. -/
noncomputable def algebraicWeight (k : (K →+* E) → ℤ) : GeometricWeight K p E :=
  ∏ σ : K →+* E, liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) ^ k σ

variable {K p E}

theorem algebraicWeight_apply (k : (K →+* E) → ℤ) (x : (PadicIntegralAlgebra K p)ˣ) :
    algebraicWeight K p E k x =
      ∏ σ : K →+* E, liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) x ^ k σ := by
  simp only [algebraicWeight, prod_apply, ContinuousMonoidHom.zpow_apply]

@[simp]
theorem coe_algebraicWeight_apply (k : (K →+* E) → ℤ) (x : (PadicIntegralAlgebra K p)ˣ) :
    (algebraicWeight K p E k x : E) =
      ∏ σ : K →+* E, (liftEquiv K p E (σ.comp (algebraMap (𝓞 K) K)) x) ^ k σ := by
  rw [algebraicWeight_apply, ← Units.coeHom_apply, map_prod]
  simp [Units.val_zpow_eq_zpow_val]

@[simp]
theorem algebraicWeight_zero : algebraicWeight K p E 0 = 1 :=
  ContinuousMonoidHom.ext fun x ↦ by
    simpa only [algebraicWeight_apply, one_apply, TauCeti.torusCharacter_def] using
      TauCeti.torusCharacter_zero (fun σ : K →+* E ↦ liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) x)

@[simp]
theorem algebraicWeight_add (k l : (K →+* E) → ℤ) :
    algebraicWeight K p E (k + l) = algebraicWeight K p E k * algebraicWeight K p E l :=
  ContinuousMonoidHom.ext fun x ↦ by
    simpa only [algebraicWeight_apply, mul_apply, TauCeti.torusCharacter_def] using
      TauCeti.torusCharacter_add (fun σ : K →+* E ↦ liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) x)
        k l

@[simp]
theorem algebraicWeight_neg (k : (K →+* E) → ℤ) :
    algebraicWeight K p E (-k) = (algebraicWeight K p E k)⁻¹ :=
  ContinuousMonoidHom.ext fun x ↦ by
    simpa only [algebraicWeight_apply, inv_apply, TauCeti.torusCharacter_def] using
      TauCeti.torusCharacter_neg (fun σ : K →+* E ↦ liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) x)
        k

@[simp]
theorem algebraicWeight_sub (k l : (K →+* E) → ℤ) :
    algebraicWeight K p E (k - l) =
      algebraicWeight K p E k / algebraicWeight K p E l :=
  ContinuousMonoidHom.ext fun x ↦ by
    simpa only [algebraicWeight_apply, div_apply, TauCeti.torusCharacter_def] using
      TauCeti.torusCharacter_sub (fun σ : K →+* E ↦ liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) x)
        k l

theorem algebraicWeight_zsmul (m : ℤ) (k : (K →+* E) → ℤ) :
    algebraicWeight K p E (m • k) = algebraicWeight K p E k ^ m :=
  ContinuousMonoidHom.ext fun x ↦ by
    simpa only [algebraicWeight_apply, ContinuousMonoidHom.zpow_apply,
      TauCeti.torusCharacter_def] using
      TauCeti.torusCharacter_zsmul (fun σ : K →+* E ↦ liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) x)
        k m

@[simp]
theorem algebraicWeight_single [DecidableEq (K →+* E)] (σ : K →+* E) (m : ℤ) :
    algebraicWeight K p E (Pi.single σ m) =
      liftUnitsHom (σ.comp (algebraMap (𝓞 K) K)) ^ m :=
  ContinuousMonoidHom.ext fun x ↦ by
    simpa only [algebraicWeight_apply, ContinuousMonoidHom.zpow_apply,
      TauCeti.torusCharacter_def] using
      TauCeti.torusCharacter_single
        (fun τ : K →+* E ↦ liftUnitsHom (τ.comp (algebraMap (𝓞 K) K)) x) σ m

/-- *The norm character as a parallel algebraic weight.* When {lean}`K` splits in {lean}`E`, raising
the $`\mathbb{Z}_p`-algebra structure map composed with $`N_p` to the {lean}`v`-th power gives the
parallel algebraic weight with exponent {lean}`v` at every embedding. -/
theorem algebraicWeight_const (hE : Module.finrank ℚ K ≤ Fintype.card (K →+* E)) (v : ℤ) :
    algebraicWeight K p E (fun _ ↦ v) =
      (ContinuousMonoidHom.unitsMap
          ⟨(algebraMap ℤ_[p] E : ℤ_[p] →* E), continuous_algebraMap ℤ_[p] E⟩ ^ v).comp
        (normUnitsContinuous K p) := by
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  simp [coe_algebraicWeight_apply, Units.val_zpow_eq_zpow_val,
    algebraMap_norm_eq_prod_embeddings K p hE, Finset.prod_zpow]

/-- *Algebraic weight pullback formula.* When {lean}`K` splits in {lean}`E`, pulling back the
algebraic arithmetic weight $`(a_{\sigma}, v)` along the inverse-norm homomorphism produces the
algebraic geometric weight with exponents $`2 a_{\sigma} - v`. -/
theorem inverseNormPullback_coprod_algebraicWeight
    (hE : Module.finrank ℚ K ≤ Fintype.card (K →+* E)) (a : (K →+* E) → ℤ) (v : ℤ) :
    inverseNormPullback K p E
        ((algebraicWeight K p E a).coprod
          (ContinuousMonoidHom.unitsMap
            ⟨(algebraMap ℤ_[p] E : ℤ_[p] →* E), continuous_algebraMap ℤ_[p] E⟩ ^ v)) =
      algebraicWeight K p E fun σ ↦ 2 * a σ - v := by
  rw [inverseNormPullback_coprod, ← algebraicWeight_const hE v, ← algebraicWeight_neg,
    pow_two, ← algebraicWeight_add, ← algebraicWeight_add]
  congr 1
  ext σ
  simp [two_mul, sub_eq_add_neg]

end SplittingField

section NormedField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {E : Type*} [NormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E] [Algebra ℤ_[p] E]
  [IsScalarTower ℤ_[p] ℚ_[p] E] [ContinuousSMul ℤ_[p] E]

/-- Over a normed $`\mathbb{Q}_p`-algebra field {lean}`E` in which {lean}`K` splits, pulling back
the algebraic arithmetic weight $`(a_{\sigma})` paired with
{name (full := TauCeti.WeightSpace.inclusion)}`WeightSpace.inclusion` of $`E` raised to the power
$`v` gives the algebraic geometric weight with exponents $`2 a_{\sigma} - v`. -/
theorem inverseNormPullback_coprod_algebraicWeight_inclusion
    (hE : Module.finrank ℚ K ≤ Fintype.card (K →+* E)) (a : (K →+* E) → ℤ) (v : ℤ) :
    inverseNormPullback K p E
        ((algebraicWeight K p E a).coprod (WeightSpace.inclusion E ^ v)) =
      algebraicWeight K p E fun σ ↦ 2 * a σ - v := by
  have hincl : WeightSpace.inclusion (p := p) E = ContinuousMonoidHom.unitsMap
      ⟨(algebraMap ℤ_[p] E : ℤ_[p] →* E), continuous_algebraMap ℤ_[p] E⟩ := by
    refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
    simp [TauCeti.padicIntAlgebraMap_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] E]
  rw [hincl]
  exact inverseNormPullback_coprod_algebraicWeight hE a v

end NormedField

end AlgebraicWeights

/-! ### The $`K = \mathbb{Q}` specialization -/

section Rat

variable (p : ℕ) [Fact p.Prime]

/-- For $`K = \mathbb{Q}`, the inverse-norm map on $`\mathbb{Z}_p^x` (read through
{name}`ratUnitsEquiv`) is $`a \mapsto (a^2, a^{-1})`. -/
theorem inverseNormHom_ratUnitsEquiv_symm (a : ℤ_[p]ˣ) :
    inverseNormHom ℚ p ((ratUnitsEquiv p).symm a) = ((ratUnitsEquiv p).symm (a ^ 2), a⁻¹) := by
  simp [map_pow]

/-- For $`K = \mathbb{Q}`, geometric Hilbert weights over {lean}`R` correspond multiplicatively to
$`\mathbb{Z}_p^x`-weights {lean}`TauCeti.WeightSpace p R`. -/
noncomputable def geometricWeightRatEquiv (R : Type*) [CommMonoid R] [TopologicalSpace R]
    [ContinuousMul R] : GeometricWeight ℚ p R ≃* WeightSpace p R where
  toFun κ := κ.comp (ratUnitsEquiv p).symm.toContinuousMonoidHom
  invFun t := t.comp (ratUnitsEquiv p).toContinuousMonoidHom
  left_inv κ := ContinuousMonoidHom.ext fun x ↦ by simp
  right_inv t := ContinuousMonoidHom.ext fun a ↦ by simp
  map_mul' κ₁ κ₂ := ContinuousMonoidHom.ext fun a ↦ by simp

@[simp]
theorem geometricWeightRatEquiv_apply {R : Type*} [CommMonoid R] [TopologicalSpace R]
    [ContinuousMul R] (κ : GeometricWeight ℚ p R) (a : ℤ_[p]ˣ) :
    geometricWeightRatEquiv p R κ a = κ ((ratUnitsEquiv p).symm a) := by
  simp [geometricWeightRatEquiv, ContinuousMulEquiv.coe_toContinuousMonoidHom]

@[simp]
theorem geometricWeightRatEquiv_symm_apply {R : Type*} [CommMonoid R] [TopologicalSpace R]
    [ContinuousMul R] (t : WeightSpace p R) (x : (PadicIntegralAlgebra ℚ p)ˣ) :
    (geometricWeightRatEquiv p R).symm t x = t (ratUnitsEquiv p x) := by
  simp [geometricWeightRatEquiv, ContinuousMulEquiv.coe_toContinuousMonoidHom]

/-- For $`K = \mathbb{Q}`, pulling back $`(w, t)` along the inverse-norm homomorphism corresponds on
$`\mathbb{Z}_p^x` to $`w^2 \cdot t^{-1}`. -/
theorem geometricWeightRatEquiv_inverseNormPullback_coprod {R : Type*} [CommMonoid R]
    [TopologicalSpace R] [ContinuousMul R] (w : GeometricWeight ℚ p R) (t : WeightSpace p R) :
    geometricWeightRatEquiv p R (inverseNormPullback ℚ p R (w.coprod t)) =
      geometricWeightRatEquiv p R w ^ 2 * t⁻¹ :=
  ContinuousMonoidHom.ext fun a ↦ by simp

end Rat

end TauCeti.NumberField.PadicIntegralAlgebra
