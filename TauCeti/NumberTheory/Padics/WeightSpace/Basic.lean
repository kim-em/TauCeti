/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.AddChar
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Padics.AddChar.Basic
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Topology.Algebra.Group.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous weights of $`\mathbb{Z}_p^x` and their parameters

A _weight_ with values in a topological monoid $`R` is a continuous homomorphism
$`\kappa : \mathbb{Z}_p^x \to R^x` ({forward}`TauCeti.WeightSpace` of $`p` and $`R`). The definition
uses only the topologies, not a norm.

Put $`q = p` for odd $`p` and $`q = 4` for $`p = 2`, $`\Delta = (\mathbb{Z}/q\mathbb{Z})^\times` and
$`\gamma = \exp q`. The decomposition {name}`TauCeti.padicIntUnitsEquivZModUnitsProd` of $`p`, an
isomorphism of topological groups $`\mathbb{Z}_p^x \cong \Delta \times \mathbb{Z}_p`, with section
$`\omega : \Delta \to \mathbb{Z}_p^x`, $`x = \omega(x \bmod q) \exp(q s)`, splits a weight into two
pieces of data:

* its _finite part_ $`\eta = \kappa \circ \omega : \Delta \to R^x`
  ({forward}`TauCeti.WeightSpace.finiteChar`);
* its _coordinate_ $`T_{\kappa} = \kappa(\gamma) - 1` ({forward}`TauCeti.WeightSpace.coord`).

The restriction $`s \mapsto \kappa(\exp(q s))` is a continuous additive character of $`\mathbb{Z}_p`
({forward}`TauCeti.WeightSpace.principalChar`). By Mahler's theorem in the form of Mathlib's
{name}`PadicInt.continuousAddCharEquiv`, when $`R` is a normed $`\mathbb{Z}_p`-algebra with
contractive action and ultrametric norm, the coordinate is topologically nilpotent. If $`R` is
moreover complete, the character is the binomial series
$`s \mapsto (1 + T_{\kappa})^s = \sum_n \binom{s}{n} T_{\kappa}^n`. Conversely, if $`R` is complete
and commutative, every pair of a homomorphism $`\eta : \Delta \to R^x` and a topologically nilpotent
$`t \in R` comes from a unique weight,

$`\kappa(x) = \eta(x \bmod q) \cdot (1 + t)^{\log(x / \omega(x \bmod q)) / q}`
({forward}`TauCeti.WeightSpace.ofCoord`).

Together these give the parametrisation {forward}`TauCeti.weightSpaceEquiv` of $`p` and $`R` of the
weights by pairs of a monoid homomorphism from $`\Delta` to $`R^\times` and an element of
$`\{t \in R \mid t^n \to 0\}`. For a multiplicative norm, as over a normed field, topological
nilpotence is the condition $`\|T_{\kappa}\| < 1`
({forward}`TauCeti.WeightSpace.norm_coord_lt_one`). Over a normed division ring over
$`\mathbb{Q}_p`, such as the field $`\mathbb{C}_p`, this holds with no further hypotheses
({forward}`TauCeti.WeightSpace.norm_coord_lt_one_of_normedAlgebra`). In an arbitrary seminormed ring
the values of a weight form a bounded set, as the image of the compact group $`\mathbb{Z}_p^x`
({forward}`TauCeti.WeightSpace.isBounded_range`).

The same parametrisation holds over a complete separated linearly topologised commutative
$`\mathbb{Z}_p`-algebra $`S`, with Mathlib's evaluation of power series in place of Mahler series.
The coordinate of every weight is topologically nilpotent
({forward}`TauCeti.WeightSpace.hasEval_coord`), so the binomial series
$`(1 + X)^s \in \mathbb{Z}_p[[X]]` can be evaluated at it, and
$`\kappa(x) = \eta(x \bmod q) \cdot (1 + T_{\kappa})^s`
({forward}`TauCeti.WeightSpace.apply_eq_finiteChar_mul_aeval_binomialSeries`). Conversely every pair
of a homomorphism $`\eta : \Delta \to S^\times` and a topologically nilpotent $`z \in S` is the
finite part and the coordinate of exactly one weight, {forward}`TauCeti.WeightSpace.ofHasEval`
applied to η and hz ({forward}`TauCeti.WeightSpace.existsUnique_character_of_hasEval`), which
gives the parametrisation {forward}`TauCeti.adicWeightSpaceEquiv` of $`p` and $`S`. When $`S` is
both normed and linearly topologised, as $`\mathbb{Z}_p` is, the two constructions agree
({forward}`TauCeti.WeightSpace.ofHasEval_eq_ofCoord`).

## Main definitions

* {forward}`TauCeti.WeightSpace` of $`p` and $`R`: the continuous homomorphisms from
  $`\mathbb{Z}_p^\times` to $`R^\times`.
* {forward}`TauCeti.WeightSpace.inclusion` of $`K`: the weight $`x \mapsto x` with values in a
  normed $`\mathbb{Q}_p`-algebra $`K`.
* {forward}`TauCeti.WeightSpace.finiteChar` of κ: the finite part $`\kappa \circ \omega`, a monoid
  homomorphism from $`\Delta` to $`R^\times`.
* {forward}`TauCeti.WeightSpace.principalChar` of κ: the additive character
  $`s \mapsto \kappa(\exp(q s))` of $`\mathbb{Z}_p`.
* {forward}`TauCeti.WeightSpace.coord` of κ: the coordinate $`T_{\kappa} = \kappa(\gamma) - 1`.
* {forward}`TauCeti.WeightSpace.ofAddChar` applied to η, ψ and hψ: the weight with finite part
  $`\eta` and principal part $`\psi`.
* {forward}`TauCeti.WeightSpace.ofCoord` applied to η, t and ht: the weight with finite part $`\eta`
  and coordinate $`t`.
* {forward}`TauCeti.WeightSpace.ofHasEval` applied to η and hz: the same weight over a complete
  linearly topologised algebra.
* {forward}`TauCeti.weightSpaceEquiv` of $`p` and $`R`: the parametrisation
  $`\kappa \mapsto (\eta, T_{\kappa})`.
* {forward}`TauCeti.adicWeightSpaceEquiv` of $`p` and $`S`: the same parametrisation over a complete
  linearly topologised algebra.

## Main results

* {forward}`TauCeti.WeightSpace.tendsto_coord_pow`: the coordinate of a weight is topologically
  nilpotent.
* {forward}`TauCeti.WeightSpace.norm_coord_lt_one_of_normedAlgebra`: over a normed division ring
  over $`\mathbb{Q}_p`, such as $`\mathbb{C}_p`, the coordinate of a weight has norm less than one.
* {forward}`TauCeti.WeightSpace.isBounded_range`: the values of a weight in a seminormed ring form a
  bounded set.
* {forward}`TauCeti.WeightSpace.principalChar_eq_addChar_of_value_at_one`: over a complete $`R`, the
  principal part of a weight is the binomial character $`s \mapsto (1 + T_{\kappa})^s`; at depth
  $`j`, {forward}`TauCeti.WeightSpace.principalChar_pow_mul_eq_addChar_of_value_at_one`:
  $`s \mapsto \kappa(\exp(q p^j s))` is the binomial character $`s \mapsto \kappa(\gamma^{p^j})^s`.
* {forward}`TauCeti.WeightSpace.ofCoord_finiteChar_coord`,
  {forward}`TauCeti.WeightSpace.finiteChar_ofCoord`, {forward}`TauCeti.WeightSpace.coord_ofCoord`:
  the two constructions are mutually inverse.
* {forward}`TauCeti.WeightSpace.coord_mul`: the coordinate of a product of weights.
* {forward}`TauCeti.WeightSpace.unitsPrincipal_le_ker_iff`: $`\kappa` is trivial on
  $`1 + q p^j \mathbb{Z}_p` exactly when $`\kappa(\gamma)^{p^j} = 1`.
* {forward}`TauCeti.WeightSpace.coord_eq_zero_iff`: $`T_{\kappa} = 0` exactly when $`\kappa` is
  trivial on $`1 + q\mathbb{Z}_p`.
* {forward}`TauCeti.WeightSpace.isPrimitiveRoot_apply_padicUnitsGenerator`: for exact conductor
  $`p^{k + j + 1}`, $`\kappa(\gamma)` is a primitive $`p^{j + 1}`-th root of unity.
* {forward}`TauCeti.WeightSpace.ext_finiteChar_coord`: over a Hausdorff ring a weight is determined
  by its finite part and its coordinate.
* {forward}`TauCeti.WeightSpace.hasEval_coord`,
  {forward}`TauCeti.WeightSpace.apply_eq_finiteChar_mul_aeval_binomialSeries`: over a linearly
  topologised algebra the coordinate is topologically nilpotent, and the weight is given by the
  binomial series evaluated at it.
* {forward}`TauCeti.WeightSpace.existsUnique_character_of_hasEval`: the adic universal property,
  every finite part and topologically nilpotent coordinate come from a unique weight.
* {forward}`TauCeti.WeightSpace.ofHasEval_eq_ofCoord`: agreement of the adic and normed
  constructions.

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §§3–4.
* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.3.
-/

public section

open Filter Topology

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- The _weight space_ of $`\mathbb{Z}_p^x` with values in a topological monoid {lean}`R`: the
continuous homomorphisms $`\mathbb{Z}_p^x \to R^x`. -/
abbrev WeightSpace (R : Type*) [Monoid R] [TopologicalSpace R] : Type _ :=
  ℤ_[p]ˣ →ₜ* Rˣ

namespace WeightSpace

variable {p}

section Monoid

variable {R : Type*} [Monoid R] [TopologicalSpace R]

/-- The _finite part_ $`\kappa \circ \omega : (\mathbb{Z}/q\mathbb{Z})^\times \to R^\times` of a
weight {lean}`κ`, where $`\omega` is the section {lean}`TauCeti.padicUnitsSection p`. -/
noncomputable def finiteChar (κ : WeightSpace p R) : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ :=
  κ.toMonoidHom.comp (padicUnitsSection p)

@[simp]
theorem finiteChar_apply (κ : WeightSpace p R) (δ : (ZMod (p ^ padicUnitsDepth p))ˣ) :
    κ.finiteChar δ = κ (padicUnitsSection p δ) :=
  (rfl)

/-- The _principal part_ of a weight {lean}`κ`: the additive character
$`s \mapsto \kappa(\exp(q s))` of $`\mathbb{Z}_p`, the restriction of {lean}`κ` to
$`1 + q\mathbb{Z}_p` read through {lean}`TauCeti.unitsPrincipalLogEquiv p`. -/
noncomputable def principalChar (κ : WeightSpace p R) : AddChar ℤ_[p] R where
  toFun s := κ ((unitsPrincipalLogEquiv p).symm (.ofAdd s))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [ofAdd_add]

@[simp]
theorem principalChar_apply (κ : WeightSpace p R) (s : ℤ_[p]) :
    κ.principalChar s = κ ((unitsPrincipalLogEquiv p).symm (.ofAdd s)) :=
  (rfl)

theorem principalChar_one (κ : WeightSpace p R) :
    κ.principalChar 1 = κ (padicUnitsGenerator p) := by
  rw [principalChar_apply, ← unitsPrincipalLogEquiv_padicUnitsGenerator,
    ContinuousMulEquiv.symm_apply_apply]

/-- The principal part takes the value $`\kappa(\gamma^{p^j})` at $`p^j`, where $`\gamma = \exp q`.
-/
theorem principalChar_pow (κ : WeightSpace p R) (j : ℕ) :
    κ.principalChar ((p : ℤ_[p]) ^ j) = κ (padicUnitsGenerator p ^ p ^ j) := by
  rw [show (p : ℤ_[p]) ^ j = (p ^ j) • (1 : ℤ_[p]) by simp, AddChar.map_nsmul_eq_pow,
    principalChar_one, map_pow, Units.val_pow_eq_pow_val]

theorem continuous_principalChar (κ : WeightSpace p R) : Continuous κ.principalChar :=
  Units.continuous_val.comp <| κ.continuous.comp <| continuous_subtypeVal.comp <|
    (unitsPrincipalLogEquiv p).symm.continuous.comp continuous_ofAdd

/-- The principal part of {lean}`κ` at depth {lean}`j`, $`s \mapsto \kappa(\exp(q p^j s))`, is
continuous. -/
private theorem continuous_principalChar_pow_mul (κ : WeightSpace p R) (j : ℕ) :
    Continuous (κ.principalChar.compAddMonoidHom (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ j))) :=
  κ.continuous_principalChar.comp (continuous_const_mul _)

/-- A weight is determined by its finite part and its principal part. -/
theorem apply_eq_finiteChar_mul_principalChar (κ : WeightSpace p R) (x : ℤ_[p]ˣ) :
    (κ x : R) = κ.finiteChar (padicIntUnitsEquivZModUnitsProd p x).1 *
      κ.principalChar (padicIntUnitsEquivZModUnitsProd p x).2.toAdd := by
  rw [finiteChar_apply, principalChar_apply, ofAdd_toAdd, ← Units.val_mul, ← map_mul,
    ← padicIntUnitsEquivZModUnitsProd_symm_apply, ContinuousMulEquiv.symm_apply_apply]

/-- A weight {lean}`κ` is trivial on $`1 + q p^j \mathbb{Z}_p` exactly when
$`\kappa(\gamma)^{p^j} = 1`, where $`\gamma = \exp q`: the power $`\gamma^{p^j}` topologically
generates $`1 + q p^j \mathbb{Z}_p`. -/
theorem unitsPrincipal_le_ker_iff [T2Space R] (κ : WeightSpace p R) (j : ℕ) :
    unitsPrincipal p (padicUnitsDepth p + j) ≤ κ.toMonoidHom.ker ↔
      κ (padicUnitsGenerator p) ^ p ^ j = 1 := by
  have hk := padicUnitsDepth_pos p
  have hmem := pow_pow_mem_unitsPrincipal hk padicUnitsGenerator_mem_unitsPrincipal j
  refine ⟨fun h ↦ by simpa using h hmem, fun h ↦ ?_⟩
  rw [← topologicalClosure_zpowers_eq_unitsPrincipal (by omega)
    (fun h ↦ (two_le_padicUnitsDepth h).trans (Nat.le_add_right _ _)) hmem
    (pow_pow_notMem_unitsPrincipal hk two_le_padicUnitsDepth padicUnitsGenerator_mem_unitsPrincipal
      padicUnitsGenerator_notMem_unitsPrincipal_succ j)]
  refine Subgroup.topologicalClosure_minimal _ ?_ (isClosed_singleton.preimage κ.continuous)
  rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
  simpa using h

end Monoid

section CommMonoid

variable {R : Type*} [CommMonoid R] [TopologicalSpace R]

/-- If a weight {lean}`κ` has exact conductor $`p^{k + j + 1}`, where $`q = p^k`, that is, {lean}`κ`
is trivial on $`1 + p^{k + j + 1} \mathbb{Z}_p` but not on $`1 + p^{k + j} \mathbb{Z}_p`, then
$`\kappa(\gamma)` is a primitive $`p^{j + 1}`-th root of unity. -/
theorem isPrimitiveRoot_apply_padicUnitsGenerator (κ : WeightSpace p R) {j : ℕ}
    (h : unitsPrincipal p (padicUnitsDepth p + j + 1) ≤ κ.toMonoidHom.ker)
    (h' : ¬unitsPrincipal p (padicUnitsDepth p + j) ≤ κ.toMonoidHom.ker) :
    IsPrimitiveRoot (κ (padicUnitsGenerator p) : R) (p ^ (j + 1)) := by
  rw [IsPrimitiveRoot.coe_units_iff]
  have hk := padicUnitsDepth_pos p
  have hk₂ : p = 2 → 2 ≤ padicUnitsDepth p + j :=
    fun h2 ↦ (two_le_padicUnitsDepth h2).trans (Nat.le_add_right _ _)
  have hu := pow_pow_mem_unitsPrincipal hk padicUnitsGenerator_mem_unitsPrincipal j
  have hu' := pow_pow_notMem_unitsPrincipal hk two_le_padicUnitsDepth
    padicUnitsGenerator_mem_unitsPrincipal padicUnitsGenerator_notMem_unitsPrincipal_succ j
  have hnot : ¬ κ (padicUnitsGenerator p) ^ p ^ j = 1 := fun hone ↦ h' fun x hx ↦ by
    -- `U^(d + j)` is generated by `γ ^ p ^ j` modulo `U^(d + j + 1)`, where `κ` is trivial
    obtain ⟨n, hn⟩ := exists_zpow_inv_mul_mem_unitsPrincipal (Nat.add_pos_left hk j) hk₂ hu hu' hx 1
    have := h hn
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, mul_eq_one_iff_eq_inv', inv_inv] at this
    rw [MonoidHom.mem_ker, this, map_pow]
    simp [hone]
  have hfin : κ (padicUnitsGenerator p) ^ p ^ (j + 1) = 1 := by
    have hm := pow_pow_mem_unitsPrincipal hk padicUnitsGenerator_mem_unitsPrincipal (j + 1)
    rw [← add_assoc] at hm
    simpa using h hm
  exact orderOf_eq_prime_pow (p := p) hnot hfin ▸ IsPrimitiveRoot.orderOf _

variable [ContinuousMul R]

/-- The weight with finite part {lean}`η` and principal part {lean}`ψ`, for a continuous additive
character {lean}`ψ` of $`\mathbb{Z}_p`: $`x \mapsto \eta(x \bmod q) \cdot \psi(s)` where
$`x = \omega(x \bmod q) \exp(q s)`. -/
noncomputable def ofAddChar (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) (ψ : AddChar ℤ_[p] R)
    (hψ : Continuous ψ) : WeightSpace p R where
  toMonoidHom := (η.coprod ψ.toMonoidHom.toHomUnits).comp
    (padicIntUnitsEquivZModUnitsProd p).toMonoidHom
  continuous_toFun := by
    set e := padicIntUnitsEquivZModUnitsProd p
    set f := (η.coprod ψ.toMonoidHom.toHomUnits).comp e.toMonoidHom
    -- A homomorphism from a group to `Rˣ` is continuous once its values in `R` are.
    exact (MonoidHom.continuous_iff_continuous_val f).2 <|
      (Units.continuous_val.comp <| (continuous_of_discreteTopology (f := η)).comp <|
        continuous_fst.comp e.continuous).mul <|
        hψ.comp <| continuous_toAdd.comp <| continuous_snd.comp e.continuous

@[simp]
theorem coe_ofAddChar_apply (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) (ψ : AddChar ℤ_[p] R)
    (hψ : Continuous ψ) (x : ℤ_[p]ˣ) :
    (ofAddChar η ψ hψ x : R) = η (padicIntUnitsEquivZModUnitsProd p x).1 *
      ψ (padicIntUnitsEquivZModUnitsProd p x).2.toAdd :=
  (rfl)

@[simp]
theorem finiteChar_ofAddChar (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) (ψ : AddChar ℤ_[p] R)
    (hψ : Continuous ψ) : (ofAddChar η ψ hψ).finiteChar = η := by
  ext δ
  simp

@[simp]
theorem principalChar_ofAddChar (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ)
    (ψ : AddChar ℤ_[p] R) (hψ : Continuous ψ) : (ofAddChar η ψ hψ).principalChar = ψ := by
  ext s
  have he : padicIntUnitsEquivZModUnitsProd p ((unitsPrincipalLogEquiv p).symm (.ofAdd s)) =
      (1, .ofAdd s) := by
    rw [← (padicIntUnitsEquivZModUnitsProd p).apply_symm_apply (1, .ofAdd s),
      padicIntUnitsEquivZModUnitsProd_symm_apply, map_one, one_mul]
  simp [he]

@[simp]
theorem ofAddChar_finiteChar_principalChar (κ : WeightSpace p R) :
    ofAddChar κ.finiteChar κ.principalChar κ.continuous_principalChar = κ := by
  ext x
  rw [coe_ofAddChar_apply, apply_eq_finiteChar_mul_principalChar]

end CommMonoid

section Ring

variable {R : Type*} [Ring R] [TopologicalSpace R]

/-- The _coordinate_ $`T_{\kappa} = \kappa(\gamma) - 1` of a weight {lean}`κ`, where
$`\gamma = \exp q` is {lean}`TauCeti.padicUnitsGenerator p`. -/
noncomputable def coord (κ : WeightSpace p R) : R :=
  κ (padicUnitsGenerator p) - 1

theorem coord_def (κ : WeightSpace p R) : κ.coord = κ (padicUnitsGenerator p) - 1 :=
  (rfl)

theorem principalChar_one_eq_one_add_coord (κ : WeightSpace p R) :
    κ.principalChar 1 = 1 + κ.coord := by
  rw [principalChar_one, coord_def, add_sub_cancel]

/-- The values of a weight at the powers of $`\gamma = \exp q` are the powers of $`1 + T_{\kappa}`.
-/
theorem apply_padicUnitsGenerator_pow (κ : WeightSpace p R) (n : ℕ) :
    (κ (padicUnitsGenerator p ^ n) : R) = (1 + κ.coord) ^ n := by
  rw [map_pow, Units.val_pow_eq_pow_val, coord_def, add_sub_cancel]

/-- The coordinate of a weight vanishes exactly when the weight is trivial on $`1 + q\mathbb{Z}_p`,
that is, when its conductor divides $`q`. -/
theorem coord_eq_zero_iff [T2Space R] (κ : WeightSpace p R) :
    κ.coord = 0 ↔ unitsPrincipal p (padicUnitsDepth p) ≤ κ.toMonoidHom.ker := by
  simpa [coord_def, sub_eq_zero, Units.val_eq_one] using (unitsPrincipal_le_ker_iff κ 0).symm

/-- The trivial weight has coordinate zero. -/
@[simp]
theorem coord_one : (1 : WeightSpace p R).coord = 0 := by
  simp [coord_def]

theorem coord_eq_principalChar_one_sub (κ : WeightSpace p R) :
    κ.coord = κ.principalChar 1 - 1 := by
  rw [coord_def, principalChar_one]

/-- Over a Hausdorff ring, a weight is determined by its finite part and its coordinate: its
principal part is a continuous additive character of $`\mathbb{Z}_p`, determined by its value
$`1 + T_{\kappa}` at $`1`. -/
theorem ext_finiteChar_coord [T2Space R] {κ κ' : WeightSpace p R}
    (hη : κ.finiteChar = κ'.finiteChar) (ht : κ.coord = κ'.coord) : κ = κ' := by
  have hψ : κ.principalChar = κ'.principalChar :=
    PadicInt.denseRange_natCast.addChar_eq_of_eval_one_eq κ.continuous_principalChar
      κ'.continuous_principalChar (by rw [principalChar_one_eq_one_add_coord,
        principalChar_one_eq_one_add_coord, ht])
  ext x
  rw [apply_eq_finiteChar_mul_principalChar, apply_eq_finiteChar_mul_principalChar, hη, hψ]

end Ring

section CommRing

variable {R : Type*} [CommRing R] [TopologicalSpace R] [ContinuousMul R]

@[simp]
theorem coord_ofAddChar (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) (ψ : AddChar ℤ_[p] R)
    (hψ : Continuous ψ) : (ofAddChar η ψ hψ).coord = ψ 1 - 1 := by
  rw [coord_eq_principalChar_one_sub, principalChar_ofAddChar]

/-- The coordinates of weights multiply after adding one:
$`1 + T_{\kappa\kappa'} = (1 + T_{\kappa})(1 + T_{\kappa'})`. -/
theorem coord_mul (κ κ' : WeightSpace p R) :
    (κ * κ').coord = κ.coord * κ'.coord + κ.coord + κ'.coord := by
  simp only [coord_def, mul_apply, Units.val_mul]
  ring

end CommRing

section Normed

variable {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R]

/-- The coordinate of a weight is topologically nilpotent. -/
theorem tendsto_coord_pow (κ : WeightSpace p R) : Tendsto (κ.coord ^ ·) atTop (𝓝 0) := by
  simpa only [principalChar_one, coord_def] using
    κ.principalChar.tendsto_eval_one_sub_pow κ.continuous_principalChar

/-- For a multiplicative norm, as over a normed field, the coordinate of a weight has norm less
than one. -/
theorem norm_coord_lt_one [NormMulClass R] (κ : WeightSpace p R) : ‖κ.coord‖ < 1 :=
  tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp κ.tendsto_coord_pow

/-- Over a complete {lean}`R`, the principal part of a weight {lean}`κ` is the binomial character
$`s \mapsto (1 + T_{\kappa})^s`, the Mahler series $`\sum_n \binom{s}{n} T_{\kappa}^n`. -/
theorem principalChar_eq_addChar_of_value_at_one [CompleteSpace R] (κ : WeightSpace p R) :
    κ.principalChar = PadicInt.addChar_of_value_at_one κ.coord κ.tendsto_coord_pow :=
  PadicInt.eq_addChar_of_value_at_one _ κ.continuous_principalChar
    κ.principalChar_one_eq_one_add_coord

/-- The value of a weight at $`\gamma^{p^j}`, where $`\gamma = \exp q`, is topologically unipotent:
$`(\kappa(\gamma^{p^j}) - 1)^n \to 0`. For $`j = 0` this is
{name}`TauCeti.WeightSpace.tendsto_coord_pow`. -/
theorem tendsto_apply_padicUnitsGenerator_pow_sub_one_pow (κ : WeightSpace p R) (j : ℕ) :
    Tendsto (((κ (padicUnitsGenerator p ^ p ^ j) : R) - 1) ^ ·) atTop (𝓝 0) := by
  simpa only [AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mulLeft, mul_one,
    principalChar_pow] using AddChar.tendsto_eval_one_sub_pow (continuous_principalChar_pow_mul κ j)

/-- Over a complete {lean}`R`, the principal part of a weight at depth {lean}`j`,
$`s \mapsto \kappa(\exp(q p^j s))`, is the binomial character $`s \mapsto \kappa(\gamma^{p^j})^s` of
$`\kappa(\gamma^{p^j}) - 1`, where $`\gamma = \exp q`. -/
theorem principalChar_pow_mul_eq_addChar_of_value_at_one [CompleteSpace R] (κ : WeightSpace p R)
    (j : ℕ) (s : ℤ_[p]) :
    κ.principalChar ((p : ℤ_[p]) ^ j * s) =
      PadicInt.addChar_of_value_at_one ((κ (padicUnitsGenerator p ^ p ^ j) : R) - 1)
        (κ.tendsto_apply_padicUnitsGenerator_pow_sub_one_pow j) s :=
  congr($(PadicInt.eq_addChar_of_value_at_one _ (continuous_principalChar_pow_mul κ j)
    (by rw [AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mulLeft, mul_one, principalChar_pow,
      add_sub_cancel])) s)

end Normed

/-- The values of a weight with values in a seminormed ring form a bounded set, as the image of the
compact group $`\mathbb{Z}_p^x`. Over a field they have norm one
({name (scope := "TauCeti.Analysis.Normed.Ring.CompactMonoid")}`ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace`);
in general the bound need not be one. -/
theorem isBounded_range {R : Type*} [SeminormedRing R] (κ : WeightSpace p R) :
    Bornology.IsBounded (Set.range fun x ↦ (κ x : R)) :=
  (isCompact_range (Units.continuous_val.comp (map_continuous κ))).isBounded

/-- Over a normed division ring {lean}`K` that is a normed $`\mathbb{Q}_p`-algebra, such as
$`\mathbb{C}_p`, the coordinate of a weight has norm less than one. The $`\mathbb{Z}_p`-algebra
structure and the ultrametric property of {lean}`K` needed by
{name}`TauCeti.WeightSpace.norm_coord_lt_one` come from the $`\mathbb{Q}_p`-algebra structure. -/
theorem norm_coord_lt_one_of_normedAlgebra {K : Type*} [NormedDivisionRing K]
    [NormedAlgebra ℚ_[p] K] (κ : WeightSpace p K) : ‖κ.coord‖ < 1 := by
  let : Algebra ℤ_[p] K := Algebra.compHom K (algebraMap ℤ_[p] ℚ_[p])
  have : IsBoundedSMul ℤ_[p] K := .of_norm_smul_le fun r x ↦ norm_smul_le (r : ℚ_[p]) x
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  exact norm_coord_lt_one κ

section Inclusion

variable (K : Type*) [SeminormedRing K] [NormedAlgebra ℚ_[p] K]

/-- The weight $`x \mapsto x` of $`\mathbb{Z}_p^x` with values in a normed $`\mathbb{Q}_p`-algebra
{lean}`K`. Its powers are the algebraic weights $`x \mapsto x^k`. -/
noncomputable def inclusion : WeightSpace p K where
  toMonoidHom := Units.map (padicIntAlgebraMap p K).toMonoidHom
  continuous_toFun :=
    Continuous.units_map _ (continuous_padicIntAlgebraMap (continuous_algebraMap ℚ_[p] K))

variable {K}

@[simp]
theorem coe_inclusion_apply (x : ℤ_[p]ˣ) :
    (inclusion K x : K) = padicIntAlgebraMap p K x :=
  (rfl)

/-- The weight $`x \mapsto x` preserves the distance of a unit of $`\mathbb{Z}_p` to $`1`. -/
theorem norm_coe_inclusion_apply_sub_one [NormOneClass K] (x : ℤ_[p]ˣ) :
    ‖(inclusion K x : K) - 1‖ = ‖(x : ℤ_[p]) - 1‖ := by
  rw [coe_inclusion_apply, ← map_one (padicIntAlgebraMap p K), ← map_sub, norm_padicIntAlgebraMap]

/-- Distinct units of $`\mathbb{Z}_p` give distinct values of the weight $`x \mapsto x` in a
nontrivial {lean}`K`. -/
theorem inclusion_injective [Nontrivial K] : Function.Injective (inclusion (p := p) K) :=
  fun x y hxy ↦ Units.ext <| padicIntAlgebraMap_injective (K := K) <| by
    rw [← coe_inclusion_apply, ← coe_inclusion_apply, hxy]

end Inclusion

section Construction

variable {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

/-- The weight with finite part {lean}`η` and coordinate {lean}`t`, for {lean}`t` topologically
nilpotent: $`x \mapsto \eta(x \bmod q) \cdot (1 + t)^s` where $`x = \omega(x \bmod q) \exp(q s)`,
the binomial power being Mathlib's {name}`PadicInt.addChar_of_value_at_one` applied to t and ht. -/
noncomputable def ofCoord (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) (t : R)
    (ht : Tendsto (t ^ ·) atTop (𝓝 0)) : WeightSpace p R :=
  ofAddChar η (PadicInt.addChar_of_value_at_one t ht)
    (PadicInt.continuous_addChar_of_value_at_one ht)

@[simp]
theorem coe_ofCoord_apply (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) (t : R)
    (ht : Tendsto (t ^ ·) atTop (𝓝 0)) (x : ℤ_[p]ˣ) :
    (ofCoord η t ht x : R) = η (padicIntUnitsEquivZModUnitsProd p x).1 *
      PadicInt.addChar_of_value_at_one t ht (padicIntUnitsEquivZModUnitsProd p x).2.toAdd :=
  (rfl)

@[simp]
theorem finiteChar_ofCoord (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) (t : R)
    (ht : Tendsto (t ^ ·) atTop (𝓝 0)) : (ofCoord η t ht).finiteChar = η := by
  ext δ
  simp

@[simp]
theorem coord_ofCoord (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) (t : R)
    (ht : Tendsto (t ^ ·) atTop (𝓝 0)) : (ofCoord η t ht).coord = t := by
  rw [ofCoord, coord_ofAddChar, PadicInt.addChar_of_value_at_one_def, add_sub_cancel_left]

@[simp]
theorem ofCoord_finiteChar_coord (κ : WeightSpace p R) :
    ofCoord κ.finiteChar κ.coord κ.tendsto_coord_pow = κ := by
  ext x
  rw [coe_ofCoord_apply, ← principalChar_eq_addChar_of_value_at_one,
    apply_eq_finiteChar_mul_principalChar]

end Construction

section Adic

/-! ### Weights in complete linearly topologised algebras

Over a complete separated linearly topologised $`\mathbb{Z}_p`-algebra $`S` the coordinate of every
weight satisfies {name}`PowerSeries.HasEval`, and the principal part is the binomial series
evaluated at it. -/

/-- The coordinate of a weight with values in a linearly topologised $`\mathbb{Z}_p`-algebra is
topologically nilpotent, so power series over $`\mathbb{Z}_p` can be evaluated at it. -/
theorem hasEval_coord {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [IsLinearTopology S S] [Algebra ℤ_[p] S] [ContinuousSMul ℤ_[p] S] (κ : WeightSpace p S) :
    PowerSeries.HasEval κ.coord := by
  rw [PowerSeries.hasEval_def, coord_eq_principalChar_one_sub]
  exact AddChar.isTopologicallyNilpotent_eval_one_sub κ.continuous_principalChar

variable {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra ℤ_[p] S]
  [ContinuousSMul ℤ_[p] S]

/-- The weight with finite part {lean}`η` and coordinate {lean}`z`, for {lean}`z` topologically
nilpotent in a complete linearly topologised $`\mathbb{Z}_p`-algebra:
$`x \mapsto \eta(x \bmod q) \cdot (1 + z)^s` where $`x = \omega(x \bmod q) \exp(q s)`, the binomial
power being the binomial series $`(1 + X)^s` evaluated at {lean}`z`
({name}`PadicInt.binomialAddChar`). -/
noncomputable def ofHasEval (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ) {z : S}
    (hz : PowerSeries.HasEval z) : WeightSpace p S :=
  ofAddChar η (PadicInt.binomialAddChar hz) (PadicInt.continuous_binomialAddChar hz)

@[simp]
theorem coe_ofHasEval_apply (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ) {z : S}
    (hz : PowerSeries.HasEval z) (x : ℤ_[p]ˣ) :
    (ofHasEval η hz x : S) = η (padicIntUnitsEquivZModUnitsProd p x).1 *
      PadicInt.binomialAddChar hz (padicIntUnitsEquivZModUnitsProd p x).2.toAdd :=
  (rfl)

@[simp]
theorem finiteChar_ofHasEval (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ) {z : S}
    (hz : PowerSeries.HasEval z) : (ofHasEval η hz).finiteChar = η :=
  finiteChar_ofAddChar _ _ _

@[simp]
theorem principalChar_ofHasEval (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ) {z : S}
    (hz : PowerSeries.HasEval z) : (ofHasEval η hz).principalChar = PadicInt.binomialAddChar hz :=
  principalChar_ofAddChar _ _ _

@[simp]
theorem coord_ofHasEval (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ) {z : S}
    (hz : PowerSeries.HasEval z) : (ofHasEval η hz).coord = z := by
  rw [ofHasEval, coord_ofAddChar, PadicInt.binomialAddChar_one, add_sub_cancel_left]

/-- The principal part of a weight with values in a complete linearly topologised
$`\mathbb{Z}_p`-algebra is the binomial character $`s \mapsto (1 + T_{\kappa})^s` of its coordinate.
-/
theorem principalChar_eq_binomialAddChar (κ : WeightSpace p S) :
    κ.principalChar = PadicInt.binomialAddChar κ.hasEval_coord :=
  PadicInt.eq_binomialAddChar _ κ.continuous_principalChar κ.principalChar_one_eq_one_add_coord

/-- *The binomial formula for a weight.* A weight {lean}`κ` with values in a complete linearly
topologised $`\mathbb{Z}_p`-algebra is $`\kappa(x) = \eta(x \bmod q) \cdot (1 + T_{\kappa})^s` for
$`x = \omega(x \bmod q) \exp(q s)`, where $`\eta` is its finite part and $`(1 + T_{\kappa})^s` is
the binomial series $`(1 + X)^s` evaluated at its coordinate $`T_{\kappa}`. -/
theorem apply_eq_finiteChar_mul_aeval_binomialSeries (κ : WeightSpace p S) (x : ℤ_[p]ˣ) :
    (κ x : S) = κ.finiteChar (padicIntUnitsEquivZModUnitsProd p x).1 *
      PowerSeries.aeval κ.hasEval_coord
        (PowerSeries.binomialSeries ℤ_[p] (padicIntUnitsEquivZModUnitsProd p x).2.toAdd) := by
  rw [apply_eq_finiteChar_mul_principalChar, principalChar_eq_binomialAddChar,
    PadicInt.binomialAddChar_apply]

@[simp]
theorem ofHasEval_finiteChar_coord (κ : WeightSpace p S) :
    ofHasEval κ.finiteChar κ.hasEval_coord = κ :=
  ext_finiteChar_coord (by simp) (by simp)

/-- *The adic universal property of the weights of $`\mathbb{Z}_p^x`.* Over a complete separated
linearly topologised $`\mathbb{Z}_p`-algebra {lean}`S`, every pair of a homomorphism
$`\eta : (\mathbb{Z}/q\mathbb{Z})^\times \to S^\times` and an element $`z \in S` at which power
series over $`\mathbb{Z}_p` can be evaluated is the finite part and the coordinate of exactly one
weight, namely {lean}`TauCeti.WeightSpace.ofHasEval η hz`. -/
theorem existsUnique_character_of_hasEval (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ) {z : S}
    (hz : PowerSeries.HasEval z) :
    ∃! κ : WeightSpace p S, κ.finiteChar = η ∧ κ.coord = z :=
  ⟨ofHasEval η hz, ⟨by simp, by simp⟩, fun κ ⟨hη, ht⟩ ↦
    ext_finiteChar_coord (by rw [hη, finiteChar_ofHasEval]) (by rw [ht, coord_ofHasEval])⟩

end Adic

section AdicNormed

variable {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [CompleteSpace S]
  [IsLinearTopology S S] [Algebra ℤ_[p] S] [IsBoundedSMul ℤ_[p] S]

/-- *The adic and normed constructions of weights agree* on a complete ultrametric normed
$`\mathbb{Z}_p`-algebra whose topology is also linear, such as $`\mathbb{Z}_p`. Topological
nilpotence {lean}`PowerSeries.HasEval z` is by definition the convergence $`z^n \to 0` assumed by
{name}`TauCeti.WeightSpace.ofCoord`. -/
theorem ofHasEval_eq_ofCoord (η : (ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ) {z : S}
    (hz : PowerSeries.HasEval z) : ofHasEval η hz = ofCoord η z hz :=
  ext_finiteChar_coord ((finiteChar_ofHasEval η hz).trans (finiteChar_ofCoord η z hz).symm)
    ((coord_ofHasEval η hz).trans (coord_ofCoord η z hz).symm)

end AdicNormed

end WeightSpace

section Equiv

variable (R : Type*) [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

/-- *The parametrisation of the weights of $`\mathbb{Z}_p^x`.* For a complete ultrametric normed
commutative $`\mathbb{Z}_p`-algebra {lean}`R` with contractive action, a weight $`\kappa` is
determined by its finite part $`\eta = \kappa \circ \omega`, a monoid homomorphism from
$`(\mathbb{Z}/q\mathbb{Z})^\times` to $`R^\times`, and its coordinate
$`T_{\kappa} = \kappa(\gamma) - 1`, which is topologically nilpotent, and every such pair arises. -/
noncomputable def weightSpaceEquiv :
    WeightSpace p R ≃
      ((ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) × {t : R // Tendsto (t ^ ·) atTop (𝓝 0)} where
  toFun κ := (κ.finiteChar, ⟨κ.coord, κ.tendsto_coord_pow⟩)
  invFun ηt := WeightSpace.ofCoord ηt.1 ηt.2 ηt.2.property
  left_inv := WeightSpace.ofCoord_finiteChar_coord
  right_inv ηt := by ext <;> simp

@[simp]
theorem weightSpaceEquiv_apply (κ : WeightSpace p R) :
    weightSpaceEquiv p R κ = (κ.finiteChar, ⟨κ.coord, κ.tendsto_coord_pow⟩) :=
  (rfl)

@[simp]
theorem weightSpaceEquiv_symm_apply
    (ηt : ((ZMod (p ^ padicUnitsDepth p))ˣ →* Rˣ) × {t : R // Tendsto (t ^ ·) atTop (𝓝 0)}) :
    (weightSpaceEquiv p R).symm ηt = WeightSpace.ofCoord ηt.1 ηt.2 ηt.2.property :=
  (rfl)

end Equiv

section AdicEquiv

variable (S : Type*) [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
  [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra ℤ_[p] S]
  [ContinuousSMul ℤ_[p] S]

/-- *The adic parametrisation of the weights of $`\mathbb{Z}_p^x`.* For a complete separated
linearly topologised commutative $`\mathbb{Z}_p`-algebra {lean}`S`, a weight $`\kappa` is determined
by its finite part $`\eta = \kappa \circ \omega`, a monoid homomorphism from
$`(\mathbb{Z}/q\mathbb{Z})^\times` to $`S^\times`, and its coordinate
$`T_{\kappa} = \kappa(\gamma) - 1`, at which power series over $`\mathbb{Z}_p` can be evaluated, and
every such pair arises, through {name}`TauCeti.WeightSpace.ofHasEval`. -/
noncomputable def adicWeightSpaceEquiv :
    WeightSpace p S ≃
      ((ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ) × {z : S // PowerSeries.HasEval z} where
  toFun κ := (κ.finiteChar, ⟨κ.coord, κ.hasEval_coord⟩)
  invFun ηz := WeightSpace.ofHasEval ηz.1 ηz.2.property
  left_inv := WeightSpace.ofHasEval_finiteChar_coord
  right_inv ηz := by ext <;> simp

@[simp]
theorem adicWeightSpaceEquiv_apply (κ : WeightSpace p S) :
    adicWeightSpaceEquiv p S κ = (κ.finiteChar, ⟨κ.coord, κ.hasEval_coord⟩) :=
  (rfl)

@[simp]
theorem adicWeightSpaceEquiv_symm_apply
    (ηz : ((ZMod (p ^ padicUnitsDepth p))ˣ →* Sˣ) × {z : S // PowerSeries.HasEval z}) :
    (adicWeightSpaceEquiv p S).symm ηz = WeightSpace.ofHasEval ηz.1 ηz.2.property :=
  (rfl)

end AdicEquiv

end TauCeti
