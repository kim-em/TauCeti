/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere
public import TauCeti.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.Fiber
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of the map from a modular curve to the level-one curve

A subgroup $`H \le \operatorname{SL}(2, \mathbb{Z})` acts on the upper half-plane through its image
{name}`Subgroup.map` of $`H` under {name}`sl2zToPSL2R` in $`\operatorname{PSL}(2, \mathbb{R})`, a
subgroup of the level-one group $`\operatorname{PSL}(2, \mathbb{Z})`. The inclusion induces the map
$`X(H) \to X(1)` of compactified quotients, whose degree is the index of the inclusion
({name}`Subgroup.degree_compactifiedQuotientMap`), and that index is
$`[\operatorname{SL}(2, \mathbb{Z}) : \pm H]` ({name}`Subgroup.relIndex_map_sl2zToPSL2R`),
equivalently the index in $`\operatorname{PSL}(2, \mathbb{Z})` of the image of $`H` in
$`\operatorname{PSL}(2, \mathbb{Z})`
({name (scope := "TauCeti.GroupTheory.QuotientGroup.Index")}`Subgroup.index_map_mk'_eq_index_sup`).
It is not $`[\operatorname{SL}(2, \mathbb{Z}) : H]` in general: the two differ by a factor $`2`
exactly when $`-I \notin H`.

For $`\Gamma_0(N)`, which contains $`-I`, the degree is
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] = N \prod_{p \mid N} (1 + 1/p)`; for
$`\Gamma_1(N)` with $`N \ge 3`, which does not, it is half of
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(N)]`. This degree is the quantity $`d` in the genus
formula $`g = 1 + d/12 - \varepsilon_2/4 - \varepsilon_3/3 - \varepsilon_\infty/2` for $`X(H)`.

## Main statements

* {forward}`Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R`: the map $`X(H) \to X(1)` has
  degree $`[\operatorname{SL}(2, \mathbb{Z}) : \pm H]`.
* {forward}`Subgroup.finsum_localMultiplicity_compactifiedQuotientMap_map_sl2zToPSL2R_ofCusp`: the
  cusp widths of $`H`, the local multiplicities of $`X(H) \to X(1)` at the cusps, add up to
  $`[\operatorname{SL}(2, \mathbb{Z}) : \pm H]`.
* {forward}`Subgroup.degree_jFiniteHolomorphicMap_comp_compactifiedQuotientFiniteHolomorphicMap`:
  the map from $`X(H)` to the j-sphere has the degree of $`X(H) \to X(1)`.
* {forward}`CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma0` and
  {forward}`CongruenceSubgroup.degree_compactifiedQuotientMap_Gamma0_mul_prod_primeFactors`: the
  degree of $`X_0(N) \to X(1)` is
  $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)] = N \prod_{p \mid N} (1 + 1/p)`.
* {forward}`CongruenceSubgroup.degree_jFiniteHolomorphicMap_comp_Gamma0_eq_card_primitiveReps`
  computes the degree of the map from $`X_0(N)` to the j-sphere as the number of primitive
  determinant-$`N` representatives.
* {forward}`CongruenceSubgroup.two_mul_degree_compactifiedQuotientMap_Gamma1`: for $`N \ge 3` the
  degree of $`X_1(N) \to X(1)` is half of $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(N)]`.

## References

* Fred Diamond and Jerry Shurman, _A First Course in Modular Forms_, Exercise 1.2.3 and §3.1.
-/

public noncomputable section

open TauCeti.RiemannSurface CongruenceSubgroup
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

/-- *The degree of $`X(H) \to X(1)`.* For a finite-index subgroup
$`H \le \operatorname{SL}(2, \mathbb{Z})`, the map of compactified modular curves induced by
$`H \le \operatorname{SL}(2, \mathbb{Z})` has degree $`[\operatorname{SL}(2, \mathbb{Z}) : \pm H]`,
which is the index of the image of {lean}`H` in $`\operatorname{PSL}(2, \mathbb{Z})`
({name (scope := "TauCeti.GroupTheory.QuotientGroup.Index")}`Subgroup.index_map_mk'_eq_index_sup`).
-/
theorem degree_compactifiedQuotientMap_map_sl2zToPSL2R [H.FiniteIndex] :
    degree (compactifiedQuotientMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) =
      H.withCenter.index := by
  rw [degree_compactifiedQuotientMap, ← relIndex, relIndex_map_sl2zToPSL2R]

/-- *The cusp widths add up to the degree.* For a finite-index subgroup
$`H \le \operatorname{SL}(2, \mathbb{Z})`, the local multiplicities of $`X(H) \to X(1)` at the cusps
of $`X(H)`, which are the cusp widths, add up to $`[\operatorname{SL}(2, \mathbb{Z}) : \pm H]`: the
cusps of $`X(H)` form the fibre over the single cusp of $`X(1)`. -/
theorem finsum_localMultiplicity_compactifiedQuotientMap_map_sl2zToPSL2R_ofCusp
    [H.FiniteIndex] :
    ∑ᶠ C : (H.map sl2zToPSL2R).CuspOrbit,
      localMultiplicity (compactifiedQuotientMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)
        (CompactifiedQuotient.ofCusp C) = H.withCenter.index := by
  have h := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  let e : (H.map sl2zToPSL2R).CuspOrbit ≃ _ :=
    (Equiv.subtypeUnivEquiv fun D ↦ Subsingleton.elim (cuspOrbitMap h D) default).symm.trans
      (cuspOrbitFiberEquivCompactifiedFiber h default)
  rw [← relIndex_map_sl2zToPSL2R, relIndex,
    ← sum_localMultiplicity_compactifiedQuotientMap_fiber_ofCusp h default, ← finsum_comp_equiv e]
  simp only [e, Equiv.trans_apply, cuspOrbitFiberEquivCompactifiedFiber_apply,
    Equiv.subtypeUnivEquiv_symm_apply]

/-- *The map from $`X(H)` to the j-sphere has the degree of $`X(H) \to X(1)`*: the modular invariant
identifies $`X(1)` with the sphere with degree $`1` ({name}`TauCeti.ModularGroup.degree_jSphere`).
-/
theorem degree_jFiniteHolomorphicMap_comp_compactifiedQuotientFiniteHolomorphicMap
    [H.FiniteIndex] :
    degree (TauCeti.ModularGroup.jFiniteHolomorphicMap.comp
      (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
        H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)) =
      degree (compactifiedQuotientMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) := by
  rw [degree_comp, TauCeti.ModularGroup.coe_jFiniteHolomorphicMap,
    TauCeti.ModularGroup.degree_jSphere, one_mul,
    TauCeti.Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]

end Subgroup

namespace CongruenceSubgroup

variable (N : ℕ) [NeZero N]

/-- *The degree of $`X_0(N) \to X(1)`* is $`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_0(N)]`: as
$`-I \in \Gamma_0(N)`, no factor $`2` is lost on passing to $`\operatorname{PSL}(2, \mathbb{Z})`. -/
theorem degree_compactifiedQuotientMap_Gamma0 :
    degree (Subgroup.compactifiedQuotientMap
      (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) = (Gamma0 N).index := by
  rw [Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R, Gamma0_withCenter]

/-- On X₀(N) the degree of the map to the j-line is the number of primitive
determinant-N representatives. -/
theorem degree_jFiniteHolomorphicMap_comp_Gamma0_eq_card_primitiveReps :
    degree (TauCeti.ModularGroup.jFiniteHolomorphicMap.comp
      (TauCeti.Fuchsian.compactifiedQuotientFiniteHolomorphicMap
        (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R)) =
      (FixedDetMatrices.primitiveReps (N : ℤ)).card := by
  rw [Subgroup.degree_jFiniteHolomorphicMap_comp_compactifiedQuotientFiniteHolomorphicMap,
    degree_compactifiedQuotientMap_Gamma0, Gamma0_index_eq_card_primitiveReps]

/-- *The degree of $`X_0(N) \to X(1)` is $`N \prod_{p \mid N} (1 + 1/p)`*, with the denominators
cleared. -/
theorem degree_compactifiedQuotientMap_Gamma0_mul_prod_primeFactors :
    degree (Subgroup.compactifiedQuotientMap
      (Gamma0 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) *
        ∏ p ∈ N.primeFactors, p = N * ∏ p ∈ N.primeFactors, (p + 1) := by
  rw [degree_compactifiedQuotientMap_Gamma0, Gamma0_index_mul_prod_primeFactors]

/-- *The degree of $`X_1(N) \to X(1)` for $`N \ge 3`* is half of
$`[\operatorname{SL}(2, \mathbb{Z}) : \Gamma_1(N)]`: there $`-I \notin \Gamma_1(N)`, so each coset
by the image of $`\Gamma_1(N)` in $`\operatorname{PSL}(2, \mathbb{Z})` comes from two cosets of
$`\Gamma_1(N)`. -/
theorem two_mul_degree_compactifiedQuotientMap_Gamma1 (hN : 3 ≤ N) :
    2 * degree (Subgroup.compactifiedQuotientMap
      (Gamma1 N).map_sl2zToPSL2R_le_range_psl2zToPSL2R) = (Gamma1 N).index := by
  rw [Subgroup.degree_compactifiedQuotientMap_map_sl2zToPSL2R,
    Matrix.SpecialLinearGroup.index_eq_two_mul_index_withCenter_of_neg_one_notMem
      (neg_one_notMem_Gamma1 hN)]

end CongruenceSubgroup
