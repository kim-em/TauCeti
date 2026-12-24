/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# $`H^2(G_K, \mu_n)` is the $`n`-torsion of the cohomological Brauer group

Let $`K` be a field, $`K^s` a separable closure, $`G_K` = {name}`Field.absoluteGaloisGroup` $`K`
(the absolute Galois group of $`K`), and $`n` a natural number invertible in $`K`. The inclusion
$`\mu_n \subseteq (K^s)^x` induces

```
H²(G_K, μₙ) → H²(G_K, (Kˢ)ˣ),
```

and this map is injective with image the $`n`-torsion of $`H^2(G_K, (K^s)^x)`. Both facts are read
off the long exact sequence of the Kummer sequence $`1 \to \mu_n \to (K^s)^x \to (K^s)^x \to 1`
({name}`TauCeti.kummerShortExact`):

```
H¹(G_K, (Kˢ)ˣ) →δ¹→ H²(G_K, μₙ) → H²(G_K, (Kˢ)ˣ) →n→ H²(G_K, (Kˢ)ˣ).
```

* Injectivity is exactness at $`H^2(G_K, \mu_n)` together with Hilbert 90,
  $`H^1(G_K, (K^s)^x) = 0` ({name}`TauCeti.subsingleton_H1_unitsCoeff`).
* The image is exactness at $`H^2(G_K, (K^s)^x)`, once the map induced by the $`n`-th power map of
  $`(K^s)^x` is recognised as multiplication by $`n` on $`H^2`
  ({forward}`TauCeti.explicitCoeff2_kummerShortExact_proj`).

The argument runs in the explicit low-degree model, where the long exact sequence lives, and the
result is transported to Mathlib's $`\operatorname{continuousCohomology}(2)` through the comparison
{name}`TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology` and its naturality in
coefficient maps, {name}`TauCeti.ContCohomology.explicitH2AddEquivContinuousCohomology_coeffMap`.

This is how the $`n`-torsion subgroup of the Brauer group is seen cohomologically: for a local field
the local invariant identifies the $`n`-torsion of $`H^2(G_K, (K^s)^x)` with
$`(1/n)\mathbb{Z}/\mathbb{Z}`, and composing with the injection here gives
$`H^2(G_K, \mu_n) \simeq \mathbb{Z}/n`.

## Main definitions

* {forward}`TauCeti.kummerCoeffToUnits`: the inclusion $`\mu_n \subseteq (K^s)^x` as a morphism of
  canonical coefficient objects.
* {forward}`TauCeti.h2KummerToUnits`: the induced map $`H^2(G_K, \mu_n) \to H^2(G_K, (K^s)^x)` on
  Mathlib's continuous cohomology.

## Main results

* {forward}`TauCeti.explicitCoeff2_kummerShortExact_incl_injective` and
  {forward}`TauCeti.mem_range_explicitCoeff2_kummerShortExact_incl_iff`: injectivity and the image,
  on the explicit model.
* {forward}`TauCeti.H2pi_kummerCoeff_eq_zero_iff`: a continuous $`2`-cocycle into $`\mu_n` has zero
  class in $`H^2(G_K, \mu_n)` exactly when, read in $`(K^s)^x`, it is a continuous $`2`-coboundary.
* {forward}`TauCeti.explicitCoeff2_kummerShortExact_restrict_incl_injective` and
  {forward}`TauCeti.mem_range_explicitCoeff2_kummerShortExact_restrict_incl_iff`: the corresponding
  statements for subgroups; injectivity requires the subgroup to be closed.
* {forward}`TauCeti.H2pi_kummerCoeff_eq_zero_iff_of_isClosed`: the coboundary criterion for a closed
  subgroup of $`G_K`.
* {forward}`TauCeti.explicitCor2_kummerCoeff_bijective_of_unitsCoeff_bijective`: bijectivity of
  corestriction on roots-of-unity coefficients, assuming bijectivity on units coefficients.
* {forward}`TauCeti.h2KummerToUnits_injective`: $`H^2(G_K, \mu_n) \to H^2(G_K, (K^s)^x)` is
  injective.
* {forward}`TauCeti.h2KummerToUnits_range`: its image is the $`n`-torsion.

## References

* J.-P. Serre, _Galois Cohomology_, Chapter II, §5.2, Theorem 2 and its proof.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (6.2.1) and the
  exact sequence following it.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

universe u

/-! ### The explicit model -/

section Explicit

variable (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K))

/-- The map on explicit $`H^2` induced by the {lean}`n`-th power map of $`(K^s)^x` is multiplication
by {lean}`n`: in additive notation the power map is $`n \cdot \cdot`, and a coefficient map acts on
cocycles by postcomposition. -/
@[simp]
theorem explicitCoeff2_kummerShortExact_proj (x : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) :
    explicitCoeff2 _ _ (kummerShortExact K n hn).projDistribMulActionHom
      continuous_of_discreteTopology x = n • x := by
  induction x using QuotientAddGroup.induction_on with
  | H c =>
    rw [explicitCoeff2_mk, ← QuotientAddGroup.mk_nsmul]
    refine congrArg _ (Subtype.ext (funext fun p => ?_))
    refine (cocyclesMap2_apply _ _ _ _ _ _ _ _ c p.1 p.2).trans ?_
    simp [unitsCoeffPow_eq_nsmul]

/-- *$`H^2(G_K, \mu_n) \to H^2(G_K, (K^s)^x)` is injective*, on the explicit model. -/
theorem explicitCoeff2_kummerShortExact_incl_injective :
    Function.Injective (explicitCoeff2 _ _ (kummerShortExact K n hn).inclDistribMulActionHom
      continuous_of_discreteTopology) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : x ∈ (kummerShortExact K n hn).explicitDelta1.range := by
    rw [(kummerShortExact K n hn).explicitLongExact_H2A]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  rw [Subsingleton.elim y 0, map_zero]

include hn in
variable {K} in
/-- *A $`2`-cocycle into $`\mu_n` bounds in $`\mu_n` exactly when it bounds in $`(K^s)^x`.* For
{lean}`n` invertible in {lean}`K`, a continuous $`2`-cocycle $`z : G_K \times G_K \to \mu_n` has
zero class in $`H^2(G_K, \mu_n)` if and only if its composite with the inclusion
$`\mu_n \subseteq (K^s)^x` is the coboundary of a continuous $`1`-cochain $`G_K \to (K^s)^x`. -/
theorem H2pi_kummerCoeff_eq_zero_iff (z : Z2 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :
    (z : H2 (AbsoluteGaloisGroup K) (KummerCoeff K n)) = 0 ↔
      (fun q => kummerCoeffIncl K n ((z : _ × _ → KummerCoeff K n) q)) ∈
        B2 (AbsoluteGaloisGroup K) (UnitsCoeff K) := by
  rw [← (explicitCoeff2_kummerShortExact_incl_injective K hn).eq_iff, map_zero,
    explicitCoeff2_mk, H2pi_eq_zero_iff]
  -- the coefficient map acts on cocycles by postcomposition with the inclusion
  refine Iff.of_eq (congrArg (· ∈ B2 _ _) (funext fun ⟨g, h⟩ => ?_))
  simp [cochainsMap2_apply]

/-- *The image of $`H^2(G_K, \mu_n)` in $`H^2(G_K, (K^s)^x)` is the {lean}`n`-torsion*, on the
explicit model. -/
-- Not `@[simp]`: simplifying the explicit quotient's additive structure exceeds the simp
-- linter's deterministic typeclass-synthesis budget. Use this theorem explicitly to rewrite
-- image membership.
theorem mem_range_explicitCoeff2_kummerShortExact_incl_iff
    (x : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) :
    x ∈ (explicitCoeff2 _ _ (kummerShortExact K n hn).inclDistribMulActionHom
      continuous_of_discreteTopology).range ↔ n • x = 0 := by
  rw [(kummerShortExact K n hn).explicitLongExact_H2B, AddMonoidHom.mem_ker,
    explicitCoeff2_kummerShortExact_proj]

end Explicit

/-! ### Subgroups -/

section Subgroup

variable (K : Type u) [Field K] {n : ℕ} (hn : IsUnit (n : K))
  (U : Subgroup (AbsoluteGaloisGroup K))

/-- The Kummer coefficient inclusion is injective on $`H^2` of every closed subgroup of $`G_K`. -/
theorem explicitCoeff2_kummerShortExact_restrict_incl_injective
    (hU : IsClosed (U : Set (AbsoluteGaloisGroup K))) :
    Function.Injective (explicitCoeff2 U (KummerCoeff K n)
      ((kummerShortExact K n hn).restrict U).inclDistribMulActionHom
      continuous_of_discreteTopology) := by
  -- Hilbert 90 for this subgroup kills the preceding connecting map.
  have := subsingleton_H1_unitsCoeff_of_isClosed K U hU
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : x ∈ ((kummerShortExact K n hn).restrict U).explicitDelta1.range := by
    rw [((kummerShortExact K n hn).restrict U).explicitLongExact_H2A]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  rw [Subsingleton.elim y 0, map_zero]

include hn in
variable {K U} in
/-- *A $`2`-cocycle into $`\mu_n` bounds in $`\mu_n` exactly when it bounds in $`(K^s)^x`*, for a
closed subgroup {lean}`U` of $`G_K`: for {lean}`n` invertible in {lean}`K`, a continuous
$`2`-cocycle $`z : U \times U \to \mu_n` has zero class in $`H^2(U, \mu_n)` if and only if its
composite with the inclusion $`\mu_n \subseteq (K^s)^x` is the coboundary of a continuous
$`1`-cochain $`U \to (K^s)^x`. -/
theorem H2pi_kummerCoeff_eq_zero_iff_of_isClosed
    (hU : IsClosed (U : Set (AbsoluteGaloisGroup K))) (z : Z2 U (KummerCoeff K n)) :
    (z : H2 U (KummerCoeff K n)) = 0 ↔
      (fun q => kummerCoeffIncl K n ((z : U × U → KummerCoeff K n) q)) ∈
        B2 U (UnitsCoeff K) := by
  rw [← (explicitCoeff2_kummerShortExact_restrict_incl_injective K hn U hU).eq_iff, map_zero,
    explicitCoeff2_mk, H2pi_eq_zero_iff]
  -- the coefficient map acts on cocycles by postcomposition with the inclusion
  refine Iff.of_eq (congrArg (· ∈ B2 _ _) (funext fun ⟨g, h⟩ => ?_))
  simp [cochainsMap2_apply]

/-- The image of the Kummer coefficient inclusion on $`H^2` of any subgroup of $`G_K` is precisely
its {lean}`n`-torsion. Unlike injectivity, this image statement does not require closedness. -/
theorem mem_range_explicitCoeff2_kummerShortExact_restrict_incl_iff
    (x : H2 U (UnitsCoeff K)) :
    x ∈ (explicitCoeff2 U (KummerCoeff K n)
      ((kummerShortExact K n hn).restrict U).inclDistribMulActionHom
      continuous_of_discreteTopology).range ↔ n • x = 0 := by
  rw [((kummerShortExact K n hn).restrict U).explicitLongExact_H2B,
    AddMonoidHom.mem_ker,
    explicitCoeff2_eq_nsmul U (UnitsCoeff K) _ continuous_of_discreteTopology
      (fun m => by
        rw [DiscreteShortExact.projDistribMulActionHom_apply, DiscreteShortExact.restrict_proj,
          kummerShortExact_proj, unitsCoeffPow_eq_nsmul])]

include hn

/-- If corestriction on $`H^2` with units coefficients is bijective, so is corestriction
with roots-of-unity coefficients, for every exponent invertible in the field. -/
theorem explicitCor2_kummerCoeff_bijective_of_unitsCoeff_bijective [U.FiniteIndex]
    (hU : IsOpen (U : Set (AbsoluteGaloisGroup K)))
    (hc : Function.Bijective (explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) U hU)) :
    Function.Bijective (explicitCor2 (AbsoluteGaloisGroup K) (KummerCoeff K n) U hU) := by
  let S := kummerShortExact K n hn
  let i := explicitCoeff2 (AbsoluteGaloisGroup K) (KummerCoeff K n)
    S.inclDistribMulActionHom continuous_of_discreteTopology
  let j := explicitCoeff2 U (KummerCoeff K n)
    (S.restrict U).inclDistribMulActionHom continuous_of_discreteTopology
  let c := explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) U hU
  let d := explicitCor2 (AbsoluteGaloisGroup K) (KummerCoeff K n) U hU
  have hi : Function.Injective i := explicitCoeff2_kummerShortExact_incl_injective K hn
  have hj : Function.Injective j :=
    explicitCoeff2_kummerShortExact_restrict_incl_injective K hn U (U.isClosed_of_isOpen hU)
  have hcomm (x : H2 U (KummerCoeff K n)) : c (j x) = i (d x) := by
    simp only [c, j, i, d, explicitCoeff2_eq_explicitMap2,
      DiscreteShortExact.coe_addMonoidHom_inclDistribMulActionHom, DiscreteShortExact.restrict_incl]
    exact explicitCor2_explicitMap2_id (AbsoluteGaloisGroup K) (KummerCoeff K n) U hU
      S.incl continuous_of_discreteTopology S.incl_equivariant x
  refine ⟨fun x y h => hj (hc.1 (by rw [hcomm, hcomm, h])), fun y => ?_⟩
  obtain ⟨z, hz⟩ := hc.2 (i y)
  have hny : n • i y = 0 :=
    (mem_range_explicitCoeff2_kummerShortExact_incl_iff K hn (i y)).1 ⟨y, rfl⟩
  have hnz : n • z = 0 := hc.1 (by rw [map_nsmul, hz, hny, map_zero])
  obtain ⟨x, hx⟩ :=
    (mem_range_explicitCoeff2_kummerShortExact_restrict_incl_iff K hn U z).2 hnz
  exact ⟨x, hi (by rw [← hcomm, hx, hz])⟩

end Subgroup

/-! ### The canonical object -/

/-- The absolute Galois group is locally compact, being compact and Hausdorff. Instance search
does not find this within its default budget under the imports of this file, so it is assembled
here from the Krull topology being Hausdorff. -/
local instance {K : Type u} [Field K] : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

variable (K : Type u) [Field K] (n : ℕ)

/-- The inclusion $`\mu_n \subseteq (K^s)^x` as a morphism of canonical coefficient objects over
$`G_K`. -/
def kummerCoeffToUnits :
    ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K n) ⟶
      ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K) :=
  ofDiscreteModuleMap (kummerCoeffIncl K n).toIntLinearMap (kummerCoeffIncl_equivariant K n)

/-- The morphism {name}`kummerCoeffToUnits` is the inclusion $`\mu_n \subseteq (K^s)^x` on elements.
-/
@[simp]
theorem kummerCoeffToUnits_hom_apply (x : KummerCoeff K n) :
    (kummerCoeffToUnits K n).hom x = kummerCoeffIncl K n x :=
  (rfl)

/-- *The map $`H^2(G_K, \mu_n) \to H^2(G_K, (K^s)^x)`* induced by the inclusion
$`\mu_n \subseteq (K^s)^x`, on Mathlib's continuous cohomology. It is how the {lean}`n`-torsion
subgroup of $`H^2` sits inside the cohomological Brauer group: injective
({forward}`TauCeti.h2KummerToUnits_injective`) with image the {lean}`n`-torsion
({forward}`TauCeti.h2KummerToUnits_range`) when {lean}`n` is invertible in {lean}`K`. -/
def h2KummerToUnits :
    continuousCohomology 2 (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (KummerCoeff K n)) ⟶
      continuousCohomology 2 (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K)) :=
  ContinuousCohomology.coeffMap (kummerCoeffToUnits K n) 2

/-- The defining equation of {name}`h2KummerToUnits`: it is the coefficient map of the inclusion
{lean}`kummerCoeffToUnits K n`. -/
theorem h2KummerToUnits_def :
    h2KummerToUnits K n = ContinuousCohomology.coeffMap (kummerCoeffToUnits K n) 2 :=
  (rfl)

variable {K n}

/-- The comparison with the explicit model carries the explicit coefficient map of
$`\mu_n \subseteq (K^s)^x` to {name}`h2KummerToUnits`. -/
theorem h2KummerToUnits_explicitH2AddEquivContinuousCohomology
    (x : H2 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :
    (h2KummerToUnits K n).hom (explicitH2AddEquivContinuousCohomology _ _ x) =
      explicitH2AddEquivContinuousCohomology _ _
        (explicitCoeff2 _ _ (kummerCoeffInclHom K n) continuous_of_discreteTopology x) := by
  simpa only [h2KummerToUnits_def, kummerCoeffToUnits, kummerCoeffInclHom_toAddMonoidHom] using
    explicitH2AddEquivContinuousCohomology_coeffMap
      (AbsoluteGaloisGroup K) (KummerCoeff K n) (UnitsCoeff K) (kummerCoeffInclHom K n) x

/-- *$`H^2(G_K, \mu_n) \to H^2(G_K, (K^s)^x)` is injective* for {lean}`n` invertible in {lean}`K`.
-/
theorem h2KummerToUnits_injective (hn : IsUnit (n : K)) :
    Function.Injective (h2KummerToUnits K n).hom := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := (explicitH2AddEquivContinuousCohomology _ _).surjective x
  obtain ⟨y, rfl⟩ := (explicitH2AddEquivContinuousCohomology _ _).surjective y
  rw [h2KummerToUnits_explicitH2AddEquivContinuousCohomology,
    h2KummerToUnits_explicitH2AddEquivContinuousCohomology] at hxy
  apply congrArg _
  apply explicitCoeff2_kummerShortExact_incl_injective K hn
  simpa only [kummerShortExact_inclDistribMulActionHom] using
    (explicitH2AddEquivContinuousCohomology _ _).injective hxy

/-- *The image of $`H^2(G_K, \mu_n)` in $`H^2(G_K, (K^s)^x)` is the {lean}`n`-torsion* for {lean}`n`
invertible in {lean}`K`. -/
-- Not `@[simp]`: the invertibility witness does not occur in the left-hand side, so the simplifier
-- cannot infer it and the rule would never apply.
theorem h2KummerToUnits_range (hn : IsUnit (n : K))
    (x : continuousCohomology 2 (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) (UnitsCoeff K))) :
    (∃ y, (h2KummerToUnits K n).hom y = x) ↔ n • x = 0 := by
  obtain ⟨x, rfl⟩ := (explicitH2AddEquivContinuousCohomology _ _).surjective x
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff,
    ← mem_range_explicitCoeff2_kummerShortExact_incl_iff K hn]
  rw [kummerShortExact_inclDistribMulActionHom]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := (explicitH2AddEquivContinuousCohomology _ _).surjective y
    rw [h2KummerToUnits_explicitH2AddEquivContinuousCohomology] at hy
    exact ⟨y, (explicitH2AddEquivContinuousCohomology _ _).injective hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, h2KummerToUnits_explicitH2AddEquivContinuousCohomology y⟩

end TauCeti
