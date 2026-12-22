/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Iterate.Basic
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition
import TauCeti.RingTheory.Huber.LocalizationTopology.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# Strongly sheafy Huber rings

Hansen and Kedlaya call a Huber ring $`A` _strongly sheafy_ when every completed restricted
power-series algebra $`A\langle X_1, \ldots, X_n\rangle`, $`n \ge 0`, is sheafy. Sheafiness of $`A`
alone is not known to pass to finite étale $`A`-algebras (Kedlaya–Liu, Remark 8.2.18); strong
sheafiness is the stronger hypothesis Hansen and Kedlaya introduce so that sheafiness survives the
constructions of étale geometry. It contains the strongly noetherian Tate rings and the stably
sheafy rings.

The definition is stated for an arbitrary Huber ring. Since $`A\langle X_1, \ldots, X_n\rangle` is
formed through the separated completion, it only depends on the completion of $`A`, and so does
strong sheafiness.

## Main definitions

* {forward}`TauCeti.Huber.IsStronglySheafy`: every $`A\langle X_1, \ldots, X_n\rangle` is sheafy
  ({name}`TauCeti.Huber.IsSheafyRing`).

## Main results

* {forward}`TauCeti.Huber.IsStronglySheafy.isSheafyRing`: a strongly sheafy ring is sheafy, the case
  $`n = 0`.
* {forward}`TauCeti.Huber.IsStronglySheafy.restrictedMvPowerSeriesCompletion`:
  $`A\langle X_1, \ldots, X_m\rangle` is strongly sheafy when $`A` is, by the iteration isomorphism
  $`A\langle X_1, \ldots, X_m\rangle\langle Y_1, \ldots, Y_n\rangle \cong A\langle X, Y\rangle`.
* {forward}`IsDenseInducing.isStronglySheafy_iff`, {forward}`TauCeti.Huber.isStronglySheafy_congr`,
  {forward}`TauCeti.Huber.isStronglySheafy_congr_topology`,
  {forward}`TauCeti.Huber.isStronglySheafy_completion_iff` and
  {forward}`TauCeti.Huber.PairOfDefinition.isStronglySheafy_completion_locTopology_denom_one`:
  strong sheafiness is invariant under dense inducing ring maps, under isomorphisms of topological
  rings, under equal topologies, and under completion (in particular at the trivial localisation
  $`A\langle T/1\rangle`).
* {forward}`TauCeti.Huber.IsStronglySheafy.of_isStronglyNoetherian`: strongly noetherian Tate rings,
  in particular complete nonarchimedean fields and their affinoid algebras, are strongly sheafy.
* {forward}`TauCeti.Huber.IsStronglySheafy.of_isStablySheafyRing`: stably sheafy rings are strongly
  sheafy, each $`A\langle X_1, \ldots, X_n\rangle` being topologically of finite type over
  {forward_lean}`Â`.

## References

* \[D. Hansen and K. S. Kedlaya, _Sheafiness criteria for Huber rings_\], §4, Definition 4.1.
* \[K. S. Kedlaya and R. Liu, _Relative p-adic Hodge theory: foundations_\], §8.2, Remark 8.2.18.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Definition 8.26.
-/

public section

open UniformSpace

namespace TauCeti.Huber

universe u

section Definition

variable (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- *Hansen–Kedlaya, Definition 4.1*: a Huber ring {lean}`A` is _strongly sheafy_ when every
completed restricted power-series algebra $`A\langle X_1, \ldots, X_n\rangle`, $`n \ge 0`, is sheafy
in the sense of {name}`TauCeti.Huber.IsSheafyRing`. -/
def IsStronglySheafy : Prop :=
  ∀ n : ℕ, IsSheafyRing (restrictedMvPowerSeriesCompletion n A)

variable {A}

/-- Unfolding lemma for the sealed definition {name}`TauCeti.Huber.IsStronglySheafy`. -/
theorem isStronglySheafy_iff :
    IsStronglySheafy A ↔ ∀ n : ℕ, IsSheafyRing (restrictedMvPowerSeriesCompletion n A) :=
  (Iff.rfl)

/-- *$`A\langle X_1, \ldots, X_m\rangle` is strongly sheafy when {lean}`A` is*: its restricted
power-series algebras $`A\langle X_1, \ldots, X_m\rangle\langle Y_1, \ldots, Y_n\rangle` are, as
topological rings, the algebras $`A\langle X_1, \ldots, X_m, Y_1, \ldots, Y_n\rangle`
({name}`TauCeti.Huber.iterateRingEquiv`). -/
theorem IsStronglySheafy.restrictedMvPowerSeriesCompletion (h : IsStronglySheafy A) (m : ℕ) :
    IsStronglySheafy (restrictedMvPowerSeriesCompletion m A) := fun n ↦
  (isSheafyRing_iff_of_ringEquiv _
    (continuous_iterateRingEquiv isWeightFamily_one_weight isWeightFamily_one_weight
      isWeightFamily_one_weight (fun _ ↦ rfl) fun _ ↦ by simp [Completion.coe_one])
    (continuous_iterateRingEquiv_symm ..)).mp (isStronglySheafy_iff.mp h (m + n))

end Definition

/-! ### Transport -/

section Transport

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]

/-- *Strong sheafiness is invariant under a dense inducing ring map*: if $`\varphi : A \to B` is
dense inducing, then {lean}`A` is strongly sheafy exactly when {lean}`B` is. -/
-- The completed restricted power-series algebras over `A` and over `B` are isomorphic as
-- topological rings, by `IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv`.
theorem _root_.IsDenseInducing.isStronglySheafy_iff {φ : A →+* B} (hφ : IsDenseInducing φ) :
    IsStronglySheafy A ↔ IsStronglySheafy B :=
  forall_congr' fun _ ↦ isSheafyRing_iff_of_ringEquiv _
    hφ.continuous_restrictedMvPowerSeriesCompletionEquiv
    hφ.continuous_restrictedMvPowerSeriesCompletionEquiv_symm

/-- *Strong sheafiness is invariant under isomorphisms of topological rings.* -/
theorem isStronglySheafy_congr (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    IsStronglySheafy A ↔ IsStronglySheafy B :=
  IsDenseInducing.isStronglySheafy_iff (φ := (e : A →+* B))
    (Homeomorph.mk e.toEquiv he he').isDenseEmbedding.isDenseInducing

/-- *Strong sheafiness is invariant under equality of topologies.* -/
theorem isStronglySheafy_congr_topology {R : Type u} [CommRing R]
    {t₁ t₂ : TopologicalSpace R} [ht₁ : @IsTopologicalRing R t₁ _]
    [hh₁ : @IsHuberRing R _ t₁ ht₁] [ht₂ : @IsTopologicalRing R t₂ _]
    [hh₂ : @IsHuberRing R _ t₂ ht₂] (ht : t₁ = t₂) :
    @IsStronglySheafy R _ t₁ ht₁ hh₁ ↔ @IsStronglySheafy R _ t₂ ht₂ hh₂ := by
  subst ht
  rfl

end Transport

/-! ### Uniform Huber rings -/

section Uniform

variable {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A]

/-- *Strong sheafiness is invariant under completion*: the completion {forward_lean}`Â` of a Huber
ring {lean}`A` is strongly sheafy exactly when {lean}`A` is. -/
@[simp]
theorem isStronglySheafy_completion_iff : IsStronglySheafy (Completion A) ↔ IsStronglySheafy A :=
  (Completion.isDenseInducing_coe.isStronglySheafy_iff (φ := Completion.coeRingHom)).symm

/-- *A strongly sheafy Huber ring is sheafy*: this is the case $`n = 0` of the definition, since
$`A\langle\rangle` is the completion of the ring {lean}`A` of power series in no variables. -/
theorem IsStronglySheafy.isSheafyRing (h : IsStronglySheafy A) : IsSheafyRing A :=
  (isSheafyRing_iff_of_ringEquiv _ (continuous_weightedRestrictedSubringFinZeroEquiv _)
    (continuous_weightedRestrictedSubringFinZeroEquiv_symm _)).mp
    (isSheafyRing_completion_iff.mp (isStronglySheafy_iff.mp h 0))

/-- *Stably sheafy Huber rings are strongly sheafy*: each $`A\langle X_1, \ldots, X_n\rangle` is a
complete Hausdorff Huber ring topologically of finite type over {forward_lean}`Â`, presented by
$`\hat{A}\langle X_1, \ldots, X_n\rangle \cong A\langle X_1, \ldots, X_n\rangle`. -/
theorem IsStronglySheafy.of_isStablySheafyRing (h : IsStablySheafyRing.{u, u} A) :
    IsStronglySheafy A := fun n ↦ by
  let e := IsDenseInducing.restrictedMvPowerSeriesCompletionEquiv
    (φ := (Completion.coeRingHom : A →+* Completion A)) n Completion.isDenseInducing_coe
  have he : IsOpenQuotientMap e.symm := (Homeomorph.mk e.symm.toEquiv
    (IsDenseInducing.continuous_restrictedMvPowerSeriesCompletionEquiv_symm ..)
    (IsDenseInducing.continuous_restrictedMvPowerSeriesCompletionEquiv ..)).isOpenQuotientMap
  exact isStablySheafyRing_iff.mp h _ _
    ((isStrictlyTopologicallyFiniteType_algebraMap n).comp_isOpenQuotientMap
      (ψ := (e.symm : _ →+* _)) he).isTopologicallyFiniteType

end Uniform

/-- *The completed trivial localisation $`A\langle T/1\rangle` of a strongly sheafy Huber ring is
strongly sheafy* whenever the numerators {lean}`T` are power-bounded. -/
theorem PairOfDefinition.isStronglySheafy_completion_locTopology_denom_one
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    (P : PairOfDefinition A) (T : Finset A) (hTpb : ∀ t ∈ T, IsPowerBounded t)
    (hA : IsStronglySheafy A) :
    letI hden := P.hasDenominatorPower_denom_one T A
    letI := P.locUniformSpace T 1 A hden
    letI := P.isUniformAddGroup_locUniformSpace T 1 A hden
    letI := P.isTopologicalRing_locUniformSpace T 1 A hden
    letI := P.isHuberRing_completion_locTopology T 1 A hden
    IsStronglySheafy (Completion A) := by
  let hden := P.hasDenominatorPower_denom_one T A
  have htop : (P.locUniformSpace T 1 A hden).toTopologicalSpace = ‹TopologicalSpace A› :=
    (P.locUniformSpace_toTopologicalSpace T 1 A hden).trans (P.locTopology_denom_one T hTpb)
  have hu_ss := (isStronglySheafy_congr_topology
    (ht₁ := P.isTopologicalRing_locUniformSpace T 1 A hden)
    (hh₁ := P.isHuberRing_locUniformSpace T 1 A hden) htop).mpr hA
  let _ := P.locUniformSpace T 1 A hden
  have _ := P.isUniformAddGroup_locUniformSpace T 1 A hden
  have _ := P.isTopologicalRing_locUniformSpace T 1 A hden
  have _ := P.isHuberRing_locUniformSpace T 1 A hden
  exact isStronglySheafy_completion_iff.mpr hu_ss

/-! ### Strongly noetherian Tate rings -/

/-- *Strongly noetherian Tate rings are strongly sheafy*: each $`A\langle X_1, \ldots, X_n\rangle`
is again a strongly noetherian Tate ring, hence sheafy by Wedhorn's Theorem 8.28(b)
({name}`TauCeti.Huber.isSheafyRing_of_isStronglyNoetherian`). {lean}`A` need not be complete or
Hausdorff. -/
theorem IsStronglySheafy.of_isStronglyNoetherian {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] [IsStronglyNoetherian A] : IsStronglySheafy A :=
  fun _ ↦ isSheafyRing_of_isStronglyNoetherian

end TauCeti.Huber

end
