/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Category.InvariantForm
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.PrincipalBundle
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant forms on the slice presentation of a locally free action

Let a Lie group $`G` act smoothly on a manifold $`M`, and let $`\sigma : X \to M` be a smooth map
whose slice map $`(h, y) \mapsto h \cdot \sigma y` is a local diffeomorphism $`G \times X \to M`.
The pullback of the action groupoid $`G \ltimes M` along $`\sigma`, the induced category
$`\operatorname{InducedCategory}(\operatorname{ActionCategory}(G, M), \sigma)`, has the points of
$`X` as objects and the elements $`g \in G` with $`g \cdot \sigma x = \sigma y` as arrows from $`x`
to $`y`; with the charts of $`X` pulled back along the source it is an étale Lie groupoid, proper
when the action is
({name}`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`). A form on
the orbit space $`M / G` is presented by a form on its objects whose pullbacks along the source and
the target of the arrows agree ({name}`TauCeti.Quiver.invariantForms`).

This file shows how such forms arise from $`M`. If a form $`\alpha` on $`M` is invariant under every
element of $`G` and vanishes as soon as one of its arguments is an orbit direction $`\xi_M(y)`, then
its pullback $`\sigma^* \alpha` to the objects is an invariant form of the slice presentation
({forward}`CategoryTheory.InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`).
These are the two conditions under which $`\alpha` is an invariant form of the action groupoid
$`G \ltimes M` itself
({name (scope := "TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.InvariantForm")}`TauCeti.ActionGroupoid.mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero`,
in the namespace TauCeti.ActionGroupoid).

The labels of the arrows are not constant: an arrow from $`x'` to $`y'` has a label $`\gamma` with
$`\sigma y' = \gamma \cdot \sigma x'`, and this label depends smoothly on the arrow
({name}`CategoryTheory.InducedCategory.contMDiff_label_of_isLocalDiffeomorph_smul`). The form
$`\alpha` does not see the varying label: the derivative of the arrow's $`\gamma \cdot \sigma x'` is
a translate of the derivative of $`\sigma` along the source plus orbit directions, which $`\alpha`
kills, and the translate is undone by the invariance of $`\alpha`
({name}`TauCeti.RoughForm.mpullback_eq_of_eventually_smul_eq`).

When the slices meet every orbit, every invariant form of the slice presentation arises this way,
from exactly one such $`\alpha` (in the namespace {name}`IsLocalDiffeomorph`,
{forward (full := IsLocalDiffeomorph.existsUnique_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul)}`existsUnique_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul`).
This is the descent of forms along the Morita equivalence between the slice presentation and
$`G \ltimes M`: restriction along $`\sigma` identifies their invariant forms. The form $`\alpha` is
found on the principal bundle $`X \times G` of the slice presentation. Pull $`\varphi` back to
$`X \times G` along the first projection. The arrows act on $`X \times G`, an arrow
$`h : x \longrightarrow y` sending $`(x, t)` to $`(y, h t)`; this action preserves the pulled-back
form, because $`\varphi` is invariant, and is transitive on the fibres of the local diffeomorphism
$`\pi : (x, t) \mapsto t^{-1} \cdot \sigma x` ({name}`TauCeti.sliceBundleMap`), which is onto. So
the pulled-back form descends along $`\pi`
({name}`IsLocalDiffeomorph.exists_smoothForm_mpullback_eq_iff_mpullback_eq_mpullback`) to a form
$`\alpha` on $`M`, which restricts to $`\varphi` along the unit section $`x \mapsto (x, 1)`. It is
invariant and vanishes on orbit directions because its pullback to $`X \times G` does not depend on
the group coordinate. Two such forms with the same restriction along $`\sigma` have the same
pullback along $`\pi`, which only sees the restriction
({forward}`ContMDiff.mpullback_sliceBundleMap_eq_mpullback_comp_fst`), so they are equal
({forward}`IsLocalDiffeomorph.smoothForm_eq_of_mpullback_eq_of_isLocalDiffeomorph_smul`). On the
side of $`X`, pullback along the first projection is injective, the unit section being a right
inverse, so $`\sigma^* \alpha` is the only form on $`X` whose pullback along the first projection is
the pullback of $`\alpha` along $`\pi`
({forward}`ContMDiff.mpullback_fst_eq_mpullback_sliceBundleMap_iff`); this uses neither that $`\pi`
is a local diffeomorphism nor that the slices meet every orbit.

## Main results

* {forward}`CategoryTheory.InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`:
  the pullback along a slice of an invariant form vanishing on the orbit directions is an invariant
  form of the slice presentation.
* {forward}`ContMDiff.mpullback_sliceBundleMap_eq_mpullback_comp_fst`: the pullback of such a form
  to the principal bundle $`X \times G` does not see the group coordinate.
* {forward}`ContMDiff.mpullback_fst_eq_mpullback_sliceBundleMap_iff`: the slice form
  $`\sigma^* \alpha` is the only form on the objects whose pullback to $`X \times G` is the pullback
  of such a form.
* {forward}`IsLocalDiffeomorph.smoothForm_eq_of_mpullback_eq_of_isLocalDiffeomorph_smul`: for slices
  meeting every orbit, such a form is determined by its pullback along the slices.
* {forward (full := IsLocalDiffeomorph.exists_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul)}`exists_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul`
  and
  {forward (full := IsLocalDiffeomorph.mem_invariantForms_iff_exists_mpullback_eq_of_isLocalDiffeomorph_smul)}`mem_invariantForms_iff_exists_mpullback_eq_of_isLocalDiffeomorph_smul`,
  in the namespace {name}`IsLocalDiffeomorph`: for slices meeting every orbit, the invariant forms
  of the slice presentation are exactly these pullbacks.
* {forward (full := IsLocalDiffeomorph.existsUnique_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul)}`existsUnique_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul`,
  in the namespace {name}`IsLocalDiffeomorph`: each invariant form of the slice presentation is the
  pullback of exactly one such form.

## References

* I. Moerdijk, _Orbifolds as groupoids: an introduction_, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* A. Adem, J. Leida and Y. Ruan, _Orbifolds and stringy topology_, Cambridge Tracts in Mathematics
  171, Cambridge University Press, 2007, Chapter 2 (differential forms on a presenting groupoid as
  the forms on objects with $`s^* \varphi = t^* \varphi`, and their invariance under Morita
  equivalence).
-/

public section

open CategoryTheory TauCeti Topology Filter
open scoped ContDiff Manifold

namespace CategoryTheory.InducedCategory

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [ContinuousInv G] [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] {σ : X → M}

/-- *Invariant forms on the slice presentation.* Let the slice map
$`(h, y) \mapsto h \cdot \sigma y` be a smooth local diffeomorphism $`G \times X \to M`, and give
the total arrows of the pullback of $`G \ltimes M` along {lean}`σ` the charts of {lean}`X` pulled
back along the source. If a form {lean}`α` on {lean}`M` is invariant under every element of
{lean}`G` and vanishes at each point $`y` as soon as one of its arguments lies in the orbit tangent
space $`\mathfrak{g} \cdot y`, then its pullback $`\sigma^* \alpha` is an invariant form of the
slice presentation: its pullbacks along the source and the target of the arrows agree. -/
theorem mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {α : SmoothForm I' M V k}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hvert : ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    SmoothForm.mpullback σ (TauCeti.contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α ∈
      TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k := by
  set hs := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) := hs.isManifold_chartedSpaceComap
  have hσ := TauCeti.contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  rw [TauCeti.Quiver.mem_invariantForms_iff, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  refine Subtype.ext <| funext fun a ↦ ?_
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  have hsrc := (hσ.comp (hs.contMDiff_chartedSpaceComap (I := J) (n := ∞))) a
  -- The target composed with `σ` is the source composed with `σ`, moved by the label, which
  -- depends smoothly on the arrow.
  exact (RoughForm.mpullback_eq_of_eventually_smul_eq (I := I)
    (by rw [← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) _), hinv])
    (fun v j ↦ hvert _ v j) (γ := fun b ↦ b.hom.hom.hom)
    ((contMDiff_label_of_isLocalDiffeomorph_smul hΦ a).mdifferentiableAt (by simp))
    (hsrc.mdifferentiableAt (by simp))
    (Eventually.of_forall fun b ↦ ActionCategory.hom_smul b.hom.hom)).symm

omit [CompleteSpace E] [CompleteSpace E'] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M] in
/-- The arrows of the slice presentation, each with a point of the principal bundle over its source,
map to the principal bundle $`X \times G` by the source $`(a, t) \mapsto (x, t)` and by the action
$`(a, t) \mapsto (y, h t)` of the arrow $`a : x \longrightarrow y` labelled $`h`. A form {lean}`φ`
on {lean}`X`, pulled back to $`X \times G` along the first projection, has the same pullbacks along
these two maps when {lean}`φ` is an invariant form of the slice presentation. -/
private theorem _root_.IsLocalDiffeomorph.mpullback_fst_mpullback_eq_of_mem_invariantForms
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {φ : SmoothForm J X V k} :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    φ ∈ TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k →
      ∀ (hl : ContMDiff (J.prod I) (J.prod I) ∞ (fun q ↦ (q.1.left, q.2) :
          Quiver.Total (InducedCategory (ActionCategory G M)
            fun x : X ↦ ActionCategory.objEquiv G M (σ x)) × G → X × G))
        (hr : ContMDiff (J.prod I) (J.prod I) ∞ (fun q ↦ (q.1.right, q.1.hom.hom.hom * q.2) :
          Quiver.Total (InducedCategory (ActionCategory G M)
            fun x : X ↦ ActionCategory.objEquiv G M (σ x)) × G → X × G)),
        SmoothForm.mpullback _ hl (SmoothForm.mpullback _root_.Prod.fst contMDiff_fst φ) =
          SmoothForm.mpullback _ hr (SmoothForm.mpullback _root_.Prod.fst contMDiff_fst φ) := by
  set hs := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) := hs.isManifold_chartedSpaceComap
  intro hφ hl hr
  rw [TauCeti.Quiver.mem_invariantForms_iff] at hφ
  -- Both composites with the first projection factor through the first projection of the arrows.
  rw [SmoothForm.mpullback_mpullback_of_comp_eq hl contMDiff_fst contMDiff_fst
      hs.contMDiff_chartedSpaceComap rfl,
    SmoothForm.mpullback_mpullback_of_comp_eq hr contMDiff_fst contMDiff_fst
      (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) rfl, hφ]

end CategoryTheory.InducedCategory

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] {σ : X → M}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- *Basic forms pulled back to the principal bundle of a slice presentation.* Let {lean}`α` be a
form on {lean}`M` invariant under every element of {lean}`G` and vanishing as soon as one of its
arguments is an orbit direction. Its pullback along the map $`(x, t) \mapsto t^{-1} \cdot \sigma x`
from $`X \times G` to {lean}`M` is its pullback along $`(x, t) \mapsto \sigma x`: the group
coordinate is not seen. -/
theorem _root_.ContMDiff.mpullback_sliceBundleMap_eq_mpullback_comp_fst (hσ : ContMDiff J I' ∞ σ)
    (hπ : ContMDiff (J.prod I) I' ∞ (sliceBundleMap σ : X × G → M)) {α : SmoothForm I' M V k}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hvert : ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0) :
    SmoothForm.mpullback _ hπ α =
      SmoothForm.mpullback (σ ∘ _root_.Prod.fst) (hσ.comp contMDiff_fst) α :=
  (SmoothForm.mpullback_congr _ _ (funext sliceBundleMap_apply) α).trans
    (SmoothForm.mpullback_smul_eq_mpullback ((contMDiff_inv I ∞).comp contMDiff_snd)
      (hσ.comp contMDiff_fst) hinv hvert)

/-- *A form on the objects is determined by its pullback to the principal bundle.* Let {lean}`α` be
a form on {lean}`M` invariant under every element of {lean}`G` and vanishing as soon as one of its
arguments is an orbit direction. A form {lean}`β` on {lean}`X` pulls back along the first projection
$`X \times G \to X` to the pullback of {lean}`α` along $`(x, t) \mapsto t^{-1} \cdot \sigma x`
exactly when $`\beta = \sigma^* \alpha`. -/
theorem _root_.ContMDiff.mpullback_fst_eq_mpullback_sliceBundleMap_iff (hσ : ContMDiff J I' ∞ σ)
    (hπ : ContMDiff (J.prod I) I' ∞ (sliceBundleMap σ : X × G → M)) {α : SmoothForm I' M V k}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hvert : ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0)
    {β : SmoothForm J X V k} :
    SmoothForm.mpullback (_root_.Prod.fst : X × G → X) contMDiff_fst β =
        SmoothForm.mpullback _ hπ α ↔
      β = SmoothForm.mpullback σ hσ α := by
  rw [hσ.mpullback_sliceBundleMap_eq_mpullback_comp_fst hπ hinv hvert,
    ← SmoothForm.mpullback_mpullback _root_.Prod.fst σ contMDiff_fst hσ]
  -- The unit section `x ↦ (x, 1)` is a smooth right inverse of the first projection.
  exact (SmoothForm.mpullback_injective_of_rightInverse contMDiff_fst
    (contMDiff_id.prodMk (contMDiff_const (c := (1 : G)))) fun _ ↦ rfl).eq_iff

omit [CompleteSpace E] [CompleteSpace E'] [ContMDiffSMul I I' ∞ G M] in
/-- A form on {lean}`M` whose pullback along $`(x, t) \mapsto t^{-1} \cdot \sigma x` is the pullback
of {lean}`φ` along the first projection restricts to {lean}`φ` along {lean}`σ`, the composite of
that map with the unit section $`x \mapsto (x, 1)`. -/
private theorem _root_.ContMDiff.mpullback_eq_of_mpullback_sliceBundleMap_eq
    (hσ : ContMDiff J I' ∞ σ)
    (hπ : ContMDiff (J.prod I) I' ∞ (sliceBundleMap σ : X × G → M)) {α : SmoothForm I' M V k}
    {φ : SmoothForm J X V k}
    (h : SmoothForm.mpullback _ hπ α = SmoothForm.mpullback _root_.Prod.fst contMDiff_fst φ) :
    SmoothForm.mpullback σ hσ α = φ := by
  have hι : ContMDiff J (J.prod I) ∞ fun x : X ↦ (x, (1 : G)) := contMDiff_id.prodMk contMDiff_const
  calc SmoothForm.mpullback σ hσ α = SmoothForm.mpullback _ hι (SmoothForm.mpullback _ hπ α) := by
        rw [SmoothForm.mpullback_mpullback]
        exact SmoothForm.mpullback_congr _ _ (funext fun x ↦ (sliceBundleMap_mk_one x).symm) α
    _ = φ := by
        rw [h, SmoothForm.mpullback_mpullback]
        exact (SmoothForm.mpullback_congr _ contMDiff_id rfl φ).trans
          (LinearMap.congr_fun SmoothForm.mpullback_id φ)

/-- *Basic forms are determined by their restriction to a covering slice.* Let the slice map
$`(h, x) \mapsto h \cdot \sigma x` be a smooth local diffeomorphism $`G \times X \to M` whose image
meets every orbit. Two forms on {lean}`M`, each invariant under every element of {lean}`G` and
vanishing on the orbit directions, that have the same pullback along {lean}`σ` are equal. -/
theorem _root_.IsLocalDiffeomorph.smoothForm_eq_of_mpullback_eq_of_isLocalDiffeomorph_smul
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) {α β : SmoothForm I' M V k}
    (hαinv : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hαvert : ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0)
    (hβinv : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) β = β)
    (hβvert : ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → β.val y v = 0)
    (h : SmoothForm.mpullback σ (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α =
      SmoothForm.mpullback σ (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) β) :
    α = β := by
  have hσ := contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  have hπ := isLocalDiffeomorph_sliceBundleMap hΦ
  refine SmoothForm.mpullback_injective_of_surjective hπ.contMDiff
    (surjective_sliceBundleMap_iff.2 hcov)
    (fun q ↦ (hπ.isInvertible_mfderiv (by simp) q).surjective) ?_
  -- Both pullbacks to `X × G` only see the restrictions along `σ`.
  rw [hσ.mpullback_sliceBundleMap_eq_mpullback_comp_fst _ hαinv hαvert,
    hσ.mpullback_sliceBundleMap_eq_mpullback_comp_fst _ hβinv hβvert,
    ← SmoothForm.mpullback_mpullback _root_.Prod.fst σ contMDiff_fst hσ,
    ← SmoothForm.mpullback_mpullback _root_.Prod.fst σ contMDiff_fst hσ, h]

end TauCeti

namespace IsLocalDiffeomorph

open CategoryTheory.InducedCategory

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [ContinuousInv G] [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] {σ : X → M}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

omit [ContinuousInv G] in
/-- A form on {lean}`M` whose pullback along the surjective local diffeomorphism
$`(x, t) \mapsto t^{-1} \cdot \sigma x` is the pullback of a form on {lean}`X` along the first
projection is invariant under every element of {lean}`G` and vanishes on the orbit directions. It
suffices to compare its pullbacks along the projection and the action map $`G \times M \to M` after
pulling back to $`G \times (X \times G)`, where both become the pullback of {lean}`φ` along
$`(g, (x, t)) \mapsto x`, because $`g \cdot t^{-1} \cdot \sigma x` is the image of $`(x, t g^{-1})`.
-/
private theorem forall_mpullback_smul_eq_and_apply_eq_zero_of_mpullback_sliceBundleMap_eq
    (hπ : IsLocalDiffeomorph (J.prod I) I' ∞ (sliceBundleMap σ : X × G → M))
    (hsurj : Function.Surjective (sliceBundleMap σ : X × G → M)) {α : SmoothForm I' M V k}
    {φ : SmoothForm J X V k}
    (h : SmoothForm.mpullback _ hπ.contMDiff α =
      SmoothForm.mpullback _root_.Prod.fst contMDiff_fst φ) :
    (∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
        (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α) ∧
      ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
        v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0 := by
  rw [← SmoothForm.mpullback_snd_eq_mpullback_smul_iff]
  have hid : IsLocalDiffeomorph I I ∞ (id : G → G) := by
    simpa using (Diffeomorph.refl I G ∞).isLocalDiffeomorph
  have hF := hid.prodMap hπ
  refine SmoothForm.mpullback_injective_of_surjective hF.contMDiff
    (Function.surjective_id.prodMap hsurj)
    (fun q ↦ (hF.isInvertible_mfderiv (by simp) q).surjective) ?_
  have hρ : ContMDiff (I.prod (J.prod I)) (J.prod I) ∞
      fun q : G × (X × G) ↦ (q.2.1, q.2.2 * q.1⁻¹) :=
    (contMDiff_fst.comp contMDiff_snd).prodMk
      ((contMDiff_snd.comp contMDiff_snd).mul ((contMDiff_inv I ∞).comp contMDiff_fst))
  -- `g • (t⁻¹ • σ x) = (t g⁻¹)⁻¹ • σ x`.
  have hact : (fun q : G × M ↦ q.1 • q.2) ∘ Prod.map id (sliceBundleMap σ) =
      sliceBundleMap σ ∘ fun q : G × (X × G) ↦ (q.2.1, q.2.2 * q.1⁻¹) :=
    funext fun q ↦ by simp [sliceBundleMap_apply, mul_smul]
  rw [SmoothForm.mpullback_mpullback_of_comp_eq hF.contMDiff contMDiff_snd contMDiff_snd
      hπ.contMDiff rfl,
    SmoothForm.mpullback_mpullback_of_comp_eq hF.contMDiff ContMDiffSMul.contMDiff_smul hρ
      hπ.contMDiff hact, h,
    SmoothForm.mpullback_mpullback_of_comp_eq contMDiff_snd contMDiff_fst hρ contMDiff_fst rfl]

/-- *Invariant forms of the slice presentation descend to {lean}`M`.* Let the slice map
$`(h, x) \mapsto h \cdot \sigma x` be a smooth local diffeomorphism $`G \times X \to M` whose image
meets every orbit. Every invariant form {lean}`φ` of the slice presentation, the pullback of
$`G \ltimes M` along {lean}`σ`, is the pullback along {lean}`σ` of a form on {lean}`M` invariant
under every element of {lean}`G` and vanishing on the orbit directions. This form is the descent of
the pullback of {lean}`φ` to $`X \times G` along the map $`(x, t) \mapsto t^{-1} \cdot \sigma x`
({name}`TauCeti.sliceBundleMap`): that pullback is basic, because the arrows of the slice
presentation, acting on $`X \times G`, preserve it and are transitive on the fibres of that map. -/
theorem exists_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) {φ : SmoothForm J X V k} :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    φ ∈ TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k →
      ∃ α : SmoothForm I' M V k,
        ((∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
            (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α) ∧
          ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
            v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0) ∧
        SmoothForm.mpullback σ (TauCeti.contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α = φ := by
  set hs := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) := hs.isManifold_chartedSpaceComap
  intro hφ
  have hπ := TauCeti.isLocalDiffeomorph_sliceBundleMap hΦ
  have hsurj := TauCeti.surjective_sliceBundleMap_iff.2 hcov
  -- The source of an arrow, and its action on the principal bundle `X × G`.
  have hl : ContMDiff (J.prod I) (J.prod I) ∞ (fun q ↦ (q.1.left, q.2) :
      Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) × G → X × G) :=
    (hs.contMDiff_chartedSpaceComap.comp contMDiff_fst).prodMk contMDiff_snd
  have hr : ContMDiff (J.prod I) (J.prod I) ∞ (fun q ↦ (q.1.right, q.1.hom.hom.hom * q.2) :
      Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) × G → X × G) :=
    ((contMDiff_target_of_isLocalDiffeomorph_smul hΦ).comp contMDiff_fst).prodMk
      (((contMDiff_label_of_isLocalDiffeomorph_smul hΦ).comp contMDiff_fst).mul contMDiff_snd)
  have hid : IsLocalDiffeomorph I I ∞ (id : G → G) := by
    simpa using (Diffeomorph.refl I G ∞).isLocalDiffeomorph
  -- The source map `(a, t) ↦ (a.left, t)` is `Prod.map Quiver.Total.left id`, a product of local
  -- diffeomorphisms, so its derivatives are onto.
  have hl' := (hs.isLocalDiffeomorph_chartedSpaceComap (I := J) (n := ∞)).prodMap hid
  -- Two points of `X × G` with the same image in `M` are related by an arrow.
  have hfib (q q' : X × G) (hq : TauCeti.sliceBundleMap σ q = TauCeti.sliceBundleMap σ q') :
      ∃ p : Quiver.Total (InducedCategory (ActionCategory G M)
          fun x : X ↦ ActionCategory.objEquiv G M (σ x)) × G,
        (p.1.left, p.2) = q ∧ (p.1.right, p.1.hom.hom.hom * p.2) = q' := by
    obtain ⟨a, ha, rfl⟩ := TauCeti.sliceBundleMap_eq_sliceBundleMap_iff.1 hq
    exact ⟨(a, q.2), Prod.ext ha rfl, rfl⟩
  obtain ⟨α, hα⟩ := (hπ.exists_smoothForm_mpullback_eq_iff_mpullback_eq_mpullback hsurj hl
    (fun q ↦ (hl'.isInvertible_mfderiv (by simp) q).surjective) hr
    -- `(a.right, h t)` is the action of the arrow `a` on `(a.left, t)`
    -- (`TauCeti.GroupoidAction.act_inducedActionCategoryProd`).
    (funext fun q ↦ (TauCeti.sliceBundleMap_act q.1 (q.1.left, q.2) rfl).symm) hfib).2
    (IsLocalDiffeomorph.mpullback_fst_mpullback_eq_of_mem_invariantForms hΦ hφ hl hr)
  exact ⟨α,
    IsLocalDiffeomorph.forall_mpullback_smul_eq_and_apply_eq_zero_of_mpullback_sliceBundleMap_eq hπ
      hsurj hα,
    ContMDiff.mpullback_eq_of_mpullback_sliceBundleMap_eq _ hπ.contMDiff hα⟩

/-- *Invariant forms of the slice presentation are the restrictions of basic forms.* Let the slice
map $`(h, x) \mapsto h \cdot \sigma x` be a smooth local diffeomorphism $`G \times X \to M` whose
image meets every orbit. A form {lean}`φ` on {lean}`X` is an invariant form of the slice
presentation, the pullback of $`G \ltimes M` along {lean}`σ`, exactly when it is the pullback along
{lean}`σ` of a form on {lean}`M` invariant under every element of {lean}`G` and vanishing on the
orbit directions. -/
theorem mem_invariantForms_iff_exists_mpullback_eq_of_isLocalDiffeomorph_smul
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) {φ : SmoothForm J X V k} :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    φ ∈ TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k ↔
      ∃ α : SmoothForm I' M V k,
        ((∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
            (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α) ∧
          ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
            v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0) ∧
        SmoothForm.mpullback σ (TauCeti.contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α = φ := by
  refine ⟨hΦ.exists_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul hcov, ?_⟩
  rintro ⟨α, ⟨hinv, hvert⟩, rfl⟩
  exact mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul hΦ hinv hvert

/-- *Morita descent of forms for the slice presentation.* Let the slice map
$`(h, x) \mapsto h \cdot \sigma x` be a smooth local diffeomorphism $`G \times X \to M` whose image
meets every orbit. Every invariant form {lean}`φ` of the slice presentation, the pullback of
$`G \ltimes M` along {lean}`σ`, is the pullback along {lean}`σ` of exactly one form on {lean}`M`
invariant under every element of {lean}`G` and vanishing on the orbit directions. These are the
invariant forms of the action groupoid $`G \ltimes M`
({name (scope := "TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.InvariantForm")}`TauCeti.ActionGroupoid.mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero`,
in the namespace TauCeti.ActionGroupoid), so restriction along {lean}`σ` identifies the invariant
forms of the two presentations. -/
theorem existsUnique_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hcov : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) {φ : SmoothForm J X V k} :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    φ ∈ TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k →
      ∃! α : SmoothForm I' M V k,
        ((∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
            (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α) ∧
          ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
            v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0) ∧
        SmoothForm.mpullback σ (TauCeti.contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α = φ := by
  intro hφ
  obtain ⟨α, hα, hασ⟩ :=
    hΦ.exists_mpullback_eq_of_mem_invariantForms_of_isLocalDiffeomorph_smul hcov hφ
  exact ⟨α, ⟨hα, hασ⟩, fun β ⟨hβ, hβσ⟩ ↦
    hΦ.smoothForm_eq_of_mpullback_eq_of_isLocalDiffeomorph_smul hcov hβ.1 hβ.2 hα.1 hα.2
      (hβσ.trans hασ.symm)⟩

end IsLocalDiffeomorph
