/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary orientation of a compact manifold with collared boundary

Let $`X` be a compact Hausdorff space and $`\iota : M \to X` an open embedding of an oriented
$`n`-manifold $`M`, whose complement $`\partial X = X \setminus \iota(M)` is the image of a collared
map, as for a compact topological manifold with boundary or with corners. The connecting morphism of
the pair $`(X, \partial X)` sends the relative fundamental class $`[X, \partial X]`
({name}`TauCeti.HomologicalOrientation.fundamentalClassRel`) to a fundamental class of $`\partial X`
({name}`TauCeti.HomologicalOrientation.isFundamentalClass_singularHomologyδ_fundamentalClassRel`).
When $`\partial X` is itself a manifold of dimension $`m`, with $`m + 1 = n`, as the boundary of a
topological manifold with corners is, its local images are therefore the local orientations of an
orientation of $`\partial X`, the *boundary orientation*
({forward}`TauCeti.HomologicalOrientation.boundary`): the orientation for which the fundamental
class of the boundary is the boundary of the relative fundamental class,
$`[\partial X] = \partial[X, \partial X]`
({forward}`TauCeti.HomologicalOrientation.fundamentalClass_boundary`). Reversing the orientation of
$`M` reverses it ({forward}`TauCeti.HomologicalOrientation.boundary_neg`).

The boundary orientation is local. For a collar $`c : \partial X \times [0, 1) \to X` of the
boundary, its local orientation at $`z \in \partial X` is the image of the local orientation of $`M`
at the point $`c(z, 1 / 2)` under the collar suspension
$`H_{m+1}(X, X \setminus \{c(z, 1 / 2)\}) \cong H_m(\partial X, \partial X \setminus \{z\})`
({name}`TauCeti.IsCollar.localHomologySuccIso`,
{forward}`TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologySuccIso`). In
particular, on a connected interior with nonempty boundary, the boundary orientation determines the
orientation ({forward}`TauCeti.HomologicalOrientation.boundary_injective`).

So a chain of $`X` relative to $`\partial X` representing $`[X, \partial X]` has as boundary a cycle
representing the fundamental class of $`\partial X` for the boundary orientation. For a compact
oriented manifold with corners, whose faces have interiors open in $`\partial X`, the boundary
orientation restricts to the face interiors along their open embeddings
({name}`TauCeti.HomologicalOrientation.comap`). Integral fundamental chains of compactified
trajectory spaces compare it there with the product orientation of each face, which is a product of
lower-dimensional trajectory spaces.

Local orientations are integral local homology classes with coefficients {lean}`ULift ℤ`, while
cubical chains carry coefficients $`\mathbb{Z}`. Read with coefficients $`\mathbb{Z}` through the
change of coefficients {name}`TopPair.uliftIntSingularHomologyIso`, the local orientation of the
boundary orientation at a point $`z` of $`\partial X` is the image of the boundary of the relative
fundamental class in the local homology of $`\partial X` at $`z`
({forward}`TauCeti.HomologicalOrientation.uliftIntSingularHomologyIso_hom_coe_boundary_apply`),
which is the form in which it meets cubical fundamental chains.

## Main definitions

* {forward}`TauCeti.HomologicalOrientation.boundary`: the boundary orientation of a compact manifold
  with collared boundary, when the boundary is a manifold.

## Main results

* {forward}`TauCeti.HomologicalOrientation.coe_boundary_apply`: its local orientation at $`z` is the
  image of $`\partial[X, \partial X]` in the local homology of $`\partial X` at $`z`.
* {forward}`TauCeti.HomologicalOrientation.fundamentalClass_boundary`: the fundamental class of the
  boundary is $`\partial[X, \partial X]`.
* {forward}`TauCeti.HomologicalOrientation.boundary_neg`: reversing the orientation of the interior
  reverses the boundary orientation.
* {forward}`TauCeti.HomologicalOrientation.boundary_congr`: the boundary orientation does not depend
  on the collared map presenting the boundary.
* {forward}`TauCeti.HomologicalOrientation.uliftIntSingularHomologyIso_hom_coe_boundary_apply`: the
  same description of the local orientation, read with coefficients $`\mathbb{Z}`.
* {forward}`TauCeti.HomologicalOrientation.coe_boundary_apply_eq_localHomologySuccIso`: the boundary
  orientation at $`z` is the collar suspension of the interior orientation at $`c(z, 1 / 2)`.
* {forward}`TauCeti.HomologicalOrientation.boundary_injective`: on a connected interior with
  nonempty boundary, the boundary orientation determines the orientation.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.3: fundamental
  classes of compact manifolds with boundary, whose boundary map gives the fundamental class of the
  boundary.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6 and the
  orientation relation (5.11), where fundamental chains relative to the boundary of oriented
  compactified trajectory spaces have boundary the signed sum of the fundamental chains of the
  faces.
-/

public section

noncomputable section

open CategoryTheory Set Topology Module

namespace TauCeti

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {n m : ℕ}

section Boundary

variable (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F ↥((range ι)ᶜ : Set X)]
  (hnm : m + 1 = n)

/-- *The boundary orientation.* Let {lean}`X` be a compact Hausdorff space containing an oriented
{lean}`n`-manifold {lean}`M` as an open subset $`\iota(M)`, whose complement $`\partial X` is
collared and is itself a manifold modelled on {lean}`F`, of dimension $`m = n - 1` in the cases of
interest. The boundary orientation of $`\partial X` is the orientation whose local orientation at
each point is the local image of $`\partial[X, \partial X]`, the image of the relative fundamental
class under the connecting morphism
$`H_n(X, \partial X; \mathbb{Z}) \longrightarrow H_m(\partial X; \mathbb{Z})`. Its fundamental class
is $`\partial[X, \partial X]` ({forward}`TauCeti.HomologicalOrientation.fundamentalClass_boundary`).
-/
def boundary : HomologicalOrientation ↥((range ι)ᶜ : Set X) F m :=
  ofIsFundamentalClass (μ := (TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf)) <| by
    subst hnm
    exact o.isFundamentalClass_singularHomologyδ_fundamentalClassRel hn hι hιf hf

/-- The local orientation of the boundary orientation at {lean}`z` is the image of
$`\partial[X, \partial X]` in the local homology
$`H_m(\partial X, \partial X \setminus \{z\}; \mathbb{Z})`. -/
@[simp]
theorem coe_boundary_apply (z : ↥((range ι)ᶜ : Set X)) :
    (o.boundary (F := F) hn hι hιf hf hnm z).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) z m
        ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
          (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf)) :=
  coe_ofIsFundamentalClass_apply _ z

/-- *The fundamental class of the boundary is the boundary of the relative fundamental class*: for
the boundary orientation, $`[\partial X] = \partial[X, \partial X]` in
$`H_m(\partial X; \mathbb{Z})`. -/
@[simp]
theorem fundamentalClass_boundary [CompactSpace ↥((range ι)ᶜ : Set X)] (hF : finrank ℝ F = m) :
    (o.boundary (F := F) hn hι hιf hf hnm).fundamentalClass hF =
      (TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf) :=
  fundamentalClass_ofIsFundamentalClass hF _

/-- *Reversing the orientation of the interior reverses the boundary orientation.* -/
@[simp]
theorem boundary_neg : (-o).boundary (F := F) hn hι hιf hf hnm = -o.boundary hn hι hιf hf hnm :=
  ext fun z ↦ Subtype.ext <| by
    rw [neg_apply, LocalOrientation.coe_neg, coe_boundary_apply, coe_boundary_apply,
      fundamentalClassRel_neg]
    exact (congrArg (singularHomologyToLocalHomology _ z m) (map_neg _ _)).trans (map_neg _ _)

/-- The boundary orientation does not depend on the collared map {lean}`f` presenting the boundary
$`\partial X = X \setminus \iota(M)`, only on the boundary itself. -/
theorem boundary_congr {N' : Type*} [TopologicalSpace N'] {f' : N' → X}
    (hιf' : range ι = (range f')ᶜ) (hf' : IsCollared f') :
    o.boundary (F := F) hn hι hιf' hf' hnm = o.boundary hn hι hιf hf hnm :=
  ext fun z ↦ Subtype.ext <| by
    rw [coe_boundary_apply, coe_boundary_apply, o.fundamentalClassRel_congr hn hι hιf hf hιf' hf']

/-- *The boundary orientation with coefficients $`\mathbb{Z}`.* Read with coefficients
$`\mathbb{Z}`, the local orientation of the boundary orientation at {lean}`z` is the image of the
boundary $`\partial[X, \partial X]` of the relative fundamental class in the local homology of
$`\partial X` at {lean}`z`. -/
theorem uliftIntSingularHomologyIso_hom_coe_boundary_apply (z : ↥((range ι)ᶜ : Set X)) :
    (TopPair.uliftIntSingularHomologyIso
        (TopPair.ofSubset (X := TopCat.of ↥((range ι)ᶜ : Set X)) {z}ᶜ) m).hom
        (o.boundary (F := F) hn hι hιf hf hnm z).val =
      singularHomologyToLocalHomology (ModuleCat.of ℤ ℤ) z m
        ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ (ModuleCat.of ℤ ℤ) n
          m hnm ((TopPair.uliftIntSingularHomologyIso _ n).hom
            (o.fundamentalClassRel hn hι hιf hf))) := by
  -- The change of coefficients commutes with the connecting morphism and with the map to the
  -- local homology at `z`.
  have e₁ := congr(($(TopPair.singularHomologyδ_comp_uliftInt
    (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))) n m hnm)).hom
      (o.fundamentalClassRel hn hι hιf hf))
  have e₂ := congr(($(TopPair.singularHomologyπ_comp_uliftIntSingularHomologyIso_hom
    (TopPair.ofSubset (X := TopCat.of ↥((range ι)ᶜ : Set X)) {z}ᶜ) m)).hom
      ((TopPair.ofSubset (X := TopCat.of X) (range ι)ᶜ).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n m hnm (o.fundamentalClassRel hn hι hιf hf)))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e₁ e₂
  rw [← e₁, coe_boundary_apply]
  exact (congrArg _ (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _)).trans
    (e₂.trans (singularHomologyToLocalHomology_eq_singularHomologyπ _ _ _).symm)

end Boundary

section Collar

variable (o : HomologicalOrientation M E (m + 1)) (hn : finrank ℝ E = m + 1)
  (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥((range ι)ᶜ : Set X)]

/-- The image of the relative fundamental class in the local homology at a point {lean}`p = ι x` of
the interior is the image of the local orientation at {lean}`x`. This is
{name}`TauCeti.HomologicalOrientation.localHomologyRestriction_fundamentalClassRel` at a point given
only up to the equation {lean}`ι x = p`. -/
private lemma localHomologyRestriction_fundamentalClassRel_of_eq {x : M} {p : X} (hx : ι x = p) :
    localHomologyRestriction (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mem_range.2 ⟨x, hx⟩)) (m + 1)
        (o.fundamentalClassRel hn hι hιf hf) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩
        (by rintro y (hy : ι y = p); exact hι.injective (hy.trans hx.symm)) (m + 1) (o x).val := by
  subst hx
  rw [o.localHomologyRestriction_fundamentalClassRel hn hι hιf hf x,
    localHomologyIsoOfIsOpenEmbedding_hom]

/-- *The boundary orientation read off a collar.* Let {lean}`c` be a collar of the boundary
$`\partial X = X \setminus \iota(M)` and $`z \in \partial X`, and let $`x \in M` be the interior
point with $`\iota x = c (z, 1 / 2)`. The local orientation of the boundary orientation at {lean}`z`
is the image of the local orientation of {lean}`M` at {lean}`x`, first in the local homology of
{lean}`X` at $`c(z, 1 / 2)` and then under the collar suspension
$`H_{m+1}(X, X \setminus \{c(z, 1 / 2)\}) \cong H_m(\partial X, \partial X \setminus \{z\})`
({name}`TauCeti.IsCollar.localHomologySuccIso`). So the boundary orientation near {lean}`z` depends
only on the orientation of {lean}`M` along the collar. -/
theorem coe_boundary_apply_eq_localHomologySuccIso
    {c : ↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val : ↥((range ι)ᶜ : Set X) → X) c) (z : ↥((range ι)ᶜ : Set X))
    {x : M} (hx : ι x = c (z, CollarModel.half)) :
    (o.boundary (F := F) hn hι hιf hf rfl z).val =
      (hc.localHomologySuccIso (ModuleCat.of ℤ (ULift.{0} ℤ)) z m).hom
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩
          (by rintro y (hy : ι y = _); exact hι.injective (hy.trans hx.symm)) (m + 1)
          (o x).val) := by
  rw [coe_boundary_apply, hc.singularHomologyToLocalHomology_singularHomologyδ]
  exact congrArg _ (o.localHomologyRestriction_fundamentalClassRel_of_eq hn hι hιf hf hx)

/-- *The boundary orientation determines the orientation of a connected interior.* If the interior
{lean}`M` is connected and the boundary $`\partial X` is nonempty, two orientations of {lean}`M`
with the same boundary orientation are equal: along a collar, the boundary orientation at a point
$`z` determines the orientation of {lean}`M` at the point $`c(z, 1 / 2)`, and an orientation of a
connected manifold is determined by its value at one point. -/
theorem boundary_injective [ConnectedSpace M] [Nonempty ↥((range ι)ᶜ : Set X)] :
    Function.Injective fun o : HomologicalOrientation M E (m + 1) ↦
      o.boundary (F := F) hn hι hιf hf rfl := by
  intro o₁ o₂ h
  obtain ⟨z⟩ := ‹Nonempty ↥((range ι)ᶜ : Set X)›
  obtain ⟨c, hc⟩ := isCollared_iff.1
    ((by rw [hιf, compl_compl] : range f = (range ι)ᶜ) ▸ hf.subtypeVal_range)
  obtain ⟨x, hx⟩ := notMem_compl_iff.1 (hc.apply_half_notMem z)
  have hpre : ι ⁻¹' {c (z, CollarModel.half)} = {x} := by
    rw [← hx, ← image_singleton, hι.injective.preimage_image]
  have := isIso_localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩ hι hpre
    isClosed_singleton (singleton_subset_iff.2 ⟨x, hx⟩) (m + 1)
  refine eq_of_apply_eq (x := x) (Subtype.ext ?_)
  have key := congrArg (fun o : HomologicalOrientation _ F m ↦ (o z).val) h
  simp only [o₁.coe_boundary_apply_eq_localHomologySuccIso hn hι hιf hf hc z hx,
    o₂.coe_boundary_apply_eq_localHomologySuccIso hn hι hιf hf hc z hx] at key
  exact ConcreteCategory.injective_of_mono_of_preservesPullback _
    (ConcreteCategory.injective_of_mono_of_preservesPullback _ key)

end Collar

end HomologicalOrientation

end TauCeti
