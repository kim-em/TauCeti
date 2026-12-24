/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConnectedLevel
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Analysis.Convex.ConnectedFiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Convexity of moment images in dimension two: rank-two groups and planar projections

Let a compact Lie group $`G` whose Lie algebra $`\mathfrak{g}` has dimension at most two act
smoothly on a compact connected boundaryless manifold $`M`, preserving a nondegenerate two-form
$`\sigma`, with moment map $`\mu : M \to \mathfrak{g}^*`. This file proves that *the image of $`\mu`
is convex* ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_of_finrank_le_two`), with no
assumption on the isotropy of the action. If moreover $`G` is connected and commutative, a torus
$`T^2` (or a circle, or trivial), the image is the convex hull of the images of the fixed points
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints_of_finrank_le_two`),
which are finitely many values
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints")}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`),
so the image is a convex polygon. This is the convexity half of the theorem of Atiyah and
Guillemin–Sternberg for two-dimensional tori; the connectedness of the fibres of $`\mu` is not
proved here. For a symplectic form, that is a closed one, the image and the fibres are treated for
tori of every dimension in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity")}`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`,
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity")}`TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton`).
For a compact group $`G` of any dimension, the file also proves that the projection of the image of
$`\mu` to a plane of $`\mathfrak{g}^*` is convex
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_domRestrict_of_finrank_le_two`).

The argument is Atiyah's. In dimension two every affine line of $`\mathfrak{g}^*` is a level set
$`\{\nu \mid \nu(\xi) = c\}` for some $`\xi \in \mathfrak{g}`, and its intersection with the image
of $`\mu` is the image of the level set $`\{x \mid \langle \mu(x), \xi \rangle = c\}` of the
component $`\mu^{\xi}`. These level sets are connected, because $`\mu^{\xi}` is a Morse–Bott
function of even indices ({name}`TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_setOf_apply_eq`),
so the image of $`\mu` meets every line in an interval, hence is convex
({name}`TauCeti.convex_range_of_isPreconnected_setOf_apply_eq`). Unlike the local-to-global argument
of {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity`, this needs no
local normal form at points whose isotropy algebra is neither $`0` nor $`\mathfrak{g}`, which exist
for actions of $`T^2`, and no closedness of $`\sigma`.

The same argument applies to the projection of $`\mu` to a plane of $`\mathfrak{g}^*`, for a group
of any dimension, commutative or not. For a subspace $`s \subseteq \mathfrak{g}` of dimension at
most two, the components of $`x \mapsto (\mu x)|_s` are the components $`\mu^{\xi}` with
$`\xi \in s`, whose level sets are connected, so the image of this projection is convex
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_domRestrict_of_finrank_le_two`). For the
coadjoint orbit of a compact connected group, with the orbit map as moment map, this gives the
convexity of the projections of the orbit to the duals $`s^*` of all planes
$`s \subseteq \mathfrak{g}`, including planes not contained in the Lie algebra of a torus
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.Kostant")}`Module.Dual.convex_range_domRestrict_coadjointRepresentation`).

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_of_finrank_le_two`: the image of a moment
  map of a compact group of dimension at most two is convex.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints_of_finrank_le_two`:
  for a torus of dimension at most two, the image is the convex hull of the fixed-point images.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_domRestrict_of_finrank_le_two`: for a
  compact group of any dimension, the projection of the image to a plane of $`\mathfrak{g}^*` is
  convex.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15,
  § 2.
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 27.
-/

public section

open Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- *Convexity for groups of dimension at most two.* Let a compact Lie group {lean}`G` of dimension
at most two act smoothly on a compact connected boundaryless finite-dimensional manifold {lean}`M`,
preserving a nondegenerate two-form {lean}`σ`, with moment map {lean}`μ`. Then the image of
{lean}`μ` is convex. -/
theorem convex_range_of_finrank_le_two
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate)
    (hσG : ∀ (a : G) (x : M) (u v : TangentSpace 𝓘(ℝ, E') x),
      σ.eval₂ (a • x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (a • ·) x u)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (a • ·) x v) = σ.eval₂ x u v)
    (hE : Module.finrank ℝ E ≤ 2) :
    Convex ℝ (range μ) :=
  -- `GroupLieAlgebra I G` is the tangent space at `1`, which is the model space `E` by
  -- definition, so `hE` is its dimension.
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  convex_range_of_isPreconnected_setOf_apply_eq hE (fun ξ ↦ (h.contMDiff ξ).continuous)
    (h.isPreconnected_setOf_apply_eq hσ hσG)

/-- *The convexity theorem for tori of dimension at most two.* Let a compact connected commutative
Lie group {lean}`G` of dimension at most two act smoothly on a compact connected boundaryless
finite-dimensional manifold {lean}`M`, preserving a nondegenerate two-form {lean}`σ`, with moment
map {lean}`μ`. Then $`\mu(M) = \operatorname{conv} \mu(M^G)`: the image of {lean}`μ` is the convex
hull of the values of {lean}`μ` at the fixed points. -/
theorem range_eq_convexHull_image_fixedPoints_of_finrank_le_two [IsMulCommutative G]
    [PreconnectedSpace G] (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate)
    (hσG : ∀ (a : G) (x : M) (u v : TangentSpace 𝓘(ℝ, E') x),
      σ.eval₂ (a • x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (a • ·) x u)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (a • ·) x v) = σ.eval₂ x u v)
    (hE : Module.finrank ℝ E ≤ 2) :
    range μ = convexHull ℝ (μ '' MulAction.fixedPoints G M) :=
  (h.range_subset_convexHull_image_fixedPoints hσ).antisymm
    (convexHull_min (image_subset_range μ _) (h.convex_range_of_finrank_le_two hσ hσG hE))

/-- *Planar projections of a moment image are convex.* Let a compact Lie group {lean}`G` act
smoothly on a compact connected boundaryless finite-dimensional manifold {lean}`M`, preserving a
nondegenerate two-form {lean}`σ`, with moment map {lean}`μ`, and let {lean}`s` be a subspace of the
Lie algebra $`\mathfrak{g}` of dimension at most two. Then the image of the projection
$`x \mapsto (\mu x)|_s` of {lean}`μ` to $`s^*` is convex. No assumption is made on the dimension of
{lean}`G` or on its commutativity. -/
theorem convex_range_domRestrict_of_finrank_le_two
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsNondegenerate)
    (hσG : ∀ (a : G) (x : M) (u v : TangentSpace 𝓘(ℝ, E') x),
      σ.eval₂ (a • x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (a • ·) x u)
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') (a • ·) x v) = σ.eval₂ x u v)
    {s : Submodule ℝ (GroupLieAlgebra I G)} (hs : Module.finrank ℝ s ≤ 2) :
    Convex ℝ (range fun x ↦ (μ x).domRestrict s) :=
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  -- The components of the projection are the components `μ^ξ` with `ξ ∈ s`.
  convex_range_of_isPreconnected_setOf_apply_eq hs (fun ξ ↦ (h.contMDiff ξ).continuous)
    fun ξ ↦ h.isPreconnected_setOf_apply_eq hσ hσG ξ

end TauCeti.SmoothTwoForm.IsMomentMap
