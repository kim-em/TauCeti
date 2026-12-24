/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.LocallyFree
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ConvexHull
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Hessian
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Index
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Topology.Algebra.ConstMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Convexity of torus moment maps

Let a compact commutative Lie group $`G`, such as a torus, act smoothly on a compact preconnected
symplectic manifold $`(M, \sigma)` without boundary, preserving $`\sigma`, with moment map
$`\mu : M \to \mathfrak{g}^*`. This file proves the convexity theorem of Atiyah and
Guillemin–Sternberg, together with the connectedness of the fibres of $`\mu`:

* the image of $`\mu` is convex ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.convex_range`);
* every fibre of $`\mu` is connected
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton`), and so is the
  preimage of every connected subset of the image
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isConnected_preimage`);
* a local minimum of a component $`\mu^{\xi}` of $`\mu` is a global minimum
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.isMinOn_of_isLocalMin_of_commGroup`);
* if $`G` is connected, the image of $`\mu` is the convex hull of the images of the fixed points
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`), a convex
  polytope since these images are finitely many
  ({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints")}`TauCeti.SmoothTwoForm.IsMomentMap.finite_image_fixedPoints`).

No assumption on the isotropy of the action is made: the action may have points whose isotropy
algebra is neither $`0` nor $`\mathfrak{g}`, and it need not be effective. Nor is $`M` assumed
nonempty: it is only preconnected, and on the empty manifold every statement holds trivially.

The same holds inside a noncommutative group: if a Lie group $`K` acts with moment map
$`\nu : M \to \mathfrak{k}^*`, and $`T` is a compact commutative subgroup of $`K` preserving
$`\sigma`, with Lie algebra $`t \subseteq \mathfrak{k}`, then the restrictions $`(\nu x)|_t` form a
convex subset of $`t^*`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_domRestrict_of_isCompact`). By the
closed-subgroup theorem $`T` is a compact commutative Lie group, and $`x \mapsto (\nu x)|_t` is its
moment map, so this follows from the convexity theorem for $`T`.

The global statements follow from the local-to-global principle of Condevaux–Dazord–Molino and
Hilgert–Neeb–Plank ({name}`IsProperMap.convex_range_of_isConvexChart`) once every point of $`M` lies
in a convexity chart of $`\mu` ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart`).
Such a chart comes from the local normal form of $`\mu` near the orbit of a point $`x`. The
stabilizer $`G_x` is a compact commutative Lie group, by the closed-subgroup theorem, whose Lie
algebra is the isotropy algebra $`\mathfrak{g}_x`. The weight normal form of $`G_x` at its fixed
point $`x` ({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`) gives symplectic
coordinates $`z \in \mathbb{C}^n` at $`x` in which $`\mu` restricted to $`\mathfrak{g}_x` is
$`\mu(x) - \tfrac{1}{2} \sum_k |z_k|^2 \beta_k`, for the weights $`\beta_k \in \mathfrak{g}_x^*` of
$`G_x`. For a left inverse $`P` of the inclusion $`\iota : \mathfrak{g}_x \to \mathfrak{g}`, this
reads

$`\mu = \mu(x) + a - \tfrac{1}{2} \sum_{\beta_k \ne 0} |z_k|^2 (\beta_k \circ P)`, with
$`a = (\mu - \mu(x)) \circ (1 - \iota P)`

in the annihilator $`\mathfrak{g}_x^0` of $`\mathfrak{g}_x`, which meets the span of the weights
$`\beta_k \circ P` trivially. The orbit directions $`\xi_M(x)` are fixed by $`G_x`, since $`G` is
commutative, so they have no coordinates of nonzero weight. Hence $`d\mu_x`, which is onto
$`\mathfrak{g}_x^0`, vanishes on the coordinates of nonzero weight, and the inverse function theorem
completes $`(a, z_{\beta_k \ne 0})` to a chart of $`M` at $`x`. In this chart $`\mu` is the slice
model of {module}`TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Slice`, whose convexity charts
transport to $`M` ({name}`TauCeti.exists_isConvexChart_of_comp_eq_weightMomentMap`). The isotropy
algebra $`\mathfrak{g}_x` is the image of the Lie algebra of $`G_x`
({name}`TauCeti.Lie.range_groupLieAlgebraMap_subtype_stabilizer`).

The same chart computes the germ of the image of $`\mu` at $`\mu(x)`, the local cone of Hilgert,
Neeb and Plank ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_localCone`).
For $`\xi \in \mathfrak{g}_x` the point $`x` is a critical point of the component $`\mu^{\xi}`, and
in the chart $`\mu^{\xi} = \mu^{\xi}(x) - \tfrac{1}{2} \sum_k |z_k|^2 \beta_k(\xi)`, so half the
Hessian of $`\mu^{\xi}` at $`x` on a tangent vector $`v` is the value at $`\xi` of the weight model
at the coordinates of $`v`. Hence $`\mu` maps every neighbourhood of $`x` onto a neighbourhood of
$`\mu(x)` within $`\mu(x) + C_x`, where the local cone $`C_x` ({forward}`TauCeti.localCone`)
consists of the covectors $`\nu` whose values on $`\mathfrak{g}_x` are half the Hessians at $`x` of
the components of $`\mu` on a single tangent vector,
$`\nu(\xi) = \tfrac{1}{2} \operatorname{Hess}_x(\mu^{\xi})(v, v)` for every
$`\xi \in \mathfrak{g}_x`: those whose restriction to $`\mathfrak{g}_x` lies in the cone spanned by
the negative weights $`-\beta_k` of $`G_x`. Extending the weights to $`\mathfrak{g}` through a left
inverse of the inclusion of $`\mathfrak{g}_x`
({name}`TauCeti.coe_ker_precomp_add_range_weightMomentMap`), $`C_x` is the annihilator of
$`\mathfrak{g}_x` plus the cone of the negatives of the extended weights, which remain the weights
of characters of $`G_x` on $`\mathfrak{g}_x`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_localCone_eq_add_range_weightMomentMap`). The
exponential of $`G_x` is that of $`G` restricted to $`\mathfrak{g}_x`
({name}`ContMDiffMonoidMorphism.map_mulInvariantExp`). Through the Hessian formula
$`\operatorname{Hess}_x(\mu^{\xi})(v, w) = \sigma_x(A_{\xi} v, w)`, the values on $`\mathfrak{g}_x`
are those of the quadratic moment map $`v \mapsto (\xi \mapsto \tfrac{1}{2} \sigma_x(A_{\xi} v, v))`
of the linearized isotropy action $`A` of $`\mathfrak{g}_x` on $`T_x M`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_isotropyLinearization`).

The convexity charts of {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart` need no
compactness of $`M`. So the image of $`\mu` is still convex, and its fibres connected, on a
preconnected noncompact $`M` whenever $`\mu` takes its values in a convex open set
$`W \subseteq \mathfrak{g}^*` and is proper as a map to $`W`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.convex_range_toContinuousLinearMap_of_codRestrict`), by
the local-to-global principle for maps proper into a convex open set
({name}`IsProperMap.convex_range_of_codRestrict_of_isConvexChart`).

## Main results

All declarations except {forward}`TauCeti.localCone` and its membership lemmas are in the namespace
{name}`TauCeti.SmoothTwoForm.IsMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer)}`exists_weightChart_stabilizer`:
  the weight chart of the stabilizer at a point, a symplectic chart in which the stabilizer acts
  through characters, the restriction of $`\mu` to the isotropy algebra is the weight model and the
  derivative of $`\mu` is onto the annihilator of the isotropy algebra.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_comp_eq_weightMomentMap)}`exists_weightChart_comp_eq_weightMomentMap`:
  in that chart, the moment map read in the continuous dual is smooth, reads as the weight model on
  the isotropy algebra, and has the derivative of the local models of its norm square.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_isConvexChart)}`exists_isConvexChart`:
  every point lies in a convexity chart of a moment map of a compact commutative Lie group.
* {forward}`TauCeti.localCone`: the local cone $`C_x` at $`x`, described by the Hessians at $`x` of
  the components $`\mu^{\xi}`, $`\xi \in \mathfrak{g}_x`.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_localCone)}`map_nhds_eq_nhdsWithin_vadd_localCone`,
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_isotropyLinearization)}`map_nhds_eq_nhdsWithin_vadd_isotropyLinearization`:
  at every point $`x`, the germ of the image of the moment map at $`\mu(x)` is the local cone
  $`\mu(x) + C_x`, described by the Hessians at $`x` of the components $`\mu^{\xi}`,
  $`\xi \in \mathfrak{g}_x`, or by the linearized isotropy action.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.exists_localCone_eq_add_range_weightMomentMap)}`exists_localCone_eq_add_range_weightMomentMap`,
  {forward}`TauCeti.mem_localCone_of_forall_eq_zero`: $`C_x` is the annihilator of $`\mathfrak{g}_x`
  plus the cone spanned by the negatives of extensions to $`\mathfrak{g}` of the weights of
  characters of $`G_x`; in particular it contains the annihilator.
* {forward}`TauCeti.smul_mem_localCone`: $`C_x` is closed under multiplication by nonnegative
  scalars.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.convex_range)}`convex_range`,
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton)}`isPreconnected_preimage_singleton`:
  the image of the moment map on a compact preconnected manifold is convex and its fibres are
  connected;
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.convex_range_toContinuousLinearMap)}`convex_range_toContinuousLinearMap`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton_toContinuousLinearMap)}`isPreconnected_preimage_singleton_toContinuousLinearMap`
  are the same facts read in the continuous dual.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.image_preimage_of_subset_convexHull)}`image_preimage_of_subset_convexHull`:
  the moment map sends the preimage of every subset of the moment polytope
  $`\operatorname{conv} \mu(M)` onto it.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.convex_range_toContinuousLinearMap_of_codRestrict)}`convex_range_toContinuousLinearMap_of_codRestrict`,
  {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict)}`isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict`:
  on a preconnected, not necessarily compact, manifold, a moment map that is proper into a convex
  open subset of $`\mathfrak{g}^*` has convex image and connected fibres.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isConnected_preimage)}`isConnected_preimage`:
  the preimage of a connected subset of the image is connected.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.isMinOn_of_isLocalMin_of_commGroup)}`isMinOn_of_isLocalMin_of_commGroup`:
  a local minimum of a component $`\mu^{\xi}` of the moment map is a global minimum.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints)}`range_eq_convexHull_image_fixedPoints`:
  for a torus, the image is the convex hull of the images of the fixed points.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.convex_range_domRestrict_of_isCompact)}`convex_range_domRestrict_of_isCompact`:
  for a compact commutative subgroup $`T` of any Lie group $`K` acting with a moment map, the
  restriction of the moment map to the Lie algebra of $`T` has convex image.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513.
* J. Hilgert, K.-H. Neeb and W. Plank, _Symplectic convexity theorems and coadjoint orbits_,
  Compositio Math. 94 (1994), 129–180, Theorem 3.10 (the local-to-global principle) and
  Theorem 4.1 (the local cones of a moment map).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 27.1.
-/

public section

open Filter Function Set Topology
open scoped Manifold ContDiff Pointwise

namespace TauCeti

section LocalCone

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

/-- *The local cone* at {lean}`x` of a map $`\mu : M \to \mathfrak{g}^*`, for the action of a Lie
group {lean}`G` on {lean}`M`, translated to the origin: the covectors $`\nu \in \mathfrak{g}^*` for
which some tangent vector $`v` at {lean}`x` satisfies
$`\nu(\xi) = \tfrac{1}{2} \operatorname{Hess}_x(\mu^{\xi})(v, v)` for every $`\xi` in the isotropy
algebra $`\mathfrak{g}_x`, where $`\mu^{\xi}` is the component $`y \mapsto \mu y \xi` and
$`\operatorname{Hess}_x` is {name}`TauCeti.criticalHessian`. For a torus moment map, {lean}`μ` maps
the neighbourhoods of {lean}`x` onto the neighbourhoods of $`\mu(x)` within
$`\mu(x) + \operatorname{localCone}(I', \mu, x)`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.map_nhds_eq_nhdsWithin_vadd_localCone`). -/
def localCone (μ : M → Module.Dual ℝ (GroupLieAlgebra I G)) (x : M) : Set (StrongDual ℝ E) :=
  {ν | ∃ v : TangentSpace I' x, ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
    ν ξ = criticalHessian I' (fun y ↦ μ y ξ) x v v / 2}

variable {I'}

/-- Membership in the local cone, unfolded. -/
theorem mem_localCone_iff {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {x : M}
    {ν : StrongDual ℝ E} :
    ν ∈ localCone I' μ x ↔ ∃ v : TangentSpace I' x,
      ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
        ν ξ = criticalHessian I' (fun y ↦ μ y ξ) x v v / 2 :=
  Iff.rfl

/-- *The local cone contains the annihilator of the isotropy algebra.* A covector
$`\nu \in \mathfrak{g}^*` vanishing on the isotropy algebra $`\mathfrak{g}_x` lies in the local cone
at {lean}`x`: its values on $`\mathfrak{g}_x` are half the Hessians at {lean}`x` of the components
$`\mu^{\xi}` on the zero tangent vector. -/
theorem mem_localCone_of_forall_eq_zero {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {x : M}
    {ν : StrongDual ℝ E}
    (hν : ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0) :
    ν ∈ localCone I' μ x :=
  ⟨0, fun ξ hξ ↦ by simp [hν ξ hξ]⟩

/-- *The local cone is a cone.* A nonnegative multiple $`t \cdot \nu` of a covector {lean}`ν` of the
local cone at {lean}`x` lies in the local cone: if the tangent vector $`v` gives {lean}`ν`, then
$`\sqrt{t} \cdot v` gives $`t \cdot \nu`, the Hessians being quadratic in the tangent vector. -/
theorem smul_mem_localCone {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {x : M}
    {ν : StrongDual ℝ E} (hν : ν ∈ localCone I' μ x) {t : ℝ} (ht : 0 ≤ t) :
    t • ν ∈ localCone I' μ x := by
  obtain ⟨v, hv⟩ := mem_localCone_iff.1 hν
  refine mem_localCone_iff.2 ⟨Real.sqrt t • v, fun ξ hξ ↦ ?_⟩
  have hH : criticalHessian I' (fun y ↦ μ y ξ) x (Real.sqrt t • v) (Real.sqrt t • v) =
      t * criticalHessian I' (fun y ↦ μ y ξ) x v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.mul_self_sqrt ht]
  rw [hH, mul_div_assoc, ← hv ξ hξ]
  -- `(t • ν) ξ` is `t * ν ξ` by the definition of the pointwise action; `smul_apply` cannot be
  -- rewritten here because `ξ` lies in `GroupLieAlgebra I G`, a synonym of the domain `E` of `ν`.
  rfl

end LocalCone

namespace SmoothTwoForm.IsMomentMap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section WeightChart

variable {n : ℕ} {K F : Type*} [Monoid K] [MulAction K M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {χ : Fin n → K → Circle} {β : Fin n → StrongDual ℝ F} {exp : F → K}
  {chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {x : M}

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- A chart sending {lean}`x` to $`0` sends $`0` back to {lean}`x`. -/
private theorem chart_symm_zero (hx : x ∈ chart.source) (hcx : chart x = 0) :
    chart.symm 0 = x :=
  hcx ▸ chart.left_inv hx

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- A chart sending {lean}`x` to $`0` has $`0` in its target. -/
private theorem zero_mem_chart_target (hx : x ∈ chart.source) (hcx : chart x = 0) :
    (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
  hcx ▸ chart.map_source hx

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [LieGroup I ∞ G] in
/-- *Orbit directions in a weight chart.* Let {lean}`K` act on {lean}`M` fixing the orbit of
{lean}`x` under {lean}`G` pointwise, for instance the stabilizer of {lean}`x` in the commutative
group {lean}`G`, and let {lean}`chart` be a chart at {lean}`x` in which {lean}`K` acts by the
rotations of characters $`\chi_j` with real weights $`\beta_j`. Then the tangent vectors $`\xi_M(x)`
to the orbit have zero coordinates of nonzero weight. -/
theorem coord_mfderiv_fundamentalVectorField_eq_zero
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source)
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x) {k : Fin n} (hk : β k ≠ 0)
    (ξ : GroupLieAlgebra I G) :
    (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField I' ξ x)).1 k = 0 ∧
      (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField I' ξ x)).2 k = 0 := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  -- The coordinates `(q_k, p_k)`, a continuous linear map.
  set L : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj k).comp (.fst ℝ _ _)).prod ((EuclideanSpace.proj k).comp (.snd ℝ _ _))
  -- Near `1`, the orbit `g • x` stays in the chart, where it is fixed by `K`.
  have hev : (fun g : G ↦ L (chart (g • x))) =ᶠ[𝓝 1] fun _ ↦ 0 := by
    have hc : Continuous fun g : G ↦ g • x := continuous_id.smul continuous_const
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (chart.open_source.mem_nhds (by rwa [one_smul]))] with g hg
    have hz (h : K) : weightRotation (fun j ↦ Complex.arg (χ j h)) (chart (g • x)) =
        chart (g • x) := by
      rw [← hequiv h _ hg, hfix]
    have h0 := (forall_weightRotation_apply_eq_self_iff β _).1 (fun η ↦ by
      simpa only [hβ, weightRotation_arg_circleExp] using hz (exp η)) k hk
    simp [L, h0.1, h0.2]
  have hcomp := mfderiv_comp_apply_of_eq (1 : G) (chart.mdifferentiableAt (by simp) hx)
    ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).mdifferentiableAt
      (by simp)) (one_smul G x) ξ
  have hL := mfderiv_comp_apply (1 : G) L.mdifferentiableAt
    ((chart.mdifferentiableAt (by simp) ((one_smul G x).symm ▸ hx)).comp (1 : G)
      ((ContMDiffSMul.contMDiff_smul_const (I := I) (I' := I') (n := ∞) x).mdifferentiableAt
        (by simp))) ξ
  -- `L ∘ (chart ∘ (· • x))` is `fun g ↦ L (chart (g • x))` by definition of composition. Rewriting
  -- with `Function.comp_def` instead also rewrites the base points of the tangent spaces in the
  -- type of `hL`, after which `hcomp` no longer matches.
  rw [show L ∘ (chart ∘ fun g : G ↦ g • x) = fun g ↦ L (chart (g • x)) from rfl, hev.mfderiv_eq,
    mfderiv_const, L.mfderiv_eq, one_smul] at hL
  rw [ContinuousLinearMap.comp_zero, hcomp] at hL
  rw [fundamentalVectorField_apply]
  exact ⟨congrArg Prod.fst hL.symm, congrArg Prod.snd hL.symm⟩

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative at a point {lean}`z` of the target of a chart of the moment map read through the
inverse of the chart, $`\mu \circ \operatorname{chart}^{-1}`, is
$`d\mu_y \circ d(\operatorname{chart}^{-1})_z` for $`y = \operatorname{chart}^{-1}(z)`. -/
theorem fderiv_comp_symm_apply_apply_of_mem_target
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z ∈ chart.target) {y : M}
    (hzy : chart.symm z = y) (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ξ : GroupLieAlgebra I G) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) z
        w ξ =
      h.differential y (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I'
        chart.symm z w) ξ := by
  subst hzy
  have hchain := (mvfderiv_eq_fderiv_apply ((fun y ↦
    (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) z w).symm.trans
    (((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ z w).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans (mfderiv_comp_apply_of_eq z
      (h.contMDiff_toContinuousLinearMap.mdifferentiableAt (by simp))
      (chart.symm.mdifferentiableAt (by simp) hz) rfl w))
  exact congr($(hchain.trans (h.mfderiv_toContinuousLinearMap_apply _ _)) ξ)

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative at $`0` of the moment map read through the inverse of a chart,
$`\mu \circ \operatorname{chart}^{-1}`, is $`d\mu_x \circ d(\operatorname{chart}^{-1})_0`. -/
theorem fderiv_comp_symm_apply_apply
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hx : x ∈ chart.source)
    (hcx : chart x = 0) (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (ξ : GroupLieAlgebra I G) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
        w ξ =
      h.differential x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I'
        chart.symm 0 w) ξ :=
  fderiv_comp_symm_apply_apply_of_mem_target h (zero_mem_chart_target hx hcx)
    (chart_symm_zero hx hcx) w ξ

omit [I'.Boundaryless] [I.Boundaryless] in
/-- In a symplectic chart at {lean}`x` with {lean}`chart x = 0`, the derivative at $`0` of the
moment map read through the chart, $`\mu \circ \operatorname{chart}^{-1}`, is
$`w \mapsto \omega_0(d\operatorname{chart}(\xi_M(x)), w)`. -/
theorem fderiv_comp_symm_apply_eq_stdSymplecticForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hx : x ∈ chart.source)
    (hcx : chart x = 0)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (ξ : GroupLieAlgebra I G) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
        w ξ =
      stdSymplecticForm (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        chart x (fundamentalVectorField I' ξ x)) w := by
  have hu : mvfderiv I' chart x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      I' chart.symm 0 w) = w := by
    have hs := chart_symm_zero hx hcx
    have h0 := zero_mem_chart_target hx hcx
    subst hs
    exact ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ _).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans
      (chart.mfderiv_apply_mfderiv_symm_apply (by simp) h0 w)
  refine ((fderiv_comp_symm_apply_apply h hx hcx w ξ).trans
    ((h.differential_apply_eq_eval₂ x _ ξ).trans (hform _ _))).trans ?_
  refine (congrArg (stdSymplecticForm _) hu).trans ?_
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, InfinitesimalAction.fundamental_apply,
    NormedSpace.fromTangentSpace_apply]

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative of $`\mu \circ \operatorname{chart}^{-1}` at $`0` vanishes on the vectors whose
coordinates of weight zero vanish: these are {lean}`σ`-orthogonal to the orbit directions, which
have no coordinates of nonzero weight. -/
private theorem fderiv_comp_symm_eq_zero
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source) (hcx : chart x = 0)
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hw : ∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0
      w = 0 := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [fderiv_comp_symm_apply_eq_stdSymplecticForm h hx hcx hform w ξ, zero_apply]
  exact stdSymplecticForm_eq_zero_of_mem_coordSubmodule (s := {k | β k ≠ 0}ᶜ)
    (mem_coordSubmodule.2 fun k hk ↦
      coord_mfderiv_fundamentalVectorField_eq_zero (G := G) hβ hx hequiv hfix (by simpa using hk) ξ)
    (mem_coordSubmodule.2 fun k hk ↦ hw k (by simpa using hk))

omit [I'.Boundaryless] [I.Boundaryless] in
/-- The derivative of $`\mu \circ \operatorname{chart}^{-1}` at $`0` is onto the covectors vanishing
on the isotropy algebra $`\mathfrak{g}_x`. -/
private theorem exists_fderiv_comp_symm_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hx : x ∈ chart.source) (hcx : chart x = 0) {ν : StrongDual ℝ E}
    (hν : ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0) :
    ∃ w, fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
      chart.symm) 0 w = ν := by
  obtain ⟨u, hu⟩ : ν.toLinearMap ∈ LinearMap.range (h.differential x) :=
    (h.range_differential (hσ.isNondegenerate.nondegenerate_bilinFormAt x)).symm ▸
      (Submodule.mem_dualAnnihilator _).2 hν
  have hs := chart.mfderiv_symm_apply_mfderiv_apply (by simp) hx u
  rw [hcx] at hs
  have key (ξ : GroupLieAlgebra I G) : h.differential x
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I' chart.symm 0
        (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x u)) ξ =
        ν ξ :=
    (congrArg (fun v ↦ h.differential x v ξ) hs).trans congr($hu ξ)
  exact ⟨_, ContinuousLinearMap.ext fun ξ ↦
    (fderiv_comp_symm_apply_apply h hx hcx _ ξ).trans (key ξ)⟩

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [LieGroup I ∞ G] [MulAction G M] [ContMDiffSMul I I' ∞ G M] in
/-- *The Hessian of an isotropy component in a weight chart.* If
$`\mu \circ \iota = \mu(x) \circ \iota + \mu_{\beta}` in a chart at {lean}`x` with
{lean}`chart x = 0`, then half the Hessian at {lean}`x` of the component $`\mu^{\iota \eta}` is the
weight model component $`\mu_{\beta}^{\eta}`, read through the differential of the chart. -/
private theorem criticalHessian_div_two_eq_weightMomentMap {ι : F →L[ℝ] E} (hx : x ∈ chart.source)
    (hcx : chart x = 0)
    (hμ : ∀ y ∈ chart.source, ∀ η, μ y (ι η) = μ x (ι η) + weightMomentMap β (chart y) η)
    (η : F) (v : TangentSpace I' x) :
    criticalHessian I' (fun y ↦ μ y (ι η)) x v v / 2 =
      weightMomentMap β (mvfderiv I' chart x v) η := by
  have hf (y) (hy : y ∈ chart.source) := hμ y hy η
  have hcrit : x ∈ criticalPoints I' fun y ↦ μ y (ι η) := by
    rw [mem_criticalPoints_iff_weightGenerator_eq_zero hf hx, hcx, map_zero]
  have h := congr($(toQuadraticMap_toBilinForm_criticalHessian_eq_comp_of_weightMomentMap hf hx
    hcrit) v)
  simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
    QuadraticMap.comp_apply, ContinuousLinearMap.coe_coe,
    hessianQuadraticForm_weightMomentMap_apply] at h
  rw [h, weightMomentMap_apply]
  ring

omit [I.Boundaryless] in
/-- *The local cone in a weight chart.* Let $`\iota : \mathfrak{h} \to \mathfrak{g}` have image the
isotropy algebra $`\mathfrak{g}_x`, and let $`\mu \circ \iota = \mu(x) \circ \iota + \mu_{\beta}` in
a chart at {lean}`x` with {lean}`chart x = 0`. Then the local cone at {lean}`x` consists of the
covectors $`\nu` with $`\nu \circ \iota` in the cone of the negative weights $`-\beta_k`. -/
private theorem localCone_eq_of_weightChart {ι : F →L[ℝ] E}
    (hiso : ∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ∃ η, ι η = ξ)
    (hx : x ∈ chart.source) (hcx : chart x = 0)
    (hμ : ∀ y ∈ chart.source, ∀ η, μ y (ι η) = μ x (ι η) + weightMomentMap β (chart y) η) :
    localCone I' μ x = {ν | ν.comp ι ∈ range (weightMomentMap β)} := by
  -- The values of `μ_β` are the halved Hessians, read through the differential of the chart, which
  -- is bijective.
  ext ν
  rw [mem_localCone_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨mvfderiv I' chart x v, ContinuousLinearMap.ext fun η ↦ ?_⟩
    rw [← criticalHessian_div_two_eq_weightMomentMap hx hcx hμ, ContinuousLinearMap.comp_apply,
      hv _ ((hiso _).2 ⟨η, rfl⟩)]
  · rintro ⟨z, hz⟩
    obtain ⟨v, rfl⟩ := (chart.bijective_mvfderiv (by simp) hx).2 z
    refine ⟨v, fun ξ hξ ↦ ?_⟩
    obtain ⟨η, rfl⟩ := (hiso ξ).1 hξ
    rw [criticalHessian_div_two_eq_weightMomentMap hx hcx hμ, hz, ContinuousLinearMap.comp_apply]

omit [I.Boundaryless] in
/-- *Convexity charts and the local cone from a weight chart.* Let
$`\iota : \mathfrak{h} \to \mathfrak{g}` be injective with image the isotropy algebra
$`\mathfrak{g}_x`, and let {lean}`chart` be a chart at {lean}`x`, sending {lean}`x` to $`0`, in
which $`\mu \circ \iota = \mu(x) \circ \iota + \mu_{\beta}` for weights
$`\beta_j \in \mathfrak{h}^*`, and such that the derivative at $`0` of
$`\mu \circ \operatorname{chart}^{-1}` is onto the covectors vanishing on $`\mathfrak{g}_x` and
vanishes on the vectors whose coordinates of weight zero vanish. Then {lean}`x` lies in a convexity
chart of {lean}`μ`, and {lean}`μ` maps the neighbourhood filter of {lean}`x` onto that of $`\mu(x)`
within $`\mu(x)` plus the local cone at {lean}`x`. The local cone consists of the covectors
vanishing on $`\mathfrak{g}_x` plus the cone of the negatives of the covectors
$`\beta_j \circ r \in \mathfrak{g}^*`, for a left inverse $`r` of {lean}`ι`; these extend the
weights $`\beta_j`. -/
private theorem exists_isConvexChart_and_map_nhds_eq_of_weightChart
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    {ι : F →L[ℝ] E} (hι : Injective ι)
    (hiso : ∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ∃ η, ι η = ξ)
    (hx : x ∈ chart.source) (hcx : chart x = 0)
    (hsurj : ∀ ν : StrongDual ℝ E, (∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
      ν ξ = 0) → ∃ w, fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
        StrongDual ℝ E)) ∘ chart.symm) 0 w = ν)
    (hvan : ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) →
      fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
        chart.symm) 0 w = 0)
    (hμ : ∀ y ∈ chart.source, ∀ η, μ y (ι η) = μ x (ι η) + weightMomentMap β (chart y) η) :
    (∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U) ∧
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ localCone I' μ x]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∧
    ∃ β' : Fin n → StrongDual ℝ E, (∀ k η, β' k (ι η) = β k η) ∧ localCone I' μ x =
      {ν | ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0} +
        range (weightMomentMap β') := by
  have h0 := zero_mem_chart_target hx hcx
  -- `μ ∘ chart⁻¹` is smooth at `0`.
  have hcd : ContDiffAt ℝ ∞
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0 :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiff_toContinuousLinearMap (chart.symm 0)).comp 0
      ((chart.symm.contMDiffOn_toFun 0 h0).contMDiffAt (chart.open_target.mem_nhds h0)))
  have hf (y) (hy : y ∈ chart.toOpenPartialHomeomorph.source) :
      ((LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) -
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E)).comp ι =
        weightMomentMap β (chart.toOpenPartialHomeomorph y) := by
    ext η
    exact sub_eq_iff_eq_add'.2 (hμ y hy η)
  have hrange (ν : StrongDual ℝ E) (hν : ν.comp ι = 0) :=
    hsurj ν fun ξ hξ ↦ by
      obtain ⟨η, rfl⟩ := (hiso ξ).1 hξ
      exact congr($hν η)
  -- A left inverse `r` of `ι`.
  obtain ⟨r₀, hr₀⟩ := ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hι)
  have hr : LeftInverse (LinearMap.toContinuousLinearMap r₀) ι := fun η ↦ congr($hr₀ η)
  rw [localCone_eq_of_weightChart hiso hx hcx hμ]
  refine ⟨exists_isConvexChart_of_comp_eq_weightMomentMap (ψ := chart.toOpenPartialHomeomorph)
    hx hcx hι hf (hcd.hasStrictFDerivAt_fderiv (by simp)) hrange hvan,
    map_nhds_eq_nhdsWithin_of_comp_eq_weightMomentMap (ψ := chart.toOpenPartialHomeomorph)
      hx hcx hι hf (hcd.hasStrictFDerivAt_fderiv (by simp)) hrange hvan,
    fun k ↦ (β k).comp (LinearMap.toContinuousLinearMap r₀), fun k η ↦ congr(β k $(hr η)), ?_⟩
  rw [← coe_ker_precomp_add_range_weightMomentMap hr]
  congr 1
  -- The covectors vanishing on the image of `ι` are those vanishing on `𝔤_x`.
  ext a
  have ha : a ∈ (ContinuousLinearMap.precomp ℝ ι : StrongDual ℝ E →L[ℝ] StrongDual ℝ F).ker ↔
      a.comp ι = 0 := by
    simp
  rw [SetLike.mem_coe, ha, mem_ofPred_eq]
  refine ⟨fun ha ξ hξ ↦ ?_, fun ha ↦ ContinuousLinearMap.ext fun η ↦ ha _ ((hiso _).2 ⟨η, rfl⟩)⟩
  obtain ⟨η, rfl⟩ := (hiso ξ).1 hξ
  exact congr($ha η)

end WeightChart

/-! ### Convexity charts and local cones at every point -/

section Stabilizer

variable [CompactSpace G] [T2Space M]

/-- *The weight chart of the stabilizer.* Let a compact commutative Lie group {lean}`G` act smoothly
on a finite-dimensional symplectic manifold $`(M, \sigma)` without boundary, preserving {lean}`σ`,
with moment map {lean}`μ`, and let $`x \in M`, with stabilizer $`G_x` and isotropy algebra
$`\mathfrak{g}_x`. Then there are continuous characters $`\chi_k : G_x \to S^1` with weights
$`\beta_k \in \mathfrak{g}_x^*`, $`\chi_k(\exp(\xi)) = e^{i \beta_k(\xi)}` for
$`\xi \in \mathfrak{g}_x`, and a chart of {lean}`M` at {lean}`x` with values in
$`\mathbb{C}^n = \mathbb{R}^n \times \mathbb{R}^n`, sending {lean}`x` to $`0`, such that:

* its source is $`G_x`-invariant and $`g \in G_x` acts in it by the rotation
  $`z_k \mapsto \chi_k(g) z_k`;
* it pulls the standard symplectic form back to {lean}`σ`;
* $`\mu = \mu(x) + \mu_{\beta}` on $`\mathfrak{g}_x`, over the source of the chart, where
  $`\mu_{\beta}` is the weight model moment map;
* the derivative at $`0` of $`\mu \circ \operatorname{chart}^{-1}`, read in the continuous dual
  $`\mathfrak{g}^*`, is onto the covectors vanishing on $`\mathfrak{g}_x`;
* this derivative vanishes on the vectors whose coordinates of weight zero vanish.

Here $`\mathfrak{g}_x` is given as a subspace $`F` of the model space of $`\mathfrak{g}`, the image
of the Lie algebra of $`G_x`. By the first three properties the chart is a weight chart of $`G_x` at
its fixed point {lean}`x`: symplectic coordinates in which $`G_x` acts through the characters
$`\chi_k`, as in the weight normal form
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`. The other properties of that
normal form, such as the image of the chart being a ball, are not recorded here. -/
theorem exists_weightChart_stabilizer [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ (n : ℕ) (F : Submodule ℝ E) (β : Fin n → StrongDual ℝ F)
      (χ : Fin n → MulAction.stabilizer G x →ₜ* Circle)
      (chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      (∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ξ ∈ F) ∧
      (∀ k (g : MulAction.stabilizer G x) (η : F),
        (g : G) = mulInvariantExp (I := I) (η : E) → χ k g = Circle.exp (β k η)) ∧
      x ∈ chart.source ∧ chart x = 0 ∧
      (∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
        chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y)) ∧
      (∀ y ∈ chart.source, ∀ v w : TangentSpace I' y,
        σ.eval₂ y v w = stdSymplecticForm (mvfderiv I' chart y v) (mvfderiv I' chart y w)) ∧
      (∀ y ∈ chart.source, ∀ η : F,
        μ y (η : E) = μ x (η : E) + weightMomentMap β (chart y) η) ∧
      (∀ ν : StrongDual ℝ E, (∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
        ν ξ = 0) → ∃ w, fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) :
          StrongDual ℝ E)) ∘ chart.symm) 0 w = ν) ∧
      ∀ w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) →
        fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
          chart.symm) 0 w = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have hH : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_stabilizer (continuous_id.smul continuous_const)
  -- The stabilizer `G_x` is a compact commutative Lie group fixing `x`.
  set H := (Lie.lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)).toSubmodule
  set d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have : ContMDiffSMul 𝓘(ℝ, H) I' ∞ (MulAction.stabilizer G x) M := d.contMDiffSMul
  have : CompactSpace (MulAction.stabilizer G x) := isCompact_iff_compactSpace.mp hH.isCompact
  have hφ : MDifferentiableAt 𝓘(ℝ, H) I (MulAction.stabilizer G x).subtype 1 :=
    (d.contMDiff_subtypeVal 1).mdifferentiableAt (by simp)
  obtain ⟨n, χ, β, chart, r, hβ, -, hxc, hcx, -, -, hequiv, hform, -, hμc⟩ :=
    (h.comp_monoidHom _ hφ fun _ _ ↦ rfl).exists_weightModelChart hσ (fun g ↦ hG g)
      fun g ↦ g.property
  -- The differential `dι : Lie(G_x) → 𝔤` of the inclusion is injective, onto `𝔤_x`.
  set L := (MulAction.stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, H) I
  have hL : Injective L := d.injective_groupLieAlgebraMap_subtype
  have hrange : L.range = ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule :=
    Lie.range_groupLieAlgebraMap_subtype_stabilizer d
  -- `dι`, read on the model spaces, and its image `F`, onto which it is a linear equivalence `e`.
  let ι : H →ₗ[ℝ] E :=
    { toFun := fun η ↦ L η
      map_add' := L.map_add
      map_smul' := L.map_smul }
  set F := LinearMap.range ι
  set e := LinearEquiv.ofInjective ι hL
  set es : F →L[ℝ] H := LinearMap.toContinuousLinearMap e.symm.toLinearMap
  have hes (η : F) : ι (es η) = η := congrArg Subtype.val (e.apply_symm_apply η)
  -- The weights, read on the model space `H` of the Lie algebra of `G_x`.
  let β' : Fin n → StrongDual ℝ H := β
  have hfix (g : MulAction.stabilizer G x) (g' : G) : g • g' • x = g' • x :=
    MulAction.le_stabilizer_smul_right g' x g.property
  refine ⟨n, F, fun k ↦ (β' k).comp es, χ, chart, fun ξ ↦ ?_, fun k g η hg ↦ ?_, hxc, hcx,
    hequiv, hform, fun y hy η ↦ ?_, fun ν hν ↦ exists_fderiv_comp_symm_eq h hσ hxc hcx hν,
    fun w hw ↦ fderiv_comp_symm_eq_zero (F := H) h hβ hxc hcx (fun g y hy ↦ (hequiv g y hy).2)
      hfix (hform x hxc) fun k hk ↦ hw k ?_⟩
  · rw [← LieSubalgebra.mem_toSubmodule, ← hrange, LinearMap.mem_range]
    exact Iff.rfl
  · -- The inclusion `G_x → G` intertwines the exponentials, so `g` is the exponential in `G_x`.
    have hexp := d.subtypeVal.map_mulInvariantExp (es η)
    simp only [Lie.EmbeddedLieSubgroupData.toMonoidHom_subtypeVal,
      Lie.EmbeddedLieSubgroupData.subtypeVal_apply] at hexp
    rw [← hes η] at hg
    obtain rfl : g = mulInvariantExp (I := 𝓘(ℝ, H)) (es η) := Subtype.ext (hg.trans hexp.symm)
    exact hβ k (es η)
  · have h : μ y (ι (es η)) = μ x (ι (es η)) + weightMomentMap β (chart y) (es η) :=
      hμc y hy (es η)
    rw [hes η] at h
    rw [h]
    simp [weightMomentMap_apply, β']
  · simp only [β', hk, ContinuousLinearMap.zero_comp]

/-- *The moment map read in the weight chart of the stabilizer.* Let a compact commutative Lie group
{lean}`G` act smoothly on a finite-dimensional symplectic manifold $`(M, \sigma)` without boundary,
preserving {lean}`σ`, with moment map {lean}`μ`, and let $`x \in M`, with isotropy algebra
$`\mathfrak{g}_x`, given as a subspace $`F` of the model space of $`\mathfrak{g}`. Then there are
weights $`\beta_k \in F^*` and a chart of {lean}`M` at {lean}`x` with values in
$`\mathbb{C}^n = \mathbb{R}^n \times \mathbb{R}^n`, sending {lean}`x` to $`0`, in which
$`g = \mu \circ \operatorname{chart}^{-1}`, read in the continuous dual $`\mathfrak{g}^*`, is smooth
at $`0` and reads on $`F` as the weight model near $`0`, $`g = g(0) + \mu_{\beta}`; its derivative
at $`0` is onto the covectors vanishing on $`F` and vanishes on the vectors whose coordinates of
weight zero vanish. These are the hypotheses of the local models of the norm square of a moment map,
such as
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormSq")}`TauCeti.exists_eventuallyEq_norm_sq_comp_of_comp_eq_weightMomentMap`;
the chart is the weight chart
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightChart_stabilizer`. -/
theorem exists_weightChart_comp_eq_weightMomentMap
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ (n : ℕ) (F : Submodule ℝ E) (β : Fin n → StrongDual ℝ F)
      (chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      (∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ξ ∈ F) ∧
      x ∈ chart.source ∧ chart x = 0 ∧
      ContDiffAt ℝ ∞ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
        chart.symm) 0 ∧
      (∀ᶠ v in 𝓝 0, (((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
        chart.symm) v - ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
          chart.symm) 0).comp F.subtypeL = weightMomentMap β v) ∧
      (∀ a : StrongDual ℝ E, a.comp F.subtypeL = 0 → ∃ v, fderiv ℝ
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm) 0 v =
          a) ∧
      ∀ v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        (∀ k, β k = 0 → v.1 k = 0 ∧ v.2 k = 0) →
        fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘
          chart.symm) 0 v = 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨n, F, β, -, chart, hiso, -, hx, hcx, -, -, hμ, hrange, hvan⟩ :=
    h.exists_weightChart_stabilizer hσ hG x
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcx ▸ chart.map_source hx
  have hs0 : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  refine ⟨n, F, β, chart, hiso, hx, hcx, ((contMDiffOn_iff_contDiffOn.1
      (h.contMDiff_toContinuousLinearMap.comp_contMDiffOn chart.symm.contMDiffOn_toFun)).contDiffAt
        (chart.open_target.mem_nhds h0)),
    eventually_of_mem (chart.open_target.mem_nhds h0) fun v hv ↦ ?_,
    fun a ha ↦ hrange a fun ξ hξ ↦ by simpa using congr($ha ⟨ξ, (hiso ξ).1 hξ⟩), hvan⟩
  simp only [comp_apply, hs0]
  refine ContinuousLinearMap.ext fun η ↦ ?_
  have hη := hμ _ (chart.map_target hv) η
  rw [chart.right_inv hv] at hη
  -- Both sides are values of the linear maps `μ y` at `η`.
  exact sub_eq_iff_eq_add'.2 hη

/-- Convexity charts and local cones of a torus moment map at a point {lean}`x`, from the weight
chart of the stabilizer $`G_x`. -/
private theorem exists_isConvexChart_and_map_nhds_eq [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    (∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U) ∧
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ localCone I' μ x]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∧
    ∃ (n : ℕ) (χ : Fin n → MulAction.stabilizer G x →ₜ* Circle) (β : Fin n → StrongDual ℝ E)
      (chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      (∀ k (g : MulAction.stabilizer G x),
        ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
          (g : G) = mulInvariantExp (I := I) ξ → χ k g = Circle.exp (β k ξ)) ∧
      x ∈ chart.source ∧ chart x = 0 ∧
      (∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
        chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y)) ∧
      (∀ y ∈ chart.source, ∀ v w : TangentSpace I' y,
        σ.eval₂ y v w = stdSymplecticForm (mvfderiv I' chart y v) (mvfderiv I' chart y w)) ∧
      (∀ y ∈ chart.source, ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
        μ y ξ = μ x ξ + weightMomentMap β (chart y) ξ) ∧
      localCone I' μ x =
        {ν | ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0} +
          range (weightMomentMap β) := by
  obtain ⟨n, F, β, χ, chart, hiso, hχ, hx, hcx, hequiv, hform, hμ, hrange, hvan⟩ :=
    h.exists_weightChart_stabilizer hσ hG x
  obtain ⟨hU, hmap, β', hβ'ι, hβ'⟩ :=
    h.exists_isConvexChart_and_map_nhds_eq_of_weightChart (ι := F.subtypeL)
      Subtype.val_injective (fun ξ ↦ (hiso ξ).trans
        ⟨fun hξ ↦ ⟨⟨ξ, hξ⟩, rfl⟩, by rintro ⟨η, rfl⟩; exact η.property⟩) hx hcx hrange hvan hμ
  refine ⟨hU, hmap, n, χ, β', chart, fun k g ξ hξ hg ↦ ?_, hx, hcx, hequiv, hform,
    fun y hy ξ hξ ↦ ?_, hβ'⟩
  · have hξF := (hiso ξ).1 hξ
    exact (hχ k g ⟨ξ, hξF⟩ hg).trans congr(Circle.exp $((hβ'ι k ⟨ξ, hξF⟩).symm))
  · -- On `𝔤_x` the `β'ₖ` are the weights `βₖ` of the chart.
    refine (hμ y hy ⟨ξ, (hiso ξ).1 hξ⟩).trans (congrArg _ ?_)
    rw [weightMomentMap_apply β' _ ξ]
    simp [← hβ'ι]

/-- *Convexity charts of a torus moment map.* Let a compact commutative Lie group {lean}`G` act
smoothly on a finite-dimensional symplectic manifold $`(M, \sigma)` without boundary, preserving
{lean}`σ`, with moment map {lean}`μ`. Then every point {lean}`x` of {lean}`M`, whatever its
isotropy, lies in a convexity chart of {lean}`μ`, read in the continuous dual $`\mathfrak{g}^*`. -/
theorem exists_isConvexChart (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ U, x ∈ U ∧
      IsConvexChart (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) U :=
  have : T2Space G := I.t2Space_of_lieGroup ∞
  (h.exists_isConvexChart_and_map_nhds_eq hσ hG x).1

/-- *The local cone of a torus moment map.* Let a compact commutative Lie group {lean}`G` act
smoothly on a finite-dimensional symplectic manifold $`(M, \sigma)` without boundary, preserving
{lean}`σ`, with moment map {lean}`μ`, and let $`x \in M`, with isotropy algebra $`\mathfrak{g}_x`.
For $`\xi \in \mathfrak{g}_x` the point {lean}`x` is a critical point of the component $`\mu^{\xi}`.
Let $`C_x =` {lean}`TauCeti.localCone I' μ x` be the set of covectors $`\nu \in \mathfrak{g}^*` for
which some tangent vector $`v` at {lean}`x` satisfies
$`\nu(\xi) = \tfrac{1}{2} \operatorname{Hess}_x(\mu^{\xi})(v, v)` for every
$`\xi \in \mathfrak{g}_x`. Then {lean}`μ`, read in the continuous dual $`\mathfrak{g}^*`, maps the
neighbourhood filter of {lean}`x` onto the neighbourhood filter of $`\mu(x)` within the local cone
$`\mu(x) + C_x`: near {lean}`x` the image of {lean}`μ` lies in $`\mu(x) + C_x`, and {lean}`μ` maps
every neighbourhood of {lean}`x` onto a neighbourhood of $`\mu(x)` in $`\mu(x) + C_x`.

The set $`C_x` contains every covector vanishing on $`\mathfrak{g}_x`
({name}`TauCeti.mem_localCone_of_forall_eq_zero`) and is the annihilator of $`\mathfrak{g}_x` plus
the cone of the negatives of the extended weights of $`G_x`
({forward}`exists_localCone_eq_add_range_weightMomentMap`), so $`\mu(x) + C_x` is the local cone of
Hilgert, Neeb and Plank. -/
theorem map_nhds_eq_nhdsWithin_vadd_localCone
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ localCone I' μ x]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) :=
  have : T2Space G := I.t2Space_of_lieGroup ∞
  (h.exists_isConvexChart_and_map_nhds_eq hσ hG x).2.1

/-- *The local cone of a torus moment map, as an annihilator plus the cone of the weights.* Let a
compact commutative Lie group {lean}`G` act smoothly on a finite-dimensional symplectic manifold
$`(M, \sigma)` without boundary, preserving {lean}`σ`, with moment map {lean}`μ`, and let
$`x \in M`, with stabilizer $`G_x` and isotropy algebra $`\mathfrak{g}_x`. Then there are continuous
characters $`\chi_k : G_x \to S^1` and covectors $`\beta_k \in \mathfrak{g}^*` extending their
weights, $`\chi_k(\exp(\xi)) = e^{i \beta_k(\xi)}` for $`\xi \in \mathfrak{g}_x`, such that the
local cone $`C_x =` {lean}`TauCeti.localCone I' μ x` of
{name}`map_nhds_eq_nhdsWithin_vadd_localCone` is the annihilator of $`\mathfrak{g}_x` plus the cone
spanned by the negatives $`-\beta_k`: the image of the weight model moment map $`\mu_{\beta}`. This
is the description $`\mathfrak{g}_x^{\perp} + \operatorname{cone}\{-\beta_k\}` of the local cone of
Hilgert, Neeb and Plank. In particular $`\beta_k(\xi) \in \mathbb{Z}` whenever
$`\xi \in \mathfrak{g}_x` and $`\exp(2\pi \xi) = 1`.

The $`\chi_k` are the characters of $`G_x` in a weight chart at {lean}`x`, and the $`\beta_k` extend
its weights to $`\mathfrak{g}`: there is a chart of {lean}`M` at {lean}`x` with values in
$`\mathbb{C}^n = \mathbb{R}^n \times \mathbb{R}^n`, sending {lean}`x` to $`0`, whose source is
$`G_x`-invariant, in which $`g \in G_x` acts by the rotation $`z_k \mapsto \chi_k(g) z_k`, which
pulls the standard symplectic form back to {lean}`σ`, and over whose source
$`\mu = \mu(x) + \mu_{\beta}` on $`\mathfrak{g}_x`. -/
theorem exists_localCone_eq_add_range_weightMomentMap [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    ∃ (n : ℕ) (χ : Fin n → MulAction.stabilizer G x →ₜ* Circle) (β : Fin n → StrongDual ℝ E)
      (chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞),
      (∀ k (g : MulAction.stabilizer G x),
        ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
          (g : G) = mulInvariantExp (I := I) ξ → χ k g = Circle.exp (β k ξ)) ∧
      x ∈ chart.source ∧ chart x = 0 ∧
      (∀ g : MulAction.stabilizer G x, ∀ y ∈ chart.source, (g : G) • y ∈ chart.source ∧
        chart ((g : G) • y) = weightRotation (fun k ↦ Complex.arg (χ k g)) (chart y)) ∧
      (∀ y ∈ chart.source, ∀ v w : TangentSpace I' y,
        σ.eval₂ y v w = stdSymplecticForm (mvfderiv I' chart y v) (mvfderiv I' chart y w)) ∧
      (∀ y ∈ chart.source, ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x,
        μ y ξ = μ x ξ + weightMomentMap β (chart y) ξ) ∧
      localCone I' μ x =
        {ν | ∀ ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x, ν ξ = 0} +
          range (weightMomentMap β) :=
  (h.exists_isConvexChart_and_map_nhds_eq hσ hG x).2.2

/-- *The local cone of a torus moment map, through the linearized isotropy action.* Let a compact
commutative Lie group {lean}`G` act smoothly on a finite-dimensional symplectic manifold
$`(M, \sigma)` without boundary, preserving {lean}`σ`, with moment map {lean}`μ`, and let
$`x \in M`. For $`\xi` in the isotropy algebra $`\mathfrak{g}_x`, let $`A_{\xi}` be the linearized
isotropy action on $`T_x M` ({name}`TauCeti.isotropyLinearization`). Then {lean}`μ` maps the
neighbourhood filter of {lean}`x` onto the neighbourhood filter of $`\mu(x)` within $`\mu(x)` plus
the covectors $`\nu` for which some tangent vector $`v` satisfies
$`\nu(\xi) = \tfrac{1}{2} \sigma_x(A_{\xi} v, v)` for every $`\xi \in \mathfrak{g}_x`: the values on
$`\mathfrak{g}_x` are those of the quadratic moment map of the linear symplectic action of
$`\mathfrak{g}_x` on $`T_x M`. -/
theorem map_nhds_eq_nhdsWithin_vadd_isotropyLinearization
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) (x : M) :
    map (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) (𝓝 x) =
      𝓝[(LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) +ᵥ
        {ν : StrongDual ℝ E | ∃ v : TangentSpace I' x,
          ∀ ξ : (InfinitesimalAction.fundamental I G I' M).isotropy x,
            ν (ξ : GroupLieAlgebra I G) =
              SmoothBundleForm.eval₂ σ x (isotropyLinearization I' x ξ v) v / 2}]
        (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  simp_rw [← h.criticalHessian_apply_eq_eval₂_isotropyLinearization hσ.isNondegenerate,
    Subtype.forall]
  exact h.map_nhds_eq_nhdsWithin_vadd_localCone hσ hG x

end Stabilizer

/-! ### Convexity of the image and connectedness of the fibres -/

section Global

variable [CompactSpace G] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- *Convexity of torus moment maps, in the continuous dual.* Let a compact commutative Lie group
{lean}`G` act smoothly on a compact preconnected symplectic manifold $`(M, \sigma)` without
boundary, preserving {lean}`σ`, with moment map {lean}`μ`. Then the image of {lean}`μ`, read in the
continuous dual $`\mathfrak{g}^*`, is convex. -/
theorem convex_range_toContinuousLinearMap
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Convex ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :=
  h.contMDiff_toContinuousLinearMap.continuous.isProperMap
    |>.convex_range_of_isConvexChart (h.exists_isConvexChart hσ hG)

/-- *Torus moment maps are onto subsets of the moment polytope.* Let a compact commutative Lie group
{lean}`G` act smoothly on a compact preconnected symplectic manifold $`(M, \sigma)` without
boundary, preserving {lean}`σ`, with moment map {lean}`μ`. Then {lean}`μ`, read in the continuous
dual $`\mathfrak{g}^*`, maps the preimage of every subset {lean}`F` of the moment polytope
$`\operatorname{conv} \mu(M)` onto {lean}`F`, since the image of {lean}`μ` is convex and so is all
of $`\operatorname{conv} \mu(M)`. -/
theorem image_preimage_of_subset_convexHull
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {F : Set (StrongDual ℝ E)}
    (hF : F ⊆
      convexHull ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E))) :
    (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ''
        ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' F) = F :=
  image_preimage_eq_of_subset <|
    hF.trans (h.convex_range_toContinuousLinearMap hσ hG).convexHull_eq.subset

/-- *Convexity of torus moment maps.* Let a compact commutative Lie group {lean}`G` act smoothly on
a compact preconnected symplectic manifold $`(M, \sigma)` without boundary, preserving {lean}`σ`,
with moment map {lean}`μ`. Then the image of {lean}`μ` is convex. -/
theorem convex_range (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    Convex ℝ (range μ) := by
  have hc := h.convex_range_toContinuousLinearMap hσ hG
  -- Transport back along the linear equivalence `𝔤^* ≃ 𝔤*` of algebraic and continuous duals,
  -- stated for families of functionals on the model space `E` of `𝔤`.
  have key : ∀ ν : M → Module.Dual ℝ E,
      Convex ℝ (range fun x ↦ (LinearMap.toContinuousLinearMap (ν x) : StrongDual ℝ E)) →
        Convex ℝ (range ν) := fun ν hν ↦ by
    simpa [← range_comp, Function.comp_def] using hν.linear_image
      (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm.toLinearMap
  exact key μ hc

/-- *Connectedness of the fibres of torus moment maps, in the continuous dual.* Let a compact
commutative Lie group {lean}`G` act smoothly on a compact preconnected symplectic manifold
$`(M, \sigma)` without boundary, preserving {lean}`σ`, with moment map {lean}`μ`. Then every fibre
of {lean}`μ`, read in the continuous dual $`\mathfrak{g}^*`, is preconnected. -/
theorem isPreconnected_preimage_singleton_toContinuousLinearMap
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (ν : StrongDual ℝ E) :
    IsPreconnected
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' {ν}) :=
  h.contMDiff_toContinuousLinearMap.continuous.isProperMap
    |>.isPreconnected_preimage_singleton_of_isConvexChart (h.exists_isConvexChart hσ hG) ν

/-- *Connectedness of the fibres of torus moment maps.* Let a compact commutative Lie group
{lean}`G` act smoothly on a compact preconnected symplectic manifold $`(M, \sigma)` without
boundary, preserving {lean}`σ`, with moment map {lean}`μ`. Then every fibre of {lean}`μ` is
preconnected, so connected when nonempty. -/
theorem isPreconnected_preimage_singleton
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    IsPreconnected (μ ⁻¹' {ν}) := by
  convert h.isPreconnected_preimage_singleton_toContinuousLinearMap hσ hG
    (LinearMap.toContinuousLinearMap ν) using 1
  ext x
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).injective.eq_iff.symm

/-- *Connectedness of the preimages of connected sets.* Let a compact commutative Lie group
{lean}`G` act smoothly on a compact preconnected symplectic manifold $`(M, \sigma)` without
boundary, preserving {lean}`σ`, with moment map {lean}`μ`. If a connected set
$`s \subseteq \mathfrak{g}^*`, closed or not, lies in the image of {lean}`μ`, read in the continuous
dual $`\mathfrak{g}^*`, then its preimage is connected: {lean}`μ` is a closed map, so its
restriction $`\mu^{-1}(s) \to s` is a quotient map, with the connected fibres of {lean}`μ`. -/
theorem isConnected_preimage
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {s : Set (StrongDual ℝ E)} (hs : IsConnected s)
    (hsμ : s ⊆ range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :
    IsConnected ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' s) := by
  have hf := h.contMDiff_toContinuousLinearMap.continuous
  exact hf.isClosedMap.isConnected_preimage hf
    (fun y _ ↦ h.isPreconnected_preimage_singleton_toContinuousLinearMap hσ hG y) hs hsμ

/-- *Local minima of the components of a torus moment map are global.* Let a compact commutative Lie
group {lean}`G` act smoothly on a compact preconnected symplectic manifold $`(M, \sigma)` without
boundary, preserving {lean}`σ`, with moment map {lean}`μ`. If a component $`\mu^{\xi}` has a local
minimum at {lean}`p`, then it attains its minimum at {lean}`p`. No Morse or genericity condition on
{lean}`ξ` is needed: the convexity charts of {lean}`μ` are convexity charts of $`\mu^{\xi}`. -/
theorem isMinOn_of_isLocalMin_of_commGroup
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {ξ : E} {p : M} (hp : IsLocalMin (fun y ↦ μ y ξ) p) :
    IsMinOn (fun y ↦ μ y ξ) univ p := by
  set f : M → StrongDual ℝ E := fun x ↦ LinearMap.toContinuousLinearMap (μ x)
  set ℓ : StrongDual ℝ E →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ ξ).toLinearMap
  -- `μ^ξ` is `ℓ ∘ f`: `LinearMap.toContinuousLinearMap` does not change values.
  have hcomp : (fun y ↦ μ y ξ) = ℓ ∘ f := rfl
  rw [hcomp] at hp ⊢
  refine IsProperMap.isMinOn_of_isLocalMin_of_isConvexChart
    (ℓ.continuous_of_finiteDimensional.comp
      h.contMDiff_toContinuousLinearMap.continuous).isProperMap (fun x ↦ ?_) hp
  obtain ⟨U, hxU, hU⟩ := h.exists_isConvexChart hσ hG x
  exact ⟨U, hxU, hU.linearMap_comp ℓ⟩

/-- *The Atiyah–Guillemin–Sternberg convexity theorem.* Let a compact connected commutative Lie
group {lean}`G`, a torus, act smoothly on a compact preconnected symplectic manifold $`(M, \sigma)`
without boundary, preserving {lean}`σ`, with moment map {lean}`μ`. Then the image of {lean}`μ` is
the convex hull of the images of the fixed points, $`\mu(M) = \operatorname{conv} \mu(M^G)`. -/
theorem range_eq_convexHull_image_fixedPoints [PreconnectedSpace G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) :
    range μ = convexHull ℝ (μ '' MulAction.fixedPoints G M) := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact (h.range_subset_convexHull_image_fixedPoints hσ.isNondegenerate).antisymm
    (convexHull_min (image_subset_range μ _) (h.convex_range hσ hG))

end Global

/-! ### Moment maps proper into a convex open set -/

section ProperGlobal

variable [CompactSpace G] [T2Space M] [PreconnectedSpace M] {W : Set (StrongDual ℝ E)}

/-- *Convexity of torus moment maps proper into a convex open set.* Let a compact commutative Lie
group {lean}`G` act smoothly on a preconnected symplectic manifold $`(M, \sigma)` without boundary,
not necessarily compact, preserving {lean}`σ`, with moment map {lean}`μ`. If {lean}`μ`, read in the
continuous dual $`\mathfrak{g}^*`, takes values in a convex open set {lean}`W` and is proper as a
map to {lean}`W`, then its image is convex. -/
theorem convex_range_toContinuousLinearMap_of_codRestrict
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hW : IsOpen W) (hWc : Convex ℝ W)
    {hμW : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ W}
    (hμ : IsProperMap (W.codRestrict
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hμW)) :
    Convex ℝ (range fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) :=
  hμ.convex_range_of_codRestrict_of_isConvexChart hW hWc (h.exists_isConvexChart hσ hG)

/-- *Connectedness of the fibres of torus moment maps proper into a convex open set.* Let a compact
commutative Lie group {lean}`G` act smoothly on a preconnected symplectic manifold $`(M, \sigma)`
without boundary, not necessarily compact, preserving {lean}`σ`, with moment map {lean}`μ`. If
{lean}`μ`, read in the continuous dual $`\mathfrak{g}^*`, takes values in a convex open set
{lean}`W` and is proper as a map to {lean}`W`, then every fibre of {lean}`μ` is preconnected, so
connected when nonempty. -/
theorem isPreconnected_preimage_singleton_toContinuousLinearMap_of_codRestrict
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hW : IsOpen W) (hWc : Convex ℝ W)
    {hμW : ∀ y, (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E) ∈ W}
    (hμ : IsProperMap (W.codRestrict
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) hμW))
    (ν : StrongDual ℝ E) :
    IsPreconnected
      ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' {ν}) :=
  hμ.isPreconnected_preimage_singleton_of_codRestrict_of_isConvexChart hW hWc
    (h.exists_isConvexChart hσ hG) ν

end ProperGlobal

/-! ### Restriction to a compact commutative subgroup -/

section Subgroup

open scoped IsMulCommutative

variable {K : Type*} [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K]
  [T2Space K] [MulAction K M] [ContMDiffSMul I I' ∞ K M] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M]
  {ν : M → Module.Dual ℝ (GroupLieAlgebra I K)}

/-- *Convexity for a compact commutative subgroup.* Let a Lie group {lean}`K`, commutative or not,
act smoothly on a compact preconnected symplectic manifold $`(M, \sigma)` without boundary, with
moment map {lean}`ν`. Let {lean}`T` be a compact commutative subgroup of {lean}`K`, for instance a
torus, whose elements preserve {lean}`σ`, and let $`t \subseteq \mathfrak{k}` be its Lie algebra.
Then the restrictions $`(\nu x)|_t` of the values of {lean}`ν` form a convex subset of $`t^*`: the
moment map $`x \mapsto (\nu x)|_t` of the action of {lean}`T` has convex image. -/
theorem convex_range_domRestrict_of_isCompact
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I K I' M) ν) (hσ : σ.IsSymplectic)
    {T : Subgroup K} [IsMulCommutative T] (hT : IsCompact (T : Set K))
    (hTσ : ∀ g ∈ T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {t : Submodule ℝ (GroupLieAlgebra I K)}
    (ht : t = (Lie.lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := K)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) :
    Convex ℝ (range fun x ↦ (ν x).domRestrict t) := by
  subst ht
  -- `T` is a compact commutative Lie group, by the closed-subgroup theorem, acting on `M`.
  set F := (Lie.lieSubalgebraOfSubgroup (I := I) T).toSubmodule
  set d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hT.isClosed
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have : ContMDiffSMul 𝓘(ℝ, F) I' ∞ T M := d.contMDiffSMul
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT
  have hφ : MDifferentiableAt 𝓘(ℝ, F) I T.subtype 1 :=
    (d.contMDiff_subtypeVal 1).mdifferentiableAt (by simp)
  -- The moment map `x ↦ ν x ∘ dι` of `T` has convex image.
  have hc := (h.comp_monoidHom _ hφ fun _ _ ↦ rfl).convex_range hσ fun g ↦ hTσ g g.property
  -- The differential `dι : Lie(T) → 𝔨` of the inclusion is a linear isomorphism onto `t`.
  set L := T.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  have hrange : LinearMap.range L.toLinearMap = F.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := K)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap :=
    d.range_groupLieAlgebraMap_subtype_eq_map
  let Φ := (LinearEquiv.ofInjective L.toLinearMap d.injective_groupLieAlgebraMap_subtype).trans
    (LinearEquiv.ofEq _ _ hrange)
  -- Restricting to `t` is precomposing `ν x ∘ dι` with `Φ⁻¹`.
  have hΦ (x : M) : Φ.symm.dualMap ((ν x).comp L.toLinearMap) = (ν x).domRestrict _ := by
    ext y
    obtain ⟨η, rfl⟩ := Φ.surjective y
    simp only [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
    simp [Φ]
  simpa only [← range_comp, comp_def, LinearEquiv.coe_toLinearMap, hΦ] using
    hc.linear_image Φ.symm.dualMap.toLinearMap

end Subgroup

end SmoothTwoForm.IsMomentMap


end TauCeti
