/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.LocalToGlobal
public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Convexity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import TauCeti.Topology.OpenPartialHomeomorph.Germ
import scripts.DocRoles

set_option doc.verso true

/-!
# Local convexity of the slice model of a torus moment map

Let a torus $`T` with Lie algebra $`\mathfrak{t}` act on a symplectic manifold with moment map
$`\mu`, and let $`x` be a point whose isotropy algebra $`\mathfrak{h} \subseteq \mathfrak{t}` is not
necessarily zero. Choose a complement $`\mathfrak{m}` of $`\mathfrak{h}` in $`\mathfrak{t}`. In the
local normal form of Marle and Guillemin–Sternberg, a neighbourhood of the orbit of $`x` is modelled
on $`T \times_H (\mathfrak{h}^0 \times V)`, where $`\mathfrak{h}^0 \subseteq \mathfrak{t}^*` is the
annihilator of $`\mathfrak{h}` and $`V` is the symplectic slice, a unitary representation of the
stabilizer $`H` with weights $`\beta_k \in \mathfrak{h}^*`. Extending the weights by zero on
$`\mathfrak{m}` gives covectors $`\alpha_k \in \mathfrak{m}^0 \subseteq \mathfrak{t}^*`, and the
moment map reads

$`\mu(\theta, a, z) = \mu(x) + a - \tfrac{1}{2} \sum_k |z_k|^2 \alpha_k`,

with $`\theta` a coordinate along the orbit, on which $`\mu` does not depend,
$`a \in \mathfrak{h}^0`, and the slice coordinates $`z \in \mathbb{C}^{\iota}`. The last term is the
weight model moment map {name}`TauCeti.weightMomentMap` of the weights $`\alpha`. Since
$`\mathfrak{h}^0 \cap \mathfrak{m}^0 = 0`, the subspace $`A = \mathfrak{h}^0` meets the span of the
weights trivially. At a fixed point $`A = 0` and this is the weight model itself; at a point with
trivial isotropy algebra $`A = \mathfrak{t}^*`, the weights vanish and $`\mu` is a submersion.

This file proves that this model, for any subspace $`A` of $`\mathfrak{t}^*` meeting the span of the
weights trivially, has the local convexity properties consumed by the local-to-global principle of
Condevaux–Dazord–Molino and Hilgert–Neeb–Plank ({name}`TauCeti.IsConvexChart`). Write
$`g(a, z) = a + \mu_{\alpha}(z)` on $`A \times \mathbb{C}^{\iota}`, with
$`\mu_{\alpha}` $`=` {forward_lean (ns := TauCeti)}`TauCeti.weightMomentMap α`.

* *Local openness onto the local cone.* $`g` sends every neighbourhood of a point $`(a, z)` onto a
  neighbourhood of $`g(a, z)` within its image $`A + \operatorname{cone}\{-\alpha_k\}`
  ({forward}`TauCeti.image_mem_nhdsWithin_add_range_weightMomentMap`). A continuous linear
  projection $`\pi : \mathfrak{t}^* \to A` vanishing on the span of the weights recovers
  $`a = \pi(g(a, z))`, so near $`g(a, z)` the $`A`-component of a value moves little, and the
  remaining weight component is reached from near $`z` because the weight model is open onto its
  cone ({name}`TauCeti.image_mem_nhdsWithin_range_weightMomentMap`). With an orbit coordinate
  $`\theta` and a translation by $`\nu`, the model
  $`(\theta, a, z) \mapsto \nu + a + \mu_{\alpha}(z)` is likewise open onto the local cone
  $`\nu + A + \operatorname{cone}\{-\alpha_k\}`
  ({forward}`TauCeti.image_mem_nhdsWithin_vadd_add_range_weightMomentMap`).
* *Convexity charts.* For a preconnected open set $`B` of a parameter space, an open convex set
  $`U \subseteq \mathfrak{t}^*` and an invariant ball
  $`R = \{\lVert q\rVert^2 + \lVert p\rVert^2 < r\}` of $`\mathbb{C}^{\iota}`, the product
  $`B \times (A \cap U) \times R` is a convexity chart of
  $`(\theta, a, z) \mapsto \nu + a + \mu_{\alpha}(z)`
  ({forward}`TauCeti.isConvexChart_prod_prod_add_weightMomentMap`). Its image is the convex set
  $`\nu + (U \cap A) + \mu_{\alpha}(R)` ({forward}`TauCeti.convex_image_add_weightMomentMap_prod`),
  and its fibre over $`v` is the product of $`B` with a set which, read in
  $`\mathfrak{t}^* \times \mathbb{C}^{\iota}`, is the image of the preconnected set
  $`R \cap \mu_{\alpha}^{-1}\{s \mid v - \nu - s \in U \cap A\}`
  ({name}`TauCeti.isPreconnected_preimage_weightMomentMap_inter`) under
  $`z \mapsto (v - \nu - \mu_{\alpha}(z), z)`
  ({forward}`TauCeti.isPreconnected_prod_inter_preimage_add_weightMomentMap`).
* *Transport through a chart.* A map $`f` reading as this model in a chart
  $`e : X \to P \times (A \times \mathbb{C}^{\iota})` has, when $`P` is locally connected, a
  convexity chart inside the source of $`e` around every point of the source on the zero section
  $`z = 0`, that is, on the orbit
  ({forward}`TauCeti.exists_isConvexChart_of_eqOn_add_weightMomentMap`), and the germ of the image
  of $`f` at every point of the source is that of the local cone
  $`\nu + A + \operatorname{cone}\{-\alpha_k\}`
  ({forward}`TauCeti.map_nhds_eq_nhdsWithin_vadd_add_range_weightMomentMap`). At a point $`x` of the
  zero section this is the cone $`\mu(x) + A + \operatorname{cone}\{-\alpha_k\}` with vertex
  $`\mu(x)` ({forward}`TauCeti.map_nhds_eq_nhdsWithin_apply_vadd_add_range_weightMomentMap`), the
  local cone of Hilgert, Neeb and Plank.
* *Charts from a linear model of the derivative.* Such a chart need not be given in advance. If
  $`\psi : X \to \mathbb{C}^{\iota}` is a chart at $`x` in which $`(f - f(x)) \circ i` is the weight
  model moment map $`\mu_{\beta}`, for an injective $`i : \mathfrak{h} \to \mathfrak{t}`, and the
  derivative $`D` of $`f \circ \psi^{-1}` at $`0` is onto the annihilator of the image of $`i` and
  vanishes on the vectors whose coordinates of weight zero vanish, then the inverse function theorem
  completes the coordinates $`(a, z_{\beta_k \ne 0})` to a chart reading $`f` as the slice model,
  with $`A` the annihilator of the image of $`i`; so $`x` lies in a convexity chart of $`f`
  ({forward}`TauCeti.exists_isConvexChart_of_comp_eq_weightMomentMap`), and the germ of the image of
  $`f` at $`f(x)` is the local cone
  $`f(x) + \{\nu \mid \nu \circ i \in \operatorname{cone}\{-\beta_k\}\}`
  ({forward}`TauCeti.map_nhds_eq_nhdsWithin_of_comp_eq_weightMomentMap`). Reading the weights
  $`\beta_k \circ r` of the slice model through a left inverse $`r` of $`i`, this is
  $`f(x) + A + \operatorname{cone}\{-\beta_k \circ r\}`
  ({forward}`TauCeti.coe_ker_precomp_add_range_weightMomentMap`). Here $`a` is read through
  {name}`ContinuousLinearMap.kerPrecompEquivOfLeftInverse`, and the coordinates $`z_k`, $`k \in s`,
  are {name}`TauCeti.finsetCoord` of $`s`, in which $`\mu_{\beta}` composed with a linear map is
  again a weight model moment map when $`\beta_k = 0` off $`s`
  ({forward}`TauCeti.weightMomentMap_comp_eq`). The vectors supported in a set $`s` of coordinates
  form the subspace {forward_lean}`TauCeti.coordSubmodule s`, a complement of the one for the
  complement of $`s` ({forward}`TauCeti.isCompl_coordSubmodule`) and symplectically orthogonal to it
  ({forward}`TauCeti.stdSymplecticForm_eq_zero_of_mem_coordSubmodule`). On the vectors whose
  coordinates of positive weight $`\alpha_k(\eta)` vanish, $`\mu_{\alpha}(\cdot)(\eta)` is
  nonnegative, with zeros the vectors supported on the weights $`\alpha_k(\eta) = 0`
  ({forward}`TauCeti.weightMomentMap_nonneg_and_eq_zero_iff`).

The disjointness of $`A` from the span of the weights is what makes the $`A`-component of a value
well defined; it holds in the slice model since
$`\mathfrak{h}^0 \cap \mathfrak{m}^0 = (\mathfrak{h} + \mathfrak{m})^0 = 0`. Constructing such
charts on a Hamiltonian torus manifold is the local normal form near an orbit; these statements are
its convexity input, as {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Chart`
is for the weight normal form at a fixed point.

## Main results

* {forward}`TauCeti.image_mem_nhdsWithin_add_range_weightMomentMap`:
  $`(a, z) \mapsto a + \mu_{\alpha}(z)` is open onto its image.
* {forward}`TauCeti.image_mem_nhdsWithin_vadd_add_range_weightMomentMap`: so is
  $`(\theta, a, z) \mapsto \nu + a + \mu_{\alpha}(z)`, onto the local cone.
* {forward}`TauCeti.convex_image_add_weightMomentMap_prod`,
  {forward}`TauCeti.isPreconnected_prod_inter_preimage_add_weightMomentMap`: its images of the
  products of convex sets with invariant balls are convex, and its fibres in them are preconnected.
* {forward}`TauCeti.isConvexChart_prod_prod_add_weightMomentMap`: products of preconnected open
  sets, the intersections of $`A` with open convex sets and invariant balls are convexity charts of
  the slice model.
* {forward}`TauCeti.exists_isConvexChart_of_eqOn_add_weightMomentMap`: a map reading as the slice
  model in a chart has convexity charts at the points of the zero section.
* {forward}`TauCeti.map_nhds_eq_nhdsWithin_vadd_add_range_weightMomentMap`,
  {forward}`TauCeti.map_nhds_eq_nhdsWithin_apply_vadd_add_range_weightMomentMap`: the germ of its
  image is the germ of the local cone, which at a point of the zero section has its vertex there.
* {forward}`TauCeti.range_prod_finsetCoord_eq_top`: the derivative of slice coordinates
  $`(Q \circ D, (z_k)_{k \in s})` is onto when $`Q` maps the annihilator of the image of $`i` onto
  its target, and $`D` is onto that annihilator and does not see the coordinates in $`s`.
* {forward}`TauCeti.exists_isConvexChart_of_comp_eq_weightMomentMap`: a map reading as the weight
  model along an injective $`i : \mathfrak{h} \to \mathfrak{t}`, with derivative onto the
  annihilator of the image of $`i`, has a convexity chart at the base point.
* {forward}`TauCeti.map_nhds_eq_nhdsWithin_of_comp_eq_weightMomentMap`: the germ of its image there
  is the local cone $`f(x) + \{\nu \mid \nu \circ i \in \operatorname{cone}\{-\beta_k\}\}`.
* {forward}`TauCeti.coe_ker_precomp_add_range_weightMomentMap`: for a left inverse $`r` of $`i`,
  this cone is the annihilator of the image of $`i` plus the cone of the $`-\beta_k \circ r`; more
  generally, the annihilator of the image of $`i` plus the cone of any weights
  $`-\alpha_k \in \mathfrak{t}^*` is the set of $`\nu` with $`\nu \circ i` in the cone of the
  $`-\alpha_k \circ i` ({forward}`TauCeti.coe_ker_precomp_add_range_weightMomentMap_comp`).
* {forward}`TauCeti.range_weightMomentMap_of_forall_notMem_eq_zero`: dropping zero weights does not
  change the moment image, and {forward}`TauCeti.stdSymplecticForm_extendFinsetCoord`: the extension
  by zero of the coordinates in $`s` is symplectic.

## References

* J. Hilgert, K.-H. Neeb and W. Plank, _Symplectic convexity theorems and coadjoint orbits_,
  Compositio Math. 94 (1994), 129–180, Theorem 4.1 (the local cones of a moment map, from the
  local normal form near an orbit) and Theorem 3.10 (the local-to-global principle).
* V. Guillemin and S. Sternberg, _A normal form for the moment map_, in *Differential Geometric
  Methods in Mathematical Physics* (Jerusalem, 1982), Math. Phys. Stud. 6, Reidel, 1984,
  161–175.
* C.-M. Marle, _Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique_,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985), 227–251.
-/

public section

open Filter Function Metric Set Topology
open scoped Pointwise

namespace TauCeti

variable {ι : Type*} [Fintype ι] {𝔱 : Type*} [NormedAddCommGroup 𝔱] [NormedSpace ℝ 𝔱]

variable {A : Submodule ℝ (StrongDual ℝ 𝔱)} {α : ι → StrongDual ℝ 𝔱}

/-- *The image of a slice chart is convex.* For a convex set $`U \subseteq \mathfrak{t}^*` and every
{lean}`r`, the map $`(a, z) \mapsto a + \mu_{\alpha}(z)` sends the product of $`A \cap U` with the
ball $`\lVert q\rVert^2 + \lVert p\rVert^2 < r` onto the convex set
$`(U \cap A) + \mu_{\alpha}(\{\lVert q\rVert^2 + \lVert p\rVert^2 < r\})`. -/
theorem convex_image_add_weightMomentMap_prod {U : Set (StrongDual ℝ 𝔱)} (hU : Convex ℝ U)
    (r : ℝ) :
    Convex ℝ ((fun y : A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
        (y.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2) ''
      ((((↑) : A → StrongDual ℝ 𝔱) ⁻¹' U) ×ˢ {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < r})) := by
  have h : (fun y : A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
        (y.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2) ''
      ((((↑) : A → StrongDual ℝ 𝔱) ⁻¹' U) ×ˢ {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < r}) =
      (U ∩ A) + weightMomentMap α '' {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < r} := by
    ext v
    simp only [mem_image, mem_prod, mem_preimage, Set.mem_add, mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨a, x⟩, ⟨haU, hx⟩, rfl⟩
      exact ⟨a, ⟨haU, a.property⟩, _, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨haU, ha⟩, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(⟨a, ha⟩, x), ⟨haU, hx⟩, rfl⟩
  rw [h]
  exact (hU.inter A.convex).add (convex_image_weightMomentMap_setOf_lt α r)

/-- *The fibres of a slice chart are preconnected.* For a convex set $`U \subseteq \mathfrak{t}^*`,
every {lean}`r` and every {lean}`v`, the points $`(a, z)` with $`a \in A \cap U` and
$`\lVert q\rVert^2 + \lVert p\rVert^2 < r` at which $`a + \mu_{\alpha}(z) = v` form a preconnected
set: in $`\mathfrak{t}^* \times \mathbb{C}^{\iota}` it is the image under
$`z \mapsto (v - \mu_{\alpha}(z), z)` of the preconnected set of points of the ball at which
$`v - \mu_{\alpha}(z)` lies in the convex set $`U \cap A`. -/
theorem isPreconnected_prod_inter_preimage_add_weightMomentMap {U : Set (StrongDual ℝ 𝔱)}
    (hU : Convex ℝ U) (r : ℝ) (v : StrongDual ℝ 𝔱) :
    IsPreconnected (((((↑) : A → StrongDual ℝ 𝔱) ⁻¹' U) ×ˢ {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < r}) ∩
      (fun y : A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
        (y.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2) ⁻¹' {v}) := by
  set T := (v - ·) ⁻¹' (U ∩ (A : Set (StrongDual ℝ 𝔱)))
  have hT : Convex ℝ T :=
    (hU.inter A.convex).affine_preimage (AffineMap.const ℝ _ v - AffineMap.id ℝ _)
  -- Read the fibre in `𝔱* × ℂ^ι`, where its `𝔱*`-component is `v - μ_α(z)`.
  have hι : IsInducing (Prod.map ((↑) : A → StrongDual ℝ 𝔱)
      (id : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :=
    IsInducing.subtypeVal.prodMap IsInducing.id
  rw [← hι.isPreconnected_image]
  convert (isPreconnected_preimage_weightMomentMap_inter α hT r).image
    (fun x ↦ (v - weightMomentMap α x, x)) (by fun_prop) using 1
  ext ⟨s, x⟩
  simp only [mem_image, mem_inter_iff, mem_prod, mem_preimage, mem_singleton_iff, Prod.mk.injEq, T,
    SetLike.mem_coe]
  constructor
  · rintro ⟨⟨a, x⟩, ⟨⟨ha, hx⟩, hv⟩, rfl, rfl⟩
    have hax : v - weightMomentMap α x = a := by rw [← hv, add_sub_cancel_right]
    exact ⟨x, ⟨⟨by rwa [hax], by rw [hax]; exact a.property⟩, hx⟩, hax, rfl⟩
  · rintro ⟨x, ⟨⟨hxU, hxA⟩, hx⟩, rfl, rfl⟩
    exact ⟨(⟨_, hxA⟩, x), ⟨⟨hxU, hx⟩, sub_add_cancel _ _⟩, rfl⟩

/-! ### Coordinates on a set of planes -/

section Coordinates

variable (s : Finset ι)

/-- The coordinates $`z_k`, $`k \in s`, of
$`\mathbb{C}^{\iota} = \mathbb{R}^{\iota} \times \mathbb{R}^{\iota}`. -/
noncomputable def finsetCoord :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℝ s × EuclideanSpace ℝ s :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (WithLp.toLp 2 fun k ↦ v.1 k.val, WithLp.toLp 2 fun k ↦ v.2 k.val)
      map_add' := fun v w ↦ by ext <;> simp
      map_smul' := fun c v ↦ by ext <;> simp }

/-- The $`q`-coordinates of {lean}`TauCeti.finsetCoord s v` are those of {lean}`v` indexed by
{lean}`s`. -/
@[simp]
theorem finsetCoord_apply_fst (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : s) :
    (finsetCoord s v).1 k = v.1 k.val :=
  (rfl)

/-- The $`p`-coordinates of {lean}`TauCeti.finsetCoord s v` are those of {lean}`v` indexed by
{lean}`s`. -/
@[simp]
theorem finsetCoord_apply_snd (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) (k : s) :
    (finsetCoord s v).2 k = v.2 k.val :=
  (rfl)

/-- The extension by zero of a vector given in the coordinates $`z_k`, $`k \in s`. -/
def extendFinsetCoord [DecidableEq ι] (z : EuclideanSpace ℝ s × EuclideanSpace ℝ s) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (WithLp.toLp 2 fun k ↦ if h : k ∈ s then z.1 ⟨k, h⟩ else 0,
    WithLp.toLp 2 fun k ↦ if h : k ∈ s then z.2 ⟨k, h⟩ else 0)

omit [Fintype ι] in
/-- The $`q`-coordinates of {lean}`TauCeti.extendFinsetCoord s z` are those of {lean}`z` on
{lean}`s` and vanish outside {lean}`s`. -/
@[simp]
theorem extendFinsetCoord_apply_fst [DecidableEq ι]
    (z : EuclideanSpace ℝ s × EuclideanSpace ℝ s) (k : ι) :
    (extendFinsetCoord s z).1 k = if h : k ∈ s then z.1 ⟨k, h⟩ else 0 :=
  (rfl)

omit [Fintype ι] in
/-- The $`p`-coordinates of {lean}`TauCeti.extendFinsetCoord s z` are those of {lean}`z` on
{lean}`s` and vanish outside {lean}`s`. -/
@[simp]
theorem extendFinsetCoord_apply_snd [DecidableEq ι]
    (z : EuclideanSpace ℝ s × EuclideanSpace ℝ s) (k : ι) :
    (extendFinsetCoord s z).2 k = if h : k ∈ s then z.2 ⟨k, h⟩ else 0 :=
  (rfl)

/-- Reading the extension by zero in the coordinates indexed by {lean}`s` recovers the vector. -/
@[simp]
theorem finsetCoord_extendFinsetCoord [DecidableEq ι]
    (z : EuclideanSpace ℝ s × EuclideanSpace ℝ s) :
    finsetCoord s (extendFinsetCoord s z) = z := by
  ext k <;> simp [k.property]

omit [Fintype ι] in
/-- The extension by zero vanishes at the coordinates outside {lean}`s`. -/
theorem extendFinsetCoord_apply_of_notMem [DecidableEq ι]
    (z : EuclideanSpace ℝ s × EuclideanSpace ℝ s) {k : ι} (hk : k ∉ s) :
    (extendFinsetCoord s z).1 k = 0 ∧ (extendFinsetCoord s z).2 k = 0 := by
  simp [hk]

/-- *The extension by zero is symplectic*: it pulls the standard symplectic form of
$`\mathbb{C}^{\iota}` back to that of $`\mathbb{C}^s`. -/
theorem stdSymplecticForm_extendFinsetCoord [DecidableEq ι]
    (z w : EuclideanSpace ℝ s × EuclideanSpace ℝ s) :
    stdSymplecticForm (extendFinsetCoord s z) (extendFinsetCoord s w) = stdSymplecticForm z w := by
  have key (f g : EuclideanSpace ℝ s) :
      ∑ k : ι, (if h : k ∈ s then f ⟨k, h⟩ else 0) * (if h : k ∈ s then g ⟨k, h⟩ else 0) =
        ∑ k : s, f k * g k := by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by simp [hk],
      ← Finset.sum_coe_sort s]
    simp
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    extendFinsetCoord_apply_fst, extendFinsetCoord_apply_snd, key]

/-- The weight model moment map only sees the coordinates of nonzero weight: if $`\beta_k = 0` for
$`k \notin s`, then $`\mu_{\beta}` composed with a continuous linear map {lean}`r` is the weight
model moment map of the weights $`\beta_k \circ r`, $`k \in s`, read in the coordinates $`z_k`,
$`k \in s`. -/
theorem weightMomentMap_comp_eq {𝔥 : Type*} [NormedAddCommGroup 𝔥] [NormedSpace ℝ 𝔥]
    {β : ι → StrongDual ℝ 𝔥} (hs : ∀ k ∉ s, β k = 0) (r : 𝔱 →L[ℝ] 𝔥)
    (v : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (weightMomentMap β v).comp r =
      weightMomentMap (fun k : s ↦ (β k).comp r) (finsetCoord s v) := by
  ext ξ
  simp only [ContinuousLinearMap.comp_apply, weightMomentMap_apply, finsetCoord_apply_fst,
    finsetCoord_apply_snd]
  rw [Finset.sum_coe_sort s fun k ↦ (β k) (r ξ) * (v.1 k ^ 2 + v.2 k ^ 2),
    Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ by simp [hs k hk]]

/-- *Dropping the zero weights.* If $`\beta_k = 0` for $`k \notin s`, the weight model of the
weights $`\beta_k`, $`k \in s`, has the same moment image as the weight model of all the $`\beta_k`.
-/
theorem range_weightMomentMap_of_forall_notMem_eq_zero {β : ι → StrongDual ℝ 𝔱}
    (hs : ∀ k ∉ s, β k = 0) :
    range (weightMomentMap fun k : s ↦ β k) = range (weightMomentMap β) := by
  classical
  have h (v) : weightMomentMap β v = weightMomentMap (fun k : s ↦ β k) (finsetCoord s v) := by
    simpa using weightMomentMap_comp_eq s hs (ContinuousLinearMap.id ℝ 𝔱) v
  ext ν
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨extendFinsetCoord s z, by rw [h, finsetCoord_extendFinsetCoord, hz]⟩,
    fun ⟨v, hv⟩ ↦ ⟨finsetCoord s v, by rw [← h, hv]⟩⟩

end Coordinates

/-! ### Coordinate subspaces -/

section CoordSubmodule

omit [Fintype ι] in
/-- The coordinate subspace $`\mathbb{C}^s` of
$`\mathbb{C}^{\iota} = \mathbb{R}^{\iota} \times \mathbb{R}^{\iota}`: the vectors whose coordinates
$`z_k = (q_k, p_k)` vanish outside {lean}`s`. -/
def coordSubmodule (s : Set ι) : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  carrier := {c | ∀ k ∉ s, c.1 k = 0 ∧ c.2 k = 0}
  add_mem' ha hb k hk := by simp [(ha k hk).1, (hb k hk).1, (ha k hk).2, (hb k hk).2]
  zero_mem' k _ := by simp
  smul_mem' a c hc k hk := by simp [(hc k hk).1, (hc k hk).2]

omit [Fintype ι] in
@[simp]
theorem mem_coordSubmodule {s : Set ι} {c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    c ∈ coordSubmodule s ↔ ∀ k ∉ s, c.1 k = 0 ∧ c.2 k = 0 :=
  Iff.rfl

omit [Fintype ι] in
/-- *Complementary coordinate subspaces.* $`\mathbb{C}^{\iota}` is the direct sum of the vectors
supported in {lean}`s` and the vectors supported in its complement. -/
theorem isCompl_coordSubmodule (s : Set ι) : IsCompl (coordSubmodule s) (coordSubmodule sᶜ) := by
  classical
  refine ⟨Submodule.disjoint_def.2 fun c hs hsc ↦ ?_, codisjoint_iff_le_sup.2 fun v _ ↦ ?_⟩
  · rw [mem_coordSubmodule] at hs hsc
    refine Prod.ext (PiLp.ext fun k ↦ ?_) (PiLp.ext fun k ↦ ?_) <;> by_cases hk : k ∈ s
    · exact (hsc k (by simpa using hk)).1
    · exact (hs k hk).1
    · exact (hsc k (by simpa using hk)).2
    · exact (hs k hk).2
  · -- Split `v` into its coordinates in `s` and the rest.
    let c : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
      (WithLp.toLp 2 fun k ↦ if k ∈ s then v.1 k else 0,
        WithLp.toLp 2 fun k ↦ if k ∈ s then v.2 k else 0)
    refine Submodule.mem_sup.2 ⟨c, mem_coordSubmodule.2 fun k hk ↦ by simp [c, hk], v - c,
      mem_coordSubmodule.2 fun k hk ↦ by simp [c, show k ∈ s by simpa using hk],
      add_sub_cancel _ _⟩

/-- *Vectors with disjoint supports are symplectically orthogonal.* A vector of
$`\mathbb{C}^{\iota}` supported in {lean}`s` and one supported in the complement of {lean}`s` pair
to zero under the standard symplectic form. -/
theorem stdSymplecticForm_eq_zero_of_mem_coordSubmodule {s : Set ι}
    {u w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hu : u ∈ coordSubmodule s)
    (hw : w ∈ coordSubmodule sᶜ) : stdSymplecticForm u w = 0 := by
  rw [mem_coordSubmodule] at hu hw
  simp only [stdSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  -- Each coordinate plane pairs to zero: the coordinates of `u` or those of `w` vanish.
  rw [Finset.sum_eq_zero fun k _ ↦ ?_, Finset.sum_eq_zero fun k _ ↦ ?_, sub_zero] <;>
    by_cases hk : k ∈ s
  all_goals first
    | simp [(hw k (by simpa using hk)).1, (hw k (by simpa using hk)).2]
    | simp [(hu k hk).1, (hu k hk).2]

/-- *Zeros of the weight model moment map along a vector of weight one.* If $`\eta \in \mathfrak{t}`
has $`\alpha_k(\eta) = 1` for every nonzero weight $`\alpha_k`, then a point {lean}`w` of
$`\mathbb{C}^{\iota}` with $`\mu_{\alpha}(w)(\eta) = 0` has no coordinates of nonzero weight. -/
theorem mem_coordSubmodule_of_weightMomentMap_apply_eq_zero {η : 𝔱}
    (hη : ∀ k, α k ≠ 0 → α k η = 1) {w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hw : weightMomentMap α w η = 0) : w ∈ coordSubmodule {k | α k ≠ 0}ᶜ := by
  refine mem_coordSubmodule.2 fun k hk ↦ ?_
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hk
  rw [weightMomentMap_apply] at hw
  have hnn (i : ι) : 0 ≤ α i η * (w.1 i ^ 2 + w.2 i ^ 2) := by
    by_cases hi : α i = 0
    · simp [hi]
    · rw [hη i hi, one_mul]
      positivity
  have hsum : ∑ i, α i η * (w.1 i ^ 2 + w.2 i ^ 2) = 0 := by linarith
  have hk' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).1 hsum k (Finset.mem_univ k)
  rw [hη k hk, one_mul] at hk'
  constructor <;> nlinarith [sq_nonneg (w.1 k), sq_nonneg (w.2 k)]

/-- *The weight model moment map off the positive weights.* At a point {lean}`z` of
$`\mathbb{C}^{\iota}` whose coordinates of positive weight $`\alpha_k(\eta) > 0` vanish, the
component $`\mu_{\alpha}(z)(\eta)` is nonnegative, and it vanishes exactly when the coordinates of
{lean}`z` of nonzero weight $`\alpha_k(\eta) \ne 0` vanish too. -/
theorem weightMomentMap_nonneg_and_eq_zero_iff {η : 𝔱}
    {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hz : z ∈ coordSubmodule {k | ¬0 < α k η}) :
    0 ≤ weightMomentMap α z η ∧
      (weightMomentMap α z η = 0 ↔ z ∈ coordSubmodule {k | α k η = 0}) := by
  rw [mem_coordSubmodule] at hz
  -- Every term `-αₖ(η) (qₖ² + pₖ²)` of `2 μ_α(z)(η)` is nonnegative.
  have hterm (k : ι) : 0 ≤ -(α k η * (z.1 k ^ 2 + z.2 k ^ 2)) := by
    by_cases hk : 0 < α k η
    · simp [(hz k (by simpa using hk)).1, (hz k (by simpa using hk)).2]
    · exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) (by positivity))
  have hw : weightMomentMap α z η = (1 / 2) * ∑ k, -(α k η * (z.1 k ^ 2 + z.2 k ^ 2)) := by
    rw [weightMomentMap_apply, Finset.sum_neg_distrib]
    ring
  refine ⟨hw ▸ mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ hterm k), ?_⟩
  rw [hw, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm k, mem_coordSubmodule]
  refine forall_congr' fun k ↦ ?_
  simp only [Finset.mem_univ, true_implies, neg_eq_zero, mul_eq_zero, mem_ofPred_eq]
  constructor
  · rintro (hk | hk) hk'
    · exact absurd hk hk'
    · exact ⟨by nlinarith [sq_nonneg (z.1 k), sq_nonneg (z.2 k)],
        by nlinarith [sq_nonneg (z.1 k), sq_nonneg (z.2 k)]⟩
  · intro hk
    by_cases hk' : α k η = 0
    · exact Or.inl hk'
    · simp [(hk hk').1, (hk hk').2]

end CoordSubmodule

variable [FiniteDimensional ℝ 𝔱]

/-- A subspace {lean}`A` of $`\mathfrak{t}^*` meeting the span of the weights trivially is the range
of a continuous linear projection of $`\mathfrak{t}^*` vanishing on that span. -/
private theorem exists_projection (hA : Disjoint A (Submodule.span ℝ (range α))) :
    ∃ π : StrongDual ℝ 𝔱 →L[ℝ] A, (∀ a : A, π a = a) ∧
      ∀ x, π (weightMomentMap α x) = 0 := by
  -- Enlarge the span of the weights to a complement of `A`.
  obtain ⟨C, hsC, hC⟩ := hA.symm.exists_isCompl
  have h : IsCompl A C := hC.symm
  exact ⟨⟨A.projectionOnto C h,
      continuous_induced_rng.2 (A.projection C h).continuous_of_finiteDimensional⟩,
    Submodule.projectionOnto_apply_left h,
    fun x ↦ (Submodule.projectionOnto_apply_eq_zero_iff h).2 (hsC (weightMomentMap_mem_span α x))⟩

/-- *The slice model is open onto its image.* If {lean}`A` meets the span of the weights trivially,
the map $`(a, z) \mapsto a + \mu_{\alpha}(z)` on $`A \times \mathbb{C}^{\iota}` sends every
neighbourhood of a point {lean}`y` onto a neighbourhood of its value at {lean}`y` within its image
$`A + \operatorname{cone}\{-\alpha_k\}`. -/
theorem image_mem_nhdsWithin_add_range_weightMomentMap
    (hA : Disjoint A (Submodule.span ℝ (range α)))
    (y : A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    {N : Set (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))} (hN : N ∈ 𝓝 y) :
    (fun y : A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
        (y.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2) '' N ∈
      𝓝[(A : Set (StrongDual ℝ 𝔱)) + range (weightMomentMap α)]
        ((y.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2) := by
  obtain ⟨π, hπA, hπw⟩ := exists_projection hA
  obtain ⟨u, hu, n, hn, hun⟩ := mem_nhds_prod_iff.1 hN
  set v₀ := (y.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2
  have hπv (a : A) (x) : π ((a : StrongDual ℝ 𝔱) + weightMomentMap α x) = a := by
    rw [map_add, hπA, hπw, add_zero]
  -- Near `v₀`, the `A`-component `π v` of a value `v` is near `y.1`, and on the image the rest
  -- `v - π v` is a value of the weight model near `μ_α(y.2)`.
  have h₁ : Tendsto π (𝓝[(A : Set (StrongDual ℝ 𝔱)) + range (weightMomentMap α)] v₀)
      (𝓝 y.1) := by
    rw [← hπv y.1 y.2]
    exact π.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun v ↦ v - (π v : StrongDual ℝ 𝔱))
      (𝓝[(A : Set (StrongDual ℝ 𝔱)) + range (weightMomentMap α)] v₀)
      (𝓝[range (weightMomentMap α)] (weightMomentMap α y.2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono ?_⟩
    · have hc : Continuous fun v ↦ v - (π v : StrongDual ℝ 𝔱) := by fun_prop
      have h := hc.continuousAt (x := v₀)
      rw [ContinuousAt, hπv, add_sub_cancel_left] at h
      exact h.mono_left nhdsWithin_le_nhds
    · rintro _ ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      rw [hπv ⟨a, ha⟩ x, add_sub_cancel_left]
  filter_upwards [h₁ hu, h₂ (image_mem_nhdsWithin_range_weightMomentMap α y.2 hn)]
    with v hv₁ hv₂
  obtain ⟨x, hx, hxv⟩ := hv₂
  refine ⟨(π v, x), hun ⟨hv₁, hx⟩, ?_⟩
  dsimp only at hxv ⊢
  rw [hxv, add_sub_cancel]

/-- *The slice model with a parameter is open onto the local cone.* If {lean}`A` meets the span of
the weights trivially, the map $`(\theta, a, z) \mapsto \nu + a + \mu_{\alpha}(z)` on
$`P \times A \times \mathbb{C}^{\iota}` sends every neighbourhood of a point {lean}`y` onto a
neighbourhood of its value at {lean}`y` within the local cone
$`\nu + A + \operatorname{cone}\{-\alpha_k\}`. -/
theorem image_mem_nhdsWithin_vadd_add_range_weightMomentMap {P : Type*} [TopologicalSpace P]
    (hA : Disjoint A (Submodule.span ℝ (range α))) (ν : StrongDual ℝ 𝔱)
    (y : P × (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))
    {N : Set (P × (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))} (hN : N ∈ 𝓝 y) :
    (fun y : P × (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ↦
        ν + ((y.2.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2.2)) '' N ∈
      𝓝[ν +ᵥ ((A : Set (StrongDual ℝ 𝔱)) + range (weightMomentMap α))]
        (ν + ((y.2.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2.2)) := by
  -- The slice of `N` through `y` is a neighbourhood of `y.2`, and translation by `ν` is an
  -- embedding.
  have hN' : (fun x ↦ (y.1, x)) ⁻¹' N ∈ 𝓝 y.2 :=
    (Continuous.prodMk_right y.1).continuousAt.preimage_mem_nhds hN
  have h := image_mem_map (m := Homeomorph.addLeft ν)
    (image_mem_nhdsWithin_add_range_weightMomentMap hA y.2 hN')
  rw [(Homeomorph.addLeft ν).isEmbedding.map_nhdsWithin_eq, Homeomorph.coe_addLeft] at h
  rw [← image_vadd]
  refine mem_of_superset h ?_
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨(y.1, x), hx, rfl⟩

/-- *Convexity charts of the slice model.* Let {lean}`A` be a subspace of $`\mathfrak{t}^*` meeting
the span of the weights $`\alpha_k` trivially. For a preconnected open set {lean}`B` of a
topological space {lean}`P`, an open convex set $`U \subseteq \mathfrak{t}^*` and every {lean}`r`,
the product of {lean}`B`, $`A \cap U` and the ball $`\lVert q\rVert^2 + \lVert p\rVert^2 < r` is a
convexity chart of $`(\theta, a, z) \mapsto \nu + a - \tfrac{1}{2} \sum_k |z_k|^2 \alpha_k`. -/
theorem isConvexChart_prod_prod_add_weightMomentMap {P : Type*} [TopologicalSpace P]
    (hA : Disjoint A (Submodule.span ℝ (range α))) (ν : StrongDual ℝ 𝔱) {B : Set P}
    (hBo : IsOpen B) (hB : IsPreconnected B) {U : Set (StrongDual ℝ 𝔱)} (hUo : IsOpen U)
    (hU : Convex ℝ U) (r : ℝ) :
    IsConvexChart
      (fun y : P × (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ↦
        ν + ((y.2.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2.2))
      (B ×ˢ ((((↑) : A → StrongDual ℝ 𝔱) ⁻¹' U) ×ˢ {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 < r})) := by
  set g := fun y : A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
    (y.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2
  refine ⟨hBo.prod ((hUo.preimage continuous_subtypeVal).prod
    (isOpen_lt (by fun_prop) continuous_const)), ?_, fun W _ hWo y hy ↦ ?_, fun v ↦ ?_⟩
  · -- The model ignores the parameter in `P`: the image is a translate of a convex set, or empty.
    rw [show (fun y ↦ ν + g y.2) = (ν + ·) ∘ g ∘ Prod.snd from rfl, image_comp, image_comp]
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · simp only [hBe, empty_prod, image_empty]
      exact convex_empty
    · rw [snd_image_prod hBne]
      exact (convex_image_add_weightMomentMap_prod hU r).translate ν
  · refine nhdsWithin_mono _ ?_
      (image_mem_nhdsWithin_vadd_add_range_weightMomentMap hA ν y (hWo.mem_nhds hy))
    rintro _ ⟨w, -, rfl⟩
    exact vadd_mem_vadd_set ⟨_, w.2.1.property, _, mem_range_self _, rfl⟩
  · -- The fibre of `v` is the product of `B` with the fibre of `v - ν` in the slice chart.
    convert hB.prod (isPreconnected_prod_inter_preimage_add_weightMomentMap (A := A) (α := α) hU r
      (v - ν))
      using 1
    ext ⟨p, y⟩
    simp only [mem_inter_iff, mem_prod, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hp, hy⟩, hv⟩
      exact ⟨hp, hy, by rw [← hv, add_sub_cancel_left]⟩
    · rintro ⟨hp, hy, hv⟩
      exact ⟨⟨hp, hy⟩, by rw [hv, add_sub_cancel]⟩

variable {X P : Type*} [TopologicalSpace X]

/-- *Convexity charts of a map reading as the slice model.* Let {lean}`A` be a subspace of
$`\mathfrak{t}^*` meeting the span of the weights $`\alpha_k` trivially. If, in a chart
$`e : X \to P \times (A \times \mathbb{C}^{\iota})`, a map {lean}`f` reads
$`(\theta, a, z) \mapsto \nu + a - \tfrac{1}{2} \sum_k |z_k|^2 \alpha_k` with {lean}`P` locally
connected, then every point of the source of {lean}`e` sent to the zero section $`z = 0` lies in a
convexity chart of {lean}`f` contained in the source of {lean}`e`. -/
theorem exists_isConvexChart_of_eqOn_add_weightMomentMap [TopologicalSpace P]
    [LocallyConnectedSpace P]
    {e : OpenPartialHomeomorph X (P × (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))}
    {f : X → StrongDual ℝ 𝔱} {ν : StrongDual ℝ 𝔱} (hA : Disjoint A (Submodule.span ℝ (range α)))
    (hf : EqOn f ((fun y ↦ ν + ((y.2.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2.2)) ∘ e)
      e.source) {x : X} (hx : x ∈ e.source) (hx0 : (e x).2.2 = 0) :
    ∃ U ⊆ e.source, x ∈ U ∧ IsConvexChart f U := by
  -- A product of a connected open set of `P`, a ball of `A` and a ball `‖q‖² + ‖p‖² < ε²` inside
  -- the target of `e`.
  have hex : e x = ((e x).1, ((e x).2.1, 0)) := Prod.ext rfl (Prod.ext rfl hx0)
  have ht : e.target ∈ 𝓝 ((e x).1, ((e x).2.1, (0 : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) := by
    rw [← hex]
    exact e.open_target.mem_nhds (e.map_source hx)
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.1 ht
  obtain ⟨a, ha, w', hw', haw⟩ := mem_nhds_prod_iff.1 hw
  obtain ⟨B, ⟨hBo, hxB, hB⟩, hBu⟩ :=
    (LocallyConnectedSpace.open_connected_basis _).mem_iff.1 hu
  obtain ⟨η, hη, hηa⟩ := Metric.mem_nhds_iff.1 ha
  obtain ⟨ε, hε, hεw⟩ := Metric.mem_nhds_iff.1 hw'
  have hRw : {y : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι | ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2} ⊆ w' :=
    fun y hy ↦ by
      refine hεw ?_
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      constructor <;> refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_ <;>
        nlinarith [hy.out, sq_nonneg ‖y.1‖, sq_nonneg ‖y.2‖]
  set D : Set (P × (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))) := B ×ˢ
    ((((↑) : A → StrongDual ℝ 𝔱) ⁻¹' ball ((e x).2.1 : StrongDual ℝ 𝔱) η) ×ˢ
      {y | ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2})
  have hD : IsConvexChart
      (fun y : P × (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ↦
        ν + ((y.2.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2.2)) D :=
    isConvexChart_prod_prod_add_weightMomentMap hA ν hBo hB.isPreconnected isOpen_ball
      (convex_ball _ _) (ε ^ 2)
  -- Points of `A` within `η` of `(e x).2.1` in `𝔱*` lie in the ball of `A`.
  have hηa' : ((↑) : A → StrongDual ℝ 𝔱) ⁻¹' ball ((e x).2.1 : StrongDual ℝ 𝔱) η ⊆ a :=
    fun b hb ↦ hηa (by rwa [mem_preimage, mem_ball, ← Subtype.dist_eq] at hb)
  have hDt : D ⊆ e.target := (prod_mono hBu ((prod_mono hηa' hRw).trans haw)).trans huw
  refine ⟨e.source ∩ e ⁻¹' D, inter_subset_left, ⟨hx, ?_⟩, hD.source_inter_preimage hDt hf⟩
  rw [mem_preimage, hex]
  exact ⟨hxB, mem_ball_self hη, by simpa using pow_pos hε 2⟩

/-- *The germ of the image is the local cone.* Let {lean}`A` be a subspace of $`\mathfrak{t}^*`
meeting the span of the weights $`\alpha_k` trivially. If, in a chart
$`e : X \to P \times (A \times \mathbb{C}^{\iota})`, a map {lean}`f` reads
$`(\theta, a, z) \mapsto \nu + a - \tfrac{1}{2} \sum_k |z_k|^2 \alpha_k`, then {lean}`f` maps the
neighbourhood filter of every point {lean}`x` of the source of {lean}`e` onto the neighbourhood
filter of {lean}`f x` within the local cone $`\nu + A + \operatorname{cone}\{-\alpha_k\}`. -/
theorem map_nhds_eq_nhdsWithin_vadd_add_range_weightMomentMap [TopologicalSpace P]
    {e : OpenPartialHomeomorph X (P × (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))}
    {f : X → StrongDual ℝ 𝔱} {ν : StrongDual ℝ 𝔱} (hA : Disjoint A (Submodule.span ℝ (range α)))
    (hf : EqOn f ((fun y ↦ ν + ((y.2.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2.2)) ∘ e)
      e.source) {x : X} (hx : x ∈ e.source) :
    map f (𝓝 x) = 𝓝[ν +ᵥ ((A : Set (StrongDual ℝ 𝔱)) + range (weightMomentMap α))] (f x) :=
  e.map_nhds_eq_nhdsWithin_of_eqOn hf hx (by fun_prop)
    (Eventually.of_forall fun y ↦
      vadd_mem_vadd_set ⟨_, y.2.1.property, _, mem_range_self _, rfl⟩)
    fun _ ↦ image_mem_nhdsWithin_vadd_add_range_weightMomentMap hA ν (e x)

/-- *The local cone at a point of the orbit.* Let {lean}`A` be a subspace of $`\mathfrak{t}^*`
meeting the span of the weights $`\alpha_k` trivially. If, in a chart
$`e : X \to P \times (A \times \mathbb{C}^{\iota})`, a map {lean}`f` reads
$`(\theta, a, z) \mapsto \nu + a - \tfrac{1}{2} \sum_k |z_k|^2 \alpha_k`, then at every point
{lean}`x` of the source of {lean}`e` on the zero section $`z = 0`, {lean}`f` maps the neighbourhood
filter of {lean}`x` onto the neighbourhood filter of {lean}`f x` within the local cone
$`f(x) + A + \operatorname{cone}\{-\alpha_k\}` with vertex {lean}`f x`. -/
theorem map_nhds_eq_nhdsWithin_apply_vadd_add_range_weightMomentMap [TopologicalSpace P]
    {e : OpenPartialHomeomorph X (P × (A × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))}
    {f : X → StrongDual ℝ 𝔱} {ν : StrongDual ℝ 𝔱} (hA : Disjoint A (Submodule.span ℝ (range α)))
    (hf : EqOn f ((fun y ↦ ν + ((y.2.1 : StrongDual ℝ 𝔱) + weightMomentMap α y.2.2)) ∘ e)
      e.source) {x : X} (hx : x ∈ e.source) (hx0 : (e x).2.2 = 0) :
    map f (𝓝 x) =
      𝓝[f x +ᵥ ((A : Set (StrongDual ℝ 𝔱)) + range (weightMomentMap α))] (f x) := by
  set a₀ : StrongDual ℝ 𝔱 := ((e x).2.1 : StrongDual ℝ 𝔱)
  have hfx : f x = ν + a₀ := by
    rw [hf hx, comp_apply, hx0, weightMomentMap_zero, add_zero]
  -- Translating by `a₀ ∈ A` does not move `A + cone{-αₖ}`.
  rw [map_nhds_eq_nhdsWithin_vadd_add_range_weightMomentMap hA hf hx, hfx, add_vadd,
    ← vadd_add_assoc a₀, vadd_coe_set (show a₀ ∈ A from (e x).2.1.property)]


/-! ### Charts reading a map as the slice model -/

section Model

variable {𝔥 : Type*} [NormedAddCommGroup 𝔥] [NormedSpace ℝ 𝔥]

/-- The transpose $`\nu \mapsto \nu \circ j` of {lean}`j` on continuous duals:
{name}`ContinuousLinearMap.precomp`, typed for a normed space {lean}`𝔥`. For the inclusion of
$`\ker r`, applying {name}`ContinuousLinearMap.precomp` to it directly gives $`\ker r` its
subtype topology, and the normed derivative lemmas ({name}`HasStrictFDerivAt.prodMk`, the inverse
function theorem) then fail to unify with it: the elaboration of
{forward}`exists_isConvexChart_of_comp_eq_weightMomentMap` times out. Typing it through a normed
{lean}`𝔥` gives $`\ker r` its normed instances instead. -/
private noncomputable def dualRestrict (j : 𝔥 →L[ℝ] 𝔱) : StrongDual ℝ 𝔱 →L[ℝ] StrongDual ℝ 𝔥 :=
  ContinuousLinearMap.precomp ℝ j

omit [FiniteDimensional ℝ 𝔱] in
private theorem dualRestrict_apply (j : 𝔥 →L[ℝ] 𝔱) (ν : StrongDual ℝ 𝔱) :
    dualRestrict j ν = ν.comp j :=
  rfl

omit [FiniteDimensional ℝ 𝔱] in
/-- *The derivative of slice coordinates is onto.* Let {lean}`D` be onto the annihilator of the
image of {lean}`i` and vanish on the vectors supported in {lean}`s`, and let {lean}`Q` map that
annihilator onto {lean}`W`. Then $`v \mapsto (Q(D(v)), (z_k)_{k \in s})` is onto. -/
theorem range_prod_finsetCoord_eq_top {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {i : 𝔥 →L[ℝ] 𝔱} {Q : StrongDual ℝ 𝔱 →L[ℝ] W}
    (hQ : ∀ w, ∃ ν : StrongDual ℝ 𝔱, ν.comp i = 0 ∧ Q ν = w) {s : Finset ι}
    {D : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] StrongDual ℝ 𝔱}
    (hrange : ∀ ν : StrongDual ℝ 𝔱, ν.comp i = 0 → ∃ v, D v = ν)
    (hvan : ∀ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k ∉ s, w.1 k = 0 ∧ w.2 k = 0) → D w = 0) :
    ((Q.comp D).prod (finsetCoord s)).range = ⊤ := by
  classical
  rw [LinearMap.range_eq_top]
  rintro ⟨l, z⟩
  obtain ⟨ν, hν, rfl⟩ := hQ l
  obtain ⟨v, hv⟩ := hrange ν hν
  have h0 (z) : D (extendFinsetCoord s z) = 0 :=
    hvan _ fun _ hk ↦ extendFinsetCoord_apply_of_notMem s z hk
  -- Correct `v` on the coordinates in `s`, which `D` does not see.
  refine ⟨v - extendFinsetCoord s (finsetCoord s v) + extendFinsetCoord s z, ?_⟩
  rw [map_add, map_sub]
  refine Prod.ext ?_ ?_
  · simp [h0, hv]
  · simp

omit [FiniteDimensional ℝ 𝔱] in
/-- The derivative of the slice coordinates $`(a, z)` is onto $`(\ker r)^* \times \mathbb{C}^s`: the
covector part {lean}`D` is onto the annihilator of the image of {lean}`i` and vanishes on the
vectors supported in {lean}`s`. -/
private theorem range_prod_eq_top {i : 𝔥 →L[ℝ] 𝔱} {r : 𝔱 →L[ℝ] 𝔥}
    (hr : LeftInverse r i) {s : Finset ι}
    {D : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] StrongDual ℝ 𝔱}
    (hrange : ∀ ν : StrongDual ℝ 𝔱, ν.comp i = 0 → ∃ v, D v = ν)
    (hvan : ∀ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k ∉ s, w.1 k = 0 ∧ w.2 k = 0) → D w = 0) :
    (((dualRestrict r.ker.subtypeL).comp D).prod (finsetCoord s)).range = ⊤ := by
  set e := ContinuousLinearMap.kerPrecompEquivOfLeftInverse ℝ i r hr
  refine range_prod_finsetCoord_eq_top (i := i) (fun l ↦ ⟨e.symm l,
    LinearMap.mem_ker.1 (e.symm l).property, ?_⟩) hrange hvan
  ext m
  simp [dualRestrict_apply, e]

omit [FiniteDimensional ℝ 𝔱] in
/-- *Covectors restricting into a weight cone.* For weights $`\alpha_k \in \mathfrak{t}^*` and a
continuous linear map $`i : \mathfrak{h} \to \mathfrak{t}`, the covectors vanishing on the image of
{lean}`i`, plus the cone of the negative weights $`-\alpha_k`, are the covectors
$`\nu \in \mathfrak{t}^*` with $`\nu \circ i` in the cone of the negatives of the restricted weights
$`\alpha_k \circ i \in \mathfrak{h}^*`. -/
theorem coe_ker_precomp_add_range_weightMomentMap_comp {i : 𝔥 →L[ℝ] 𝔱}
    (α : ι → StrongDual ℝ 𝔱) :
    ((ContinuousLinearMap.precomp ℝ i : StrongDual ℝ 𝔱 →L[ℝ] StrongDual ℝ 𝔥).ker :
        Set (StrongDual ℝ 𝔱)) + range (weightMomentMap α) =
      {ν | ν.comp i ∈ range (weightMomentMap fun k ↦ (α k).comp i)} := by
  ext ν
  constructor
  · rintro ⟨a, ha, _, ⟨z, rfl⟩, rfl⟩
    have ha' : a.comp i = 0 := by simpa using ha
    exact ⟨z, by rw [ContinuousLinearMap.add_comp, ha', zero_add, weightMomentMap_comp]⟩
  · rintro ⟨z, hz⟩
    -- Split `ν` into a covector vanishing on the image of `i` and a value of the weight model.
    refine ⟨ν - weightMomentMap α z,
      by simp [ContinuousLinearMap.sub_comp, hz], _, ⟨z, rfl⟩,
      sub_add_cancel _ _⟩

omit [FiniteDimensional ℝ 𝔱] in
/-- *Covectors restricting into a weight cone, through a left inverse.* Let {lean}`r` be a left
inverse of $`i : \mathfrak{h} \to \mathfrak{t}`. The covectors $`\nu \in \mathfrak{t}^*` with
$`\nu \circ i` in the cone of the negative weights $`-\beta_k \in \mathfrak{h}^*` are the covectors
vanishing on the image of {lean}`i`, plus the cone of the negatives of the weights
$`\beta_k \circ r \in \mathfrak{t}^*`. -/
theorem coe_ker_precomp_add_range_weightMomentMap {i : 𝔥 →L[ℝ] 𝔱} {r : 𝔱 →L[ℝ] 𝔥}
    (hr : LeftInverse r i) (β : ι → StrongDual ℝ 𝔥) :
    ((ContinuousLinearMap.precomp ℝ i : StrongDual ℝ 𝔱 →L[ℝ] StrongDual ℝ 𝔥).ker :
        Set (StrongDual ℝ 𝔱)) + range (weightMomentMap fun k ↦ (β k).comp r) =
      {ν | ν.comp i ∈ range (weightMomentMap β)} := by
  have hri : r.comp i = ContinuousLinearMap.id ℝ 𝔥 := ContinuousLinearMap.ext hr
  simp only [coe_ker_precomp_add_range_weightMomentMap_comp, ContinuousLinearMap.comp_assoc, hri,
    ContinuousLinearMap.comp_id]

/-- *Slice coordinates from a chart reading a map as the slice model.* Let
$`i : \mathfrak{h} \to \mathfrak{t}` be injective and let {lean}`ψ` be a chart of {lean}`X` at
{lean}`x` with values in $`\mathbb{C}^{\iota}`, {lean}`ψ x = 0`, in which $`(f - f(x)) \circ i` is
the weight model moment map $`\mu_{\beta}`, and let {lean}`s` be the set of $`k` with
$`\beta_k \ne 0`. Suppose that $`f \circ \psi^{-1}` has strict derivative {lean}`D` at $`0`, that
{lean}`D` is onto the annihilator $`A` of the image of {lean}`i`, and that {lean}`D` vanishes on the
vectors whose coordinates of weight zero vanish. Then for a left inverse $`r` of {lean}`i` there is
a chart $`e : X \to C \times (A \times \mathbb{C}^s)` at {lean}`x`, sending {lean}`x` to the zero
section, in which {lean}`f` reads $`f(x) + a - \tfrac{1}{2} \sum_{k \in s} |z_k|^2 \beta_k \circ r`;
and $`A` meets the span of these weights trivially. -/
private theorem exists_eqOn_add_weightMomentMap_of_comp_eq
    {ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} {x : X}
    (hx : x ∈ ψ.source) (hψx : ψ x = 0) {f : X → StrongDual ℝ 𝔱} {i : 𝔥 →L[ℝ] 𝔱}
    (hi : Injective i) {β : ι → StrongDual ℝ 𝔥} {s : Finset ι} (hs : ∀ k, k ∈ s ↔ β k ≠ 0)
    (hf : ∀ y ∈ ψ.source, (f y - f x).comp i = weightMomentMap β (ψ y))
    {D : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] StrongDual ℝ 𝔱}
    (hD : HasStrictFDerivAt (f ∘ ψ.symm) D 0)
    (hrange : ∀ ν : StrongDual ℝ 𝔱, ν.comp i = 0 → ∃ v, D v = ν)
    (hvan : ∀ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) → D w = 0) :
    ∃ r : 𝔱 →L[ℝ] 𝔥, LeftInverse r i ∧
      ∃ (C : Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
        (e : OpenPartialHomeomorph X (C × ((ContinuousLinearMap.precomp ℝ i :
          StrongDual ℝ 𝔱 →L[ℝ] StrongDual ℝ 𝔥).ker × (EuclideanSpace ℝ s × EuclideanSpace ℝ s)))),
        Disjoint (ContinuousLinearMap.precomp ℝ i : StrongDual ℝ 𝔱 →L[ℝ] StrongDual ℝ 𝔥).ker
          (Submodule.span ℝ (range fun k : s ↦ (β k).comp r)) ∧
        EqOn f ((fun y ↦ f x + ((y.2.1 : StrongDual ℝ 𝔱) +
          weightMomentMap (fun k : s ↦ (β k).comp r) y.2.2)) ∘ e) e.source ∧
        x ∈ e.source ∧ (e x).2.2 = 0 := by
  -- A left inverse `r` of `i`; the covectors vanishing on the image of `i` are those of `ker r`.
  obtain ⟨r₀, hr₀⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  set r := LinearMap.toContinuousLinearMap r₀
  have hr : LeftInverse r i := fun η ↦ congr($hr₀ η)
  set R := dualRestrict r.ker.subtypeL
  -- The slice coordinates `(π, R (f ∘ ψ⁻¹ - f x), z_s)`, where `π` projects onto the kernel of
  -- the derivative `J` of the last two.
  set J := (R.comp D).prod (finsetCoord s)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl J.ker
  set π := LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ C hC)
  have hπC : π.ker = C := by
    ext v
    exact Submodule.projectionOnto_apply_eq_zero_iff hC
  have hπJ : IsCompl π.ker J.ker := hπC ▸ hC.symm
  have hΦ : HasStrictFDerivAt (fun v ↦ (π v, (R (f (ψ.symm v) - f x), finsetCoord s v)))
      (ContinuousLinearMap.equivProdOfSurjectiveOfIsCompl π J
        (LinearMap.range_eq_top.2 fun p ↦ ⟨p, Submodule.projectionOnto_apply_left hC p⟩)
        (range_prod_eq_top hr hrange fun w hw ↦ hvan w fun k hk ↦ hw k (by simp [hs, hk]))
        hπJ : _ →L[ℝ] _) 0 :=
    π.hasStrictFDerivAt.prodMk ((R.hasStrictFDerivAt.comp 0 (hD.sub_const (f x))).prodMk
      (finsetCoord s).hasStrictFDerivAt)
  refine ⟨r, hr, _, (ψ.trans (hΦ.toOpenPartialHomeomorph _)).trans ((Homeomorph.refl _).prodCongr
      ((ContinuousLinearMap.kerPrecompEquivOfLeftInverse ℝ i r hr).symm.toHomeomorph.prodCongr
        (Homeomorph.refl _))).toOpenPartialHomeomorph,
    -- The covectors vanishing on the image of `i` meet the span of the weights `βₖ ∘ r` trivially.
    (ContinuousLinearMap.disjoint_ker_precomp_range_precomp hr).mono_right
      (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨β k, rfl⟩)), fun y hy ↦ ?_,
    ⟨⟨hx, by simpa [hψx] using hΦ.mem_toOpenPartialHomeomorph_source⟩, trivial⟩,
    -- The last coordinates of the composite chart are `finsetCoord s ∘ ψ`, by definition.
    show finsetCoord s (ψ x) = 0 by rw [hψx, map_zero]⟩
  have hy' := ψ.left_inv hy.1.1
  simp only [comp_apply, OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
    HasStrictFDerivAt.toOpenPartialHomeomorph_coe, Homeomorph.coe_prodCongr, Prod.map_snd,
    Prod.map_fst, Homeomorph.refl_apply, id_eq, hy', R, dualRestrict_apply,
    ContinuousLinearEquiv.coe_toHomeomorph,
    ContinuousLinearMap.coe_kerPrecompEquivOfLeftInverse_symm_comp_subtypeL, hf y hy.1.1,
    weightMomentMap_comp_eq s fun k hk ↦ not_not.1 fun h ↦ hk ((hs k).2 h)]
  abel

/-- *Convexity charts from a chart reading a map as the slice model.* Let
$`i : \mathfrak{h} \to \mathfrak{t}` be injective and let {lean}`ψ` be a chart of {lean}`X` at
{lean}`x` with values in $`\mathbb{C}^{\iota}`, {lean}`ψ x = 0`, in which $`(f - f(x)) \circ i` is
the weight model moment map $`\mu_{\beta}` of weights $`\beta_k \in \mathfrak{h}^*`. Suppose that
$`f \circ \psi^{-1}` has strict derivative {lean}`D` at $`0`, that {lean}`D` is onto the annihilator
of the image of {lean}`i`, and that {lean}`D` vanishes on the vectors whose coordinates of weight
zero vanish. Then {lean}`x` lies in a convexity chart of {lean}`f`. -/
theorem exists_isConvexChart_of_comp_eq_weightMomentMap
    {ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} {x : X}
    (hx : x ∈ ψ.source) (hψx : ψ x = 0) {f : X → StrongDual ℝ 𝔱} {i : 𝔥 →L[ℝ] 𝔱}
    (hi : Injective i) {β : ι → StrongDual ℝ 𝔥}
    (hf : ∀ y ∈ ψ.source, (f y - f x).comp i = weightMomentMap β (ψ y))
    {D : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] StrongDual ℝ 𝔱}
    (hD : HasStrictFDerivAt (f ∘ ψ.symm) D 0)
    (hrange : ∀ ν : StrongDual ℝ 𝔱, ν.comp i = 0 → ∃ v, D v = ν)
    (hvan : ∀ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) → D w = 0) :
    ∃ U, x ∈ U ∧ IsConvexChart f U := by
  classical
  obtain ⟨r, -, C, e, hA, hfe, hxe, hx0⟩ := exists_eqOn_add_weightMomentMap_of_comp_eq hx hψx hi
    (s := Finset.univ.filter fun k ↦ β k ≠ 0) (by simp) hf hD hrange hvan
  obtain ⟨U, -, hxU, hU⟩ := exists_isConvexChart_of_eqOn_add_weightMomentMap hA hfe hxe hx0
  exact ⟨U, hxU, hU⟩

/-- *The local cone from a chart reading a map as the slice model.* Let
$`i : \mathfrak{h} \to \mathfrak{t}` be injective and let {lean}`ψ` be a chart of {lean}`X` at
{lean}`x` with values in $`\mathbb{C}^{\iota}`, {lean}`ψ x = 0`, in which $`(f - f(x)) \circ i` is
the weight model moment map $`\mu_{\beta}` of weights $`\beta_k \in \mathfrak{h}^*`. Suppose that
$`f \circ \psi^{-1}` has strict derivative {lean}`D` at $`0`, that {lean}`D` is onto the annihilator
of the image of {lean}`i`, and that {lean}`D` vanishes on the vectors whose coordinates of weight
zero vanish. Then {lean}`f` maps the neighbourhood filter of {lean}`x` onto the neighbourhood filter
of {lean}`f x` within the local cone
$`f(x) + \{\nu \mid \nu \circ i \in \operatorname{cone}\{-\beta_k\}\}`. -/
theorem map_nhds_eq_nhdsWithin_of_comp_eq_weightMomentMap
    {ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} {x : X}
    (hx : x ∈ ψ.source) (hψx : ψ x = 0) {f : X → StrongDual ℝ 𝔱} {i : 𝔥 →L[ℝ] 𝔱}
    (hi : Injective i) {β : ι → StrongDual ℝ 𝔥}
    (hf : ∀ y ∈ ψ.source, (f y - f x).comp i = weightMomentMap β (ψ y))
    {D : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] StrongDual ℝ 𝔱}
    (hD : HasStrictFDerivAt (f ∘ ψ.symm) D 0)
    (hrange : ∀ ν : StrongDual ℝ 𝔱, ν.comp i = 0 → ∃ v, D v = ν)
    (hvan : ∀ w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (∀ k, β k = 0 → w.1 k = 0 ∧ w.2 k = 0) → D w = 0) :
    map f (𝓝 x) = 𝓝[f x +ᵥ {ν | ν.comp i ∈ range (weightMomentMap β)}] (f x) := by
  classical
  obtain ⟨r, hr, C, e, hA, hfe, hxe, hx0⟩ := exists_eqOn_add_weightMomentMap_of_comp_eq hx hψx hi
    (s := Finset.univ.filter fun k ↦ β k ≠ 0) (by simp) hf hD hrange hvan
  have hs : ∀ k ∉ Finset.univ.filter fun k ↦ β k ≠ 0, β k = 0 := fun k hk ↦ by simpa using hk
  -- The weight model of the `βₖ ∘ r`, `βₖ ≠ 0`, has the image of that of all the `βₖ ∘ r`.
  have hrange := range_weightMomentMap_of_forall_notMem_eq_zero (β := fun k ↦ (β k).comp r)
    (Finset.univ.filter fun k ↦ β k ≠ 0) fun k hk ↦ by simp [hs k hk]
  beta_reduce at hrange
  rw [map_nhds_eq_nhdsWithin_apply_vadd_add_range_weightMomentMap hA hfe hxe hx0, hrange,
    coe_ker_precomp_add_range_weightMomentMap hr]

end Model

end TauCeti
