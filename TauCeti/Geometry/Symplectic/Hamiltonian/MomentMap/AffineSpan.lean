/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine span of the image of a moment map

Let $`\mu : M \to \mathfrak{g}^*` be a moment map of an infinitesimal action $`Z \mapsto Z_M` of a
Lie algebra $`\mathfrak{g}` on a preconnected manifold $`M` with a nondegenerate two-form $`\sigma`,
so that $`d\mu_Z = \iota_{Z_M} \sigma` for every $`Z \in \mathfrak{g}`. Write
$`\mathfrak{k} = \{Z \in \mathfrak{g} \mid Z_M = 0\}` for the kernel of the infinitesimal action,
the intersection of all isotropy algebras $`\mathfrak{g}_x`. This file computes the affine span of
the image $`\mu(M)`, its _affine support_:

$`\operatorname{affineSpan}(\mathbb{R}, \mu(M)) = \mu(x) + \mathfrak{k}^0` for every $`x \in M`,

where $`\mathfrak{k}^0 \subseteq \mathfrak{g}^*` is the annihilator of $`\mathfrak{k}`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.affineSpan_range`). The reason is that a component
$`\mu_Z = \langle\mu, Z\rangle` is constant on the preconnected manifold $`M` exactly when its
differential $`\iota_{Z_M} \sigma` vanishes, that is, by nondegeneracy, exactly when $`Z_M = 0`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.eq_zero_iff_forall_apply_eq`). So the vectors $`Z`
killing every difference $`\mu(x) - \mu(y)` are exactly the elements of $`\mathfrak{k}`, and when
$`\mathfrak{g}` is finite-dimensional the direction of the affine span is the annihilator of
$`\mathfrak{k}`. In particular the affine span of $`\mu(M)` has dimension
$`\dim \mathfrak{g} - \dim \mathfrak{k}`, it is all of $`\mathfrak{g}^*` exactly when the
infinitesimal action is injective, and $`\mu` is constant exactly when the action is trivial.

For a smooth action of a Lie group $`G`, an element $`\xi` of the Lie algebra lies in
$`\mathfrak{k}` exactly when every $`\exp(t(\xi))` acts trivially on $`M`, so $`\mathfrak{k}` is the
Lie algebra of the kernel $`K = \bigcap_x G_x` of the action, and the affine span of $`\mu(M)` has
dimension $`\dim G - \dim K`
({forward (full := TauCeti.SmoothTwoForm.IsMomentMap.finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker)}`IsMomentMap.finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker`,
in the namespace {name}`TauCeti.SmoothTwoForm`). If the action is effective ({name}`FaithfulSMul`
for $`G` acting on $`M`), then $`\mathfrak{k} = 0`, so *the image of the moment map has full affine
dimension $`\dim G`*: its affine span is all of $`\mathfrak{g}^*`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.affineSpan_range_eq_top_of_faithfulSMul`). For a torus
acting on a compact connected symplectic manifold, $`\mu(M)` is a convex polytope by the convexity
theorem of Atiyah and Guillemin–Sternberg, and a convex set with full affine span has nonempty
interior. So this is the statement that the moment polytope of an effective torus action is
full-dimensional.

Neither closedness of $`\sigma` nor equivariance of $`\mu` is used, and $`M` need not be compact.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.eq_zero_iff_forall_apply_eq`: a component $`\mu_Z` is
  constant exactly when $`Z_M = 0`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.dualCoannihilator_vectorSpan_range`: the vectors
  annihilating the direction of the affine span of $`\mu(M)` form the kernel $`\mathfrak{k}` of the
  infinitesimal action.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.vectorSpan_range`: the direction of the affine span of
  $`\mu(M)` is the annihilator $`\mathfrak{k}^0`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.affineSpan_range`: the affine span of $`\mu(M)` is
  $`\mu(x) + \mathfrak{k}^0`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.finrank_vectorSpan_range_add_finrank_ker`: the affine
  span of $`\mu(M)` has dimension $`\dim \mathfrak{g} - \dim \mathfrak{k}`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.affineSpan_range_eq_top_iff`: the affine span of
  $`\mu(M)` is all of $`\mathfrak{g}^*` exactly when $`\mathfrak{k} = 0`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.range_subsingleton_iff`: $`\mu` is constant exactly
  when the infinitesimal action is trivial.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.mem_dualCoannihilator_vectorSpan_range_iff`: for a
  group action, $`\xi` annihilates the direction of the affine span of $`\mu(M)` exactly when every
  $`\exp(t(\xi))` acts trivially.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.mem_lieSubalgebraOfSubgroup_ker_iff_forall_apply_eq`:
  a left-invariant derivation lies in the Lie algebra of the kernel of the action exactly when the
  component of $`\mu` along its value at the identity is constant.
* {forward (full := TauCeti.SmoothTwoForm.IsMomentMap.finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker)}`IsMomentMap.finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker`,
  in the namespace {name}`TauCeti.SmoothTwoForm`: for a group action, the affine span of $`\mu(M)`
  has dimension $`\dim G - \dim K`, where $`K` is the kernel of the action.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.affineSpan_range_eq_top_of_faithfulSMul`,
  {forward}`TauCeti.SmoothTwoForm.IsMomentMap.finrank_vectorSpan_range_of_faithfulSMul`: for an
  effective group action, the image of the moment map has full affine dimension $`\dim G`.

## References

* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. 14 (1982), 1–15.
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lectures 22 and 27 (moment maps, and torus convexity for effective actions).
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

section Infinitesimal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ : M → Module.Dual ℝ 𝔤}

/-- On a preconnected manifold, the component $`\mu_Z` of a moment map is constant when the
generated vector field $`Z_M` vanishes, since its differential is $`\iota_{Z_M} \sigma = 0`. -/
theorem apply_eq_apply_of_eq_zero [PreconnectedSpace M] (h : σ.IsMomentMap a μ) {Z : 𝔤}
    (hZ : a Z = 0) (x y : M) : μ x Z = μ y Z := by
  refine MDifferentiable.apply_eq_of_mfderiv_eq_zero (fun y ↦ h.mdifferentiableAt Z y)
    (fun z ↦ ?_) x y
  rw [← mvfderiv_eq_zero_iff]
  ext v
  rw [← h.eval₂_apply, hZ, Pi.zero_apply, SmoothBundleForm.eval₂_zero_left, zero_apply]

/-- For a nondegenerate form, the vector field $`Z_M` vanishes when the component $`\mu_Z` of a
moment map is constant: every point is then a critical point of $`\mu_Z`. -/
theorem eq_zero_of_forall_apply_eq (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) {Z : 𝔤}
    (hZ : ∀ x y, μ x Z = μ y Z) : a Z = 0 := by
  funext x
  refine (h.mem_criticalPoints_iff (hσ.nondegenerate_bilinFormAt x) Z).1 ?_
  rw [mem_criticalPoints, show (fun y ↦ μ y Z) = fun _ ↦ μ x Z from funext fun y ↦ hZ y x]
  exact mfderiv_const

/-- *Constant components of a moment map.* For a nondegenerate form on a preconnected manifold, the
component $`\mu_Z = \langle\mu, Z\rangle` of a moment map is constant exactly when the generated
vector field $`Z_M` vanishes identically. -/
theorem eq_zero_iff_forall_apply_eq [PreconnectedSpace M] (h : σ.IsMomentMap a μ)
    (hσ : σ.IsNondegenerate) {Z : 𝔤} : a Z = 0 ↔ ∀ x y, μ x Z = μ y Z :=
  ⟨h.apply_eq_apply_of_eq_zero, h.eq_zero_of_forall_apply_eq hσ⟩

/-- On a preconnected manifold, the direction of the affine span of the image of a moment map lies
in the annihilator of the kernel $`\mathfrak{k} = \{Z \mid Z_M = 0\}` of the infinitesimal action.
-/
theorem vectorSpan_range_le [PreconnectedSpace M] (h : σ.IsMomentMap a μ) :
    vectorSpan ℝ (range μ) ≤ (LinearMap.ker a.toLinearMap).dualAnnihilator := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
  intro Z hZ
  rw [LinearMap.mem_ker, InfinitesimalAction.coe_toLinearMap] at hZ
  simp only [vsub_eq_sub, LinearMap.sub_apply, h.apply_eq_apply_of_eq_zero hZ x y, sub_self]

/-- *The annihilator of the affine support.* For a nondegenerate form on a preconnected manifold,
the vectors $`Z \in \mathfrak{g}` annihilating the direction of the affine span of the image of a
moment map are exactly the elements of the kernel $`\mathfrak{k} = \{Z \mid Z_M = 0\}` of the
infinitesimal action.
-/
theorem dualCoannihilator_vectorSpan_range [PreconnectedSpace M] (h : σ.IsMomentMap a μ)
    (hσ : σ.IsNondegenerate) :
    (vectorSpan ℝ (range μ)).dualCoannihilator = LinearMap.ker a.toLinearMap := by
  refine le_antisymm (fun Z hZ ↦ ?_)
    (Submodule.le_dualAnnihilator_iff_le_dualCoannihilator.1 h.vectorSpan_range_le)
  rw [Submodule.mem_dualCoannihilator] at hZ
  rw [LinearMap.mem_ker, InfinitesimalAction.coe_toLinearMap]
  refine h.eq_zero_of_forall_apply_eq hσ fun x y ↦ ?_
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← vsub_eq_sub]
  exact hZ _ (vsub_mem_vectorSpan ℝ (mem_range_self x) (mem_range_self y))

variable [FiniteDimensional ℝ 𝔤]

/-- *The direction of the affine support.* For a nondegenerate form on a preconnected manifold and a
finite-dimensional Lie algebra, the direction of the affine span of the image of a moment map is the
annihilator $`\mathfrak{k}^0` of the kernel $`\mathfrak{k} = \{Z \mid Z_M = 0\}` of the
infinitesimal action. -/
theorem vectorSpan_range [PreconnectedSpace M] (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate) :
    vectorSpan ℝ (range μ) = (LinearMap.ker a.toLinearMap).dualAnnihilator := by
  rw [← h.dualCoannihilator_vectorSpan_range hσ, Subspace.dualCoannihilator_dualAnnihilator_eq]

/-- *The affine support of a moment map.* For a nondegenerate form on a preconnected manifold and a
finite-dimensional Lie algebra, the affine span of the image of a moment map is the affine subspace
$`\mu(x) + \mathfrak{k}^0` through any of its values, where $`\mathfrak{k} = \{Z \mid Z_M = 0\}` is
the kernel of the infinitesimal action. -/
theorem affineSpan_range [PreconnectedSpace M] (h : σ.IsMomentMap a μ) (hσ : σ.IsNondegenerate)
    (x : M) :
    affineSpan ℝ (range μ) =
      AffineSubspace.mk' (μ x) (LinearMap.ker a.toLinearMap).dualAnnihilator :=
  AffineSubspace.ext_of_direction_eq
    (by rw [direction_affineSpan, AffineSubspace.direction_mk', h.vectorSpan_range hσ])
    ⟨μ x, mem_affineSpan ℝ (mem_range_self x), AffineSubspace.self_mem_mk' _ _⟩

/-- *The dimension of the affine support.* For a nondegenerate form on a preconnected manifold and a
finite-dimensional Lie algebra, the affine span of the image of a moment map has dimension
$`\dim \mathfrak{g} - \dim \mathfrak{k}`, where $`\mathfrak{k} = \{Z \mid Z_M = 0\}` is the kernel
of the infinitesimal action. -/
theorem finrank_vectorSpan_range_add_finrank_ker [PreconnectedSpace M] (h : σ.IsMomentMap a μ)
    (hσ : σ.IsNondegenerate) :
    Module.finrank ℝ (vectorSpan ℝ (range μ)) + Module.finrank ℝ (LinearMap.ker a.toLinearMap) =
      Module.finrank ℝ 𝔤 := by
  rw [h.vectorSpan_range hσ, add_comm, Subspace.finrank_add_finrank_dualAnnihilator_eq]

/-- *Full affine support.* For a nondegenerate form on a nonempty preconnected manifold and a
finite-dimensional Lie algebra, the image of a moment map affinely spans $`\mathfrak{g}^*` exactly
when the infinitesimal action $`Z \mapsto Z_M` is injective. -/
theorem affineSpan_range_eq_top_iff [Nonempty M] [PreconnectedSpace M] (h : σ.IsMomentMap a μ)
    (hσ : σ.IsNondegenerate) :
    affineSpan ℝ (range μ) = ⊤ ↔ LinearMap.ker a.toLinearMap = ⊥ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ (range_nonempty μ),
    h.vectorSpan_range hσ, Submodule.dualAnnihilator_eq_top_iff]

omit [FiniteDimensional ℝ 𝔤] in
/-- *Constant moment maps.* For a nondegenerate form on a preconnected manifold, a moment map is
constant exactly when the infinitesimal action is trivial. -/
theorem range_subsingleton_iff [PreconnectedSpace M] (h : σ.IsMomentMap a μ)
    (hσ : σ.IsNondegenerate) : (range μ).Subsingleton ↔ ∀ Z, a Z = 0 := by
  refine ⟨fun hμ Z ↦ h.eq_zero_of_forall_apply_eq hσ fun x y ↦ ?_, ?_⟩
  · rw [hμ (mem_range_self x) (mem_range_self y)]
  · rintro ha _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact LinearMap.ext fun Z ↦ h.apply_eq_apply_of_eq_zero (ha Z) x y

end Infinitesimal

section Group

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [BoundarylessManifold I' M] [MulAction G M] [ContMDiffSMul I I' ∞ G M] [PreconnectedSpace M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- *The affine support of a group moment map.* For a moment map of a smooth action of a Lie group
{lean}`G` on a preconnected manifold with a nondegenerate form, {lean}`ξ` annihilates the direction
of the affine span of $`\mu(M)` exactly when every $`\exp(t(\xi))` acts trivially on {lean}`M`. So
that direction is the annihilator of the Lie algebra of the kernel $`\bigcap_x G_x` of the action.
-/
theorem mem_dualCoannihilator_vectorSpan_range_iff
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {ξ : GroupLieAlgebra I G} :
    ξ ∈ (vectorSpan ℝ (range μ)).dualCoannihilator ↔
      ∀ (t : ℝ) (x : M), mulInvariantExp (I := I) (t • ξ) • x = x := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [h.dualCoannihilator_vectorSpan_range hσ,
    InfinitesimalAction.mem_ker_toLinearMap_fundamental_iff]

/-- *The Lie algebra of the kernel of a Hamiltonian action.* For a moment map of a smooth action of
a Lie group {lean}`G` on a preconnected manifold with a nondegenerate form, a left-invariant
derivation {lean}`D`, with value $`\xi` at the identity, lies in the Lie algebra of the kernel
$`\bigcap_x G_x` of the action exactly when the component $`\langle\mu, \xi\rangle` of the moment
map is constant. -/
theorem mem_lieSubalgebraOfSubgroup_ker_iff_forall_apply_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {D : LeftInvariantDerivation I G} :
    D ∈ Lie.lieSubalgebraOfSubgroup (I := I) (MulAction.toPermHom G M).ker ↔
      ∀ x y, μ x (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint D) = μ y (leftInvariantDerivationEquivGroupLieAlgebra
          (I := I) (G := G) BoundarylessManifold.isInteriorPoint D) := by
  rw [InfinitesimalAction.mem_lieSubalgebraOfSubgroup_ker_iff_fundamental_eq_zero (I' := I'),
    h.eq_zero_iff_forall_apply_eq hσ]

/-- *The dimension of the affine support of a group moment map.* For a moment map of a smooth action
of a Lie group {lean}`G` on a preconnected manifold with a nondegenerate form, the affine span of
the image of the moment map has dimension $`\dim G - \dim K`, where $`K` is the kernel
$`\bigcap_x G_x` of the action: the Lie algebra of $`K` is the kernel of the infinitesimal action.
-/
theorem finrank_vectorSpan_range_add_finrank_lieSubalgebraOfSubgroup_ker
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate) :
    Module.finrank ℝ (vectorSpan ℝ (range μ)) +
      Module.finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I) (MulAction.toPermHom G M).ker) =
        Module.finrank ℝ (GroupLieAlgebra I G) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  -- Under `e`, the Lie algebra of `K` is the kernel of the infinitesimal action.
  have hker : (Lie.lieSubalgebraOfSubgroup (I := I) (MulAction.toPermHom G M).ker).toSubmodule =
      (LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap).comap
        (e : LeftInvariantDerivation I G ≃ₗ[ℝ] GroupLieAlgebra I G).toLinearMap := by
    ext X
    rw [LieSubalgebra.mem_toSubmodule,
      InfinitesimalAction.mem_lieSubalgebraOfSubgroup_ker_iff_fundamental_eq_zero (I' := I'),
      Submodule.mem_comap, InfinitesimalAction.mem_ker_toLinearMap_iff]
    simp [e, leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
  have hfin : Module.finrank ℝ (Lie.lieSubalgebraOfSubgroup (I := I)
      (MulAction.toPermHom G M).ker) =
      Module.finrank ℝ (LinearMap.ker (InfinitesimalAction.fundamental I G I' M).toLinearMap) :=
    (e.toLinearEquiv.ofSubmodules _ _ (by
      rw [hker, Submodule.map_comap_eq_of_surjective e.toLinearEquiv.surjective])).finrank_eq
  rw [hfin, h.finrank_vectorSpan_range_add_finrank_ker hσ]

variable [FaithfulSMul G M]

/-- *Effective actions have moment images of full affine dimension.* For a moment map of an
effective smooth action of a Lie group {lean}`G` on a preconnected manifold with a nondegenerate
form, the affine span of the image of the moment map has dimension $`\dim G`. -/
theorem finrank_vectorSpan_range_of_faithfulSMul
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate) :
    Module.finrank ℝ (vectorSpan ℝ (range μ)) = Module.finrank ℝ (GroupLieAlgebra I G) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [← h.finrank_vectorSpan_range_add_finrank_ker hσ,
    InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot, finrank_bot, add_zero]

/-- *Effective actions have moment images of full affine dimension.* For a moment map of an
effective smooth action of a Lie group {lean}`G` on a nonempty preconnected manifold with a
nondegenerate form, the image of the moment map affinely spans $`\mathfrak{g}^*`. -/
theorem affineSpan_range_eq_top_of_faithfulSMul [Nonempty M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate) :
    affineSpan ℝ (range μ) = ⊤ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [h.affineSpan_range_eq_top_iff hσ]
  exact InfinitesimalAction.ker_toLinearMap_fundamental_eq_bot

end Group

end TauCeti.SmoothTwoForm.IsMomentMap
