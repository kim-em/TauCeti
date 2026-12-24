/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.IntegralGeometry.Rotation
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.InnerProductSpace.Projection.Trace
import TauCeti.Topology.Grassmannian.StarProjection.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant probability on the Grassmannian

The linear subspaces of $`\mathbb{R}^d` = {forward_lean}`EuclideanSpace ℝ (Fin d)` form the type
{forward_lean}`TauCeti.Subspaces d`, a copy of
{forward_lean}`Submodule ℝ (EuclideanSpace ℝ (Fin d))` with the measurable structure of the
orthogonal projections: a set of subspaces is measurable when it is the preimage of a Borel set of
operators under $`L \mapsto P_L`. The orthogonal group $`O(d)` acts on subspaces by
$`\vartheta L = \{\vartheta x \mid x \in L\}` ({forward}`TauCeti.rotateSubspace`), and
$`P_{\vartheta L} = \vartheta P_L \vartheta^{-1}`. So the action is jointly measurable, and so are
$`L \mapsto L^\perp` ($`P_{L^\perp} = 1 - P_L`) and $`L \mapsto \dim L` ($`\dim L = tr P_L`).

The *Grassmannian measure* $`\nu_k` = {forward_lean}`TauCeti.grassmannianMeasure d k` is the image
of the rotation probability {forward_lean}`TauCeti.rotationMeasure d` under
$`\vartheta \mapsto \vartheta L_k`, where $`L_k` ({forward_lean}`TauCeti.coordSubspace d k`) is the
span of the first $`k` coordinate vectors. For $`k \le d` it is a rotation-invariant probability
carried by the $`k`-dimensional subspaces. Since $`O(d)` acts transitively on the subspaces of each
dimension, right invariance of the rotation probability shows that $`\nu_k` is the image of the
rotation probability under $`\vartheta \mapsto \vartheta L` for every $`k`-dimensional $`L`, and so
orthogonal complementation carries $`\nu_k` to $`\nu_{d - k}`. Averaging the invariance of a measure
over the rotations then shows that $`\nu_k` is the only rotation-invariant probability carried by
the $`k`-dimensional subspaces.

## Main definitions

* {forward_lean}`TauCeti.Subspaces d`: the linear subspaces of $`\mathbb{R}^d`, with the measurable
  structure of their orthogonal projections.
* {forward_lean}`TauCeti.rotateSubspace ϑ L`: the image of $`L` under the rotation $`\vartheta`.
* {forward_lean}`TauCeti.coordSubspace d k`: the span $`L_k` of the first $`k` coordinate vectors,
  the vectors whose coordinates of index at least $`k` vanish
  ({forward}`TauCeti.mem_coordSubspace_iff`).
* {forward_lean}`TauCeti.grassmannianMeasure d k`: the probability $`\nu_k`, for $`k \le d` the
  invariant probability on the Grassmannian $`G(d, k)`.

## Main results

* {forward}`TauCeti.exists_rotateSubspace_eq`: two subspaces of the same dimension are rotations of
  each other.
* {forward}`TauCeti.measurable_rotateSubspace_orthogonal_finrank`: the rotation action (jointly),
  orthogonal complementation and the dimension are measurable.
* {forward}`TauCeti.Subspaces.instMeasurableEq`: the diagonal of pairs of subspaces is measurable.
* {forward}`TauCeti.map_rotationMeasure_rotateSubspace`: $`\nu_k` is the image of the rotation
  probability under $`\vartheta \mapsto \vartheta L` for every $`k`-dimensional $`L`.
* {forward}`TauCeti.grassmannianMeasure_spec`: for $`k \le d`, $`\nu_k` is a rotation-invariant
  probability carried by the $`k`-dimensional subspaces, it is the image of the rotation probability
  under $`\vartheta \mapsto \vartheta L` for every $`k`-dimensional $`L`, and orthogonal
  complementation carries it to $`\nu_{d - k}`.
* {forward}`TauCeti.grassmannianMeasure_unique`: $`\nu_k` is the only rotation-invariant probability
  carried by the $`k`-dimensional subspaces.

## References

* R. Schneider and W. Weil, _Stochastic and Integral Geometry_, Springer, 2008, Theorem 13.2.11,
  p. 588.
* M. Kiderlen, _Introduction to integral geometry and stereology_, in E. Spodarev (ed.),
  _Stochastic Geometry, Spatial Statistics and Random Fields_, Lecture Notes in Mathematics 2068,
  Springer, 2013, p. 26.
-/

public section

noncomputable section

open Finset MeasureTheory Module
open scoped ENNReal
open Matrix.UnitaryGroup (toLinearIsometryEquiv)

namespace TauCeti

variable {d : ℕ}

/-! ### Subspaces and their measurable structure -/

/-- The linear subspaces of $`\mathbb{R}^d`, with the measurable structure of their orthogonal
projections. The Grassmannian $`G(d, k)` is the part of dimension $`k`. -/
def Subspaces (d : ℕ) : Type :=
  Submodule ℝ (EuclideanSpace ℝ (Fin d))

/-- A point of {lean}`Subspaces d` as a submodule. -/
def Subspaces.toSubmodule (L : Subspaces d) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  L

/-- A submodule as a point of {lean}`Subspaces d`. -/
def Subspaces.ofSubmodule (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Subspaces d :=
  L

namespace Subspaces

@[simp]
theorem toSubmodule_ofSubmodule (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (ofSubmodule L).toSubmodule = L :=
  (rfl)

@[simp]
theorem ofSubmodule_toSubmodule (L : Subspaces d) : ofSubmodule L.toSubmodule = L :=
  (rfl)

/-- Two points of {lean}`Subspaces d` are equal when their submodules are. -/
@[ext]
theorem ext {L L' : Subspaces d} (h : L.toSubmodule = L'.toSubmodule) : L = L' :=
  h

/-- The orthogonal projection onto a subspace, as a continuous linear map. -/
def proj (L : Subspaces d) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  L.toSubmodule.starProjection

theorem proj_def (L : Subspaces d) : L.proj = L.toSubmodule.starProjection :=
  (rfl)

/-- The measurable structure on subspaces: the preimages of Borel sets of operators under the
orthogonal projection $`L \mapsto P_L`. -/
instance instMeasurableSpace : MeasurableSpace (Subspaces d) :=
  MeasurableSpace.comap proj inferInstance

theorem measurable_proj : Measurable (proj : Subspaces d → _) :=
  comap_measurable _

/-- A map into {lean}`Subspaces d` is measurable exactly when the orthogonal projection onto its
value is a measurable function. -/
theorem measurable_iff {α : Type*} [MeasurableSpace α] {f : α → Subspaces d} :
    Measurable f ↔ Measurable fun a ↦ (f a).proj := by
  refine ⟨measurable_proj.comp, fun h ↦ ?_⟩
  -- The measurable sets of subspaces are the preimages of Borel sets under `proj`.
  rintro s ⟨t, ht, rfl⟩
  exact h ht

/-- The diagonal of {lean}`Subspaces d × Subspaces d` is measurable: two subspaces are equal exactly
when their orthogonal projections are. In particular singletons of subspaces are measurable. -/
instance instMeasurableEq : MeasurableEq (Subspaces d) := by
  refine ⟨?_⟩
  have h : Set.diagonal (Subspaces d) = {p | p.1.proj = p.2.proj} := by
    ext p
    simp only [Set.mem_diagonal_iff, Set.mem_ofPred_eq, proj_def, Submodule.starProjection_inj]
    exact Subspaces.ext_iff.symm
  rw [h]
  exact measurableSet_eq_fun (measurable_proj.comp measurable_fst)
    (measurable_proj.comp measurable_snd)

end Subspaces

/-! ### Rotations of subspaces -/

/-- The image $`\vartheta L` of a subspace {lean}`L` under the rotation $`\vartheta`. -/
def rotateSubspace (g : Matrix.orthogonalGroup (Fin d) ℝ) (L : Subspaces d) : Subspaces d :=
  .ofSubmodule (L.toSubmodule.map
    ((toLinearIsometryEquiv g).toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _))

theorem rotateSubspace_def (g : Matrix.orthogonalGroup (Fin d) ℝ) (L : Subspaces d) :
    rotateSubspace g L = .ofSubmodule (L.toSubmodule.map
      ((toLinearIsometryEquiv g).toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)) :=
  (rfl)

/-- The submodule of $`\vartheta L` is the image of that of {lean}`L` under the linear isometry of
$`\vartheta`. -/
@[simp]
theorem toSubmodule_rotateSubspace (g : Matrix.orthogonalGroup (Fin d) ℝ) (L : Subspaces d) :
    (rotateSubspace g L).toSubmodule = L.toSubmodule.map
      ((toLinearIsometryEquiv g).toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) := by
  rw [rotateSubspace_def, Subspaces.toSubmodule_ofSubmodule]

/-- A vector lies in $`\vartheta L` exactly when $`\vartheta^{-1} x` lies in {lean}`L`. It is a
{attr}`simp↓` lemma so that it fires before {name}`toSubmodule_rotateSubspace` expands
$`\vartheta L` into an image. -/
@[simp↓]
theorem mem_rotateSubspace_iff {g : Matrix.orthogonalGroup (Fin d) ℝ} {L : Subspaces d}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (rotateSubspace g L).toSubmodule ↔ (toLinearIsometryEquiv g).symm x ∈ L.toSubmodule := by
  rw [toSubmodule_rotateSubspace, Submodule.mem_map_equiv,
    LinearIsometryEquiv.coe_symm_toLinearEquiv]

/-- The identity rotation fixes every subspace. -/
@[simp]
theorem rotateSubspace_one (L : Subspaces d) : rotateSubspace 1 L = L := by
  ext x
  rw [mem_rotateSubspace_iff, ← Matrix.UnitaryGroup.toLinearIsometryEquiv_inv_apply, inv_one,
    map_one, LinearIsometryEquiv.coe_one, id_eq]

/-- Rotating by a product is rotating by the factors in turn:
$`(\vartheta \eta) L = \vartheta (\eta L)`. -/
theorem rotateSubspace_mul (g h : Matrix.orthogonalGroup (Fin d) ℝ) (L : Subspaces d) :
    rotateSubspace (g * h) L = rotateSubspace g (rotateSubspace h L) := by
  ext x
  simp only [mem_rotateSubspace_iff, map_mul, LinearIsometryEquiv.mul_def,
    LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.coe_trans, Function.comp_apply]

/-- A rotation preserves the dimension of a subspace. -/
@[simp]
theorem finrank_rotateSubspace (g : Matrix.orthogonalGroup (Fin d) ℝ) (L : Subspaces d) :
    finrank ℝ (rotateSubspace g L).toSubmodule = finrank ℝ L.toSubmodule := by
  rw [toSubmodule_rotateSubspace, LinearEquiv.finrank_map_eq]

/-- The orthogonal projection onto $`\vartheta L` is $`\vartheta P_L \vartheta^{-1}`. -/
theorem proj_rotateSubspace (g : Matrix.orthogonalGroup (Fin d) ℝ) (L : Subspaces d) :
    (rotateSubspace g L).proj =
      ((toLinearIsometryEquiv g).toContinuousLinearEquiv : _ →L[ℝ] _) ∘L L.proj ∘L
        ((toLinearIsometryEquiv g).symm.toContinuousLinearEquiv : _ →L[ℝ] _) := by
  ext1 x
  simp [Subspaces.proj_def, Submodule.starProjection_map_apply]

/-- The orthogonal complement of $`\vartheta L` is $`\vartheta L^\perp`. -/
theorem rotateSubspace_orthogonal (g : Matrix.orthogonalGroup (Fin d) ℝ) (L : Subspaces d) :
    rotateSubspace g (.ofSubmodule L.toSubmoduleᗮ) =
      .ofSubmodule (rotateSubspace g L).toSubmoduleᗮ := by
  ext1
  simp only [toSubmodule_rotateSubspace, Subspaces.toSubmodule_ofSubmodule,
    Submodule.map_orthogonal_equiv]

/-- *Transitivity*: two subspaces of the same dimension are rotations of each other. -/
theorem exists_rotateSubspace_eq {L L' : Subspaces d}
    (h : finrank ℝ L.toSubmodule = finrank ℝ L'.toSubmodule) :
    ∃ g, rotateSubspace g L = L' := by
  -- Transport the transitivity of the unitary group on the Grassmannian of orthogonal projections.
  obtain ⟨u, hu⟩ := Euclidean.grassmannian.exists_unitary_smul_eq
    (Euclidean.grassmannian.submoduleEquiv ℝ _ _ ⟨L.toSubmodule, h⟩)
    (Euclidean.grassmannian.submoduleEquiv ℝ _ _ ⟨L'.toSubmodule, rfl⟩)
  obtain ⟨g, hg⟩ := toLinearIsometryEquiv.surjective (Unitary.linearIsometryEquiv u)
  refine ⟨g, Subspaces.ext ?_⟩
  have hr := congrArg (fun P : Euclidean.grassmannian ℝ (EuclideanSpace ℝ (Fin d)) _ ↦
    (P : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).range) hu
  simp only [Euclidean.grassmannian.range_coe_smul,
    Euclidean.grassmannian.coe_submoduleEquiv_apply, Submodule.range_starProjection] at hr
  rw [toSubmodule_rotateSubspace, hg, ← hr]
  -- Both linear maps are `x ↦ u x` by definition, as in `Unitary.coe_linearIsometryEquiv_apply`.
  congr 1

/-! ### Coordinate subspaces -/

/-- The span $`L_k` of the first {lean}`k` coordinate vectors: the vectors whose coordinates of
index at least {lean}`k` vanish. For $`k \ge d` it is the whole space. -/
def coordSubspace (d k : ℕ) : Subspaces d :=
  .ofSubmodule (⨅ i : {i : Fin d // k ≤ i.val},
    LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (i : Fin d)))

theorem coordSubspace_def (d k : ℕ) : coordSubspace d k = .ofSubmodule
    (⨅ i : {i : Fin d // k ≤ i.val}, LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) (i : Fin d))) :=
  (rfl)

/-- A vector lies in $`L_k` exactly when its coordinates of index at least {lean}`k` vanish. -/
@[simp]
theorem mem_coordSubspace_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (coordSubspace d k).toSubmodule ↔ ∀ i : Fin d, k ≤ i.val → x i = 0 := by
  simp only [coordSubspace_def, Subspaces.toSubmodule_ofSubmodule, Submodule.mem_iInf,
    LinearMap.mem_ker, PiLp.projₗ_apply, Subtype.forall]

/-- The coordinate subspace $`L_k` has dimension {lean}`min k d`: it is {lean}`k`-dimensional for
$`k \le d` and the whole space for $`k \ge d`. -/
theorem finrank_coordSubspace (d k : ℕ) :
    finrank ℝ (coordSubspace d k).toSubmodule = min k d := by
  -- `L_k` is the kernel of the surjection onto the coordinates of index at least `k`.
  let π : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ({i : Fin d // k ≤ i.val} → ℝ) :=
    LinearMap.pi fun i ↦ EuclideanSpace.projₗ (i : Fin d)
  have hker : LinearMap.ker π = (coordSubspace d k).toSubmodule := by
    rw [LinearMap.ker_pi, coordSubspace_def, Subspaces.toSubmodule_ofSubmodule]
  have hsurj : LinearMap.range π = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y ↦ ⟨WithLp.toLp 2 fun i ↦
      if h : k ≤ i.val then y ⟨i, h⟩ else 0, ?_⟩
    ext i
    simp [π, i.property]
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hsurj, finrank_top, hker, Module.finrank_fintype_fun_eq_card, finrank_euclideanSpace_fin,
    Fintype.card_subtype] at hrn
  have hc : #{i : Fin d | k ≤ i.val} + #{i : Fin d | ¬k ≤ i.val} = d := by
    rw [card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  simp only [not_le, Fin.card_filter_val_lt] at hc
  omega

/-! ### Measurability -/

/-- The rotation action on subspaces is jointly measurable. -/
theorem measurable_uncurry_rotateSubspace :
    Measurable fun p : Matrix.orthogonalGroup (Fin d) ℝ × Subspaces d ↦
      rotateSubspace p.1 p.2 := by
  rw [Subspaces.measurable_iff]
  simp_rw [proj_rotateSubspace]
  -- `P_{ϑ L} = ϑ P_L ϑ⁻¹` is a continuous function of `ϑ` and `P_L`.
  have hc : Continuous fun q : Matrix.orthogonalGroup (Fin d) ℝ ×
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ↦
      ((toLinearIsometryEquiv q.1).toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) ∘L q.2 ∘L
        ((toLinearIsometryEquiv q.1).symm.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
    refine Continuous.clm_comp ?_ (Continuous.clm_comp continuous_snd ?_)
    · exact Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp continuous_fst
    · exact Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_symm.comp continuous_fst
  exact hc.measurable.comp (measurable_fst.prodMk (Subspaces.measurable_proj.comp measurable_snd))

/-- Rotating by a fixed rotation is measurable. -/
theorem measurable_rotateSubspace (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    Measurable (rotateSubspace g) :=
  measurable_uncurry_rotateSubspace.comp (measurable_const.prodMk measurable_id)

/-- Rotating a fixed subspace is measurable in the rotation. -/
theorem measurable_rotateSubspace_const (L : Subspaces d) :
    Measurable fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ rotateSubspace g L :=
  measurable_uncurry_rotateSubspace.comp (measurable_id.prodMk measurable_const)

/-- Orthogonal complementation of subspaces is measurable: $`P_{L^\perp} = 1 - P_L`. -/
theorem Subspaces.measurable_orthogonal :
    Measurable fun L : Subspaces d ↦ ofSubmodule L.toSubmoduleᗮ := by
  rw [measurable_iff]
  simp_rw [proj_def, toSubmodule_ofSubmodule, Submodule.starProjection_orthogonal']
  exact measurable_const.sub measurable_proj

/-- The dimension of a subspace is measurable: it is the trace of the orthogonal projection. -/
theorem Subspaces.measurable_finrank :
    Measurable fun L : Subspaces d ↦ finrank ℝ L.toSubmodule := by
  -- The trace is a linear, hence continuous, function of the operator.
  let T : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] ℝ :=
    LinearMap.trace ℝ _ ∘ₗ ContinuousLinearMap.coeLM ℝ
  convert (T.continuous_of_finiteDimensional.measurable.comp measurable_proj).nat_floor
    using 2 with L
  simp [T, proj_def]

/-- *Measurability*: the rotation action on subspaces (jointly), orthogonal complementation
and the dimension are measurable. -/
theorem measurable_rotateSubspace_orthogonal_finrank :
    Measurable (fun p : Matrix.orthogonalGroup (Fin d) ℝ × Subspaces d ↦
        rotateSubspace p.1 p.2) ∧
      Measurable (fun L : Subspaces d ↦ Subspaces.ofSubmodule L.toSubmoduleᗮ) ∧
      Measurable (fun L : Subspaces d ↦ finrank ℝ L.toSubmodule) :=
  ⟨measurable_uncurry_rotateSubspace, Subspaces.measurable_orthogonal,
    Subspaces.measurable_finrank⟩

/-! ### The Grassmannian measure -/

/-- The *Grassmannian measure* $`\nu_k`: the image of the rotation probability under
$`\vartheta \mapsto \vartheta L_k`. For $`k \le d` it is the rotation-invariant probability on the
Grassmannian $`G(d, k)` ({forward}`TauCeti.grassmannianMeasure_spec`); for $`k \ge d` it is the
Dirac mass at $`\mathbb{R}^d`. -/
def grassmannianMeasure (d k : ℕ) : Measure (Subspaces d) :=
  (rotationMeasure d).map fun g ↦ rotateSubspace g (coordSubspace d k)

theorem grassmannianMeasure_def (d k : ℕ) : grassmannianMeasure d k =
    (rotationMeasure d).map fun g ↦ rotateSubspace g (coordSubspace d k) :=
  (rfl)

instance instIsProbabilityMeasureGrassmannianMeasure (d k : ℕ) :
    IsProbabilityMeasure (grassmannianMeasure d k) := by
  rw [grassmannianMeasure_def]
  infer_instance

/-- For $`k \le d`, the Grassmannian measure $`\nu_k` is carried by the {lean}`k`-dimensional
subspaces. -/
theorem ae_finrank_grassmannianMeasure {k : ℕ} (hk : k ≤ d) :
    ∀ᵐ L ∂grassmannianMeasure d k, finrank ℝ L.toSubmodule = k := by
  have hs : MeasurableSet {L : Subspaces d | finrank ℝ L.toSubmodule = k} :=
    Subspaces.measurable_finrank (measurableSet_singleton k)
  refine (ae_map_iff (measurable_rotateSubspace_const _).aemeasurable hs).2 ?_
  exact .of_forall fun g ↦ by rw [finrank_rotateSubspace, finrank_coordSubspace, min_eq_left hk]

/-- The Grassmannian measure is rotation invariant. -/
theorem map_rotateSubspace_grassmannianMeasure (d k : ℕ) (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    (grassmannianMeasure d k).map (rotateSubspace g) = grassmannianMeasure d k := by
  rw [grassmannianMeasure_def, Measure.map_map (measurable_rotateSubspace g)
    (measurable_rotateSubspace_const _)]
  simp_rw [Function.comp_def, ← rotateSubspace_mul]
  conv_rhs => rw [← map_mul_left_eq_self (rotationMeasure d) g]
  rw [Measure.map_map (measurable_rotateSubspace_const _) (measurable_const_mul g),
    Function.comp_def]

/-- *The Grassmannian measure from any subspace*: for every {lean}`k`-dimensional subspace
{lean}`L`, the image of the rotation probability under $`\vartheta \mapsto \vartheta L` is $`\nu_k`.
-/
theorem map_rotationMeasure_rotateSubspace {k : ℕ} {L : Subspaces d}
    (hL : finrank ℝ L.toSubmodule = k) :
    (rotationMeasure d).map (fun g ↦ rotateSubspace g L) = grassmannianMeasure d k := by
  have hk : k ≤ d := hL ▸ (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  -- `L = η L_k` for a rotation `η`, and `ϑ L = (ϑ η) L_k`.
  obtain ⟨h, rfl⟩ := exists_rotateSubspace_eq (L := coordSubspace d k) (L' := L)
    (by rw [finrank_coordSubspace, min_eq_left hk, hL])
  simp_rw [← rotateSubspace_mul]
  rw [grassmannianMeasure_def]
  conv_rhs => rw [← map_mul_right_eq_self (rotationMeasure d) h]
  rw [Measure.map_map (measurable_rotateSubspace_const _) (measurable_mul_const h),
    Function.comp_def]

/-- Orthogonal complementation carries the Grassmannian measure $`\nu_k` to $`\nu_{d - k}`. For
$`k \ge d`, $`\nu_k` is the Dirac mass at $`\mathbb{R}^d` and $`\nu_{d - k} = \nu_0` is the Dirac
mass at the zero subspace. -/
theorem map_orthogonal_grassmannianMeasure (d k : ℕ) :
    (grassmannianMeasure d k).map (fun L : Subspaces d ↦ Subspaces.ofSubmodule L.toSubmoduleᗮ) =
      grassmannianMeasure d (d - k) := by
  rw [grassmannianMeasure_def, Measure.map_map Subspaces.measurable_orthogonal
    (measurable_rotateSubspace_const _)]
  simp_rw [Function.comp_def, ← rotateSubspace_orthogonal]
  refine map_rotationMeasure_rotateSubspace ?_
  have h := Submodule.finrank_add_finrank_orthogonal (coordSubspace d k).toSubmodule
  rw [finrank_coordSubspace, finrank_euclideanSpace_fin] at h
  rw [Subspaces.toSubmodule_ofSubmodule]
  omega

/-- *The Grassmannian measure*: for $`k \le d`, $`\nu_k` is a rotation-invariant probability carried
by the {lean}`k`-dimensional subspaces, it is the image of the rotation probability under
$`\vartheta \mapsto \vartheta L` for every {lean}`k`-dimensional $`L`, and orthogonal
complementation carries it to $`\nu_{d - k}`. -/
theorem grassmannianMeasure_spec {k : ℕ} (hk : k ≤ d) :
    IsProbabilityMeasure (grassmannianMeasure d k) ∧
      (∀ᵐ L ∂grassmannianMeasure d k, finrank ℝ L.toSubmodule = k) ∧
      (∀ g, (grassmannianMeasure d k).map (rotateSubspace g) = grassmannianMeasure d k) ∧
      (∀ L : Subspaces d, finrank ℝ L.toSubmodule = k →
        (rotationMeasure d).map (fun g ↦ rotateSubspace g L) = grassmannianMeasure d k) ∧
      (grassmannianMeasure d k).map
          (fun L : Subspaces d ↦ Subspaces.ofSubmodule L.toSubmoduleᗮ) =
        grassmannianMeasure d (d - k) :=
  ⟨inferInstance, ae_finrank_grassmannianMeasure hk, map_rotateSubspace_grassmannianMeasure d k,
    fun _ ↦ map_rotationMeasure_rotateSubspace, map_orthogonal_grassmannianMeasure d k⟩

/-- *Uniqueness of the Grassmannian measure*: $`\nu_k` is the only rotation-invariant probability
carried by the {lean}`k`-dimensional subspaces. -/
theorem grassmannianMeasure_unique {k : ℕ} (μ : Measure (Subspaces d)) [IsProbabilityMeasure μ]
    (hμk : ∀ᵐ L ∂μ, finrank ℝ L.toSubmodule = k)
    (hμ : ∀ g, μ.map (rotateSubspace g) = μ) : μ = grassmannianMeasure d k := by
  ext A hA
  have hm : Measurable fun p : Matrix.orthogonalGroup (Fin d) ℝ × Subspaces d ↦
      A.indicator (1 : Subspaces d → ℝ≥0∞) (rotateSubspace p.1 p.2) :=
    (measurable_one.indicator hA).comp measurable_uncurry_rotateSubspace
  -- Average the invariance `μ A = μ (ϑ⁻¹ A)` over the rotations and swap the integrals.
  calc μ A = ∫⁻ g, μ (rotateSubspace g ⁻¹' A) ∂rotationMeasure d := by
        simp_rw [← Measure.map_apply (measurable_rotateSubspace _) hA, hμ, lintegral_const,
          measure_univ, mul_one]
    _ = ∫⁻ g, ∫⁻ L, A.indicator 1 (rotateSubspace g L) ∂μ ∂rotationMeasure d := by
        refine lintegral_congr fun g ↦ ?_
        rw [← lintegral_indicator_one (measurable_rotateSubspace g hA)]
        exact lintegral_congr fun L ↦ by
          rw [← Set.indicator_comp_right (rotateSubspace g), Pi.one_comp]
    _ = ∫⁻ L, ∫⁻ g, A.indicator 1 (rotateSubspace g L) ∂rotationMeasure d ∂μ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ _, grassmannianMeasure d k A ∂μ := by
        refine lintegral_congr_ae (hμk.mono fun L hL ↦ ?_)
        rw [← map_rotationMeasure_rotateSubspace hL,
          Measure.map_apply (measurable_rotateSubspace_const L) hA,
          ← lintegral_indicator_one (measurable_rotateSubspace_const L hA)]
        exact lintegral_congr fun g ↦ by
          rw [← Set.indicator_comp_right (fun g ↦ rotateSubspace g L), Pi.one_comp]
    _ = grassmannianMeasure d k A := by rw [lintegral_const, measure_univ, mul_one]

end TauCeti
