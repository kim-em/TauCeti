/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
import scripts.DocRoles

set_option doc.verso true

/-!
# Real special orthogonal matrices as Euclidean operators

Over $`\mathbb{R}`, the topological group isomorphism
{name}`TauCeti.matrixUnitaryContinuousMulEquivEuclidean` induced by {name}`Matrix.toEuclideanCLM`
restricts to determinant-one subgroups, identifying the matrix special orthogonal group
{name}`Matrix.specialOrthogonalGroup` of real $`\iota \times \iota` matrices with the
operator-norm special orthogonal group {name}`TauCeti.specialOrthogonalGroup` of
{forward_lean}`EuclideanSpace ℝ ι`.

## Main definitions

* {forward}`TauCeti.matrixSpecialOrthogonalContinuousMulEquivEuclidean`: topological group
  isomorphism between real special orthogonal matrices and
  {name}`TauCeti.specialOrthogonalGroup` of {forward_lean}`EuclideanSpace ℝ ι`.
* {forward}`TauCeti.sphereRotationUnitary`: the rotation {forward_lean}`TauCeti.sphereRotation b y`
  as an orthogonal operator of $`\mathbb{R}^N`, taking $`b` to $`y`
  ({forward}`TauCeti.sphereRotationUnitary_apply_of_ne`) and depending continuously on $`y` away
  from $`-b` ({forward}`TauCeti.continuousOn_sphereRotationUnitary`).

## Main results

* {forward}`Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec`: a real special orthogonal matrix
  acts on {forward_lean}`EuclideanSpace ℝ ι` by matrix-vector multiplication of coordinates.
* {forward}`TauCeti.exists_mem_stabilizer_smul_eq`: in dimension at least three, the rotations
  fixing a vector $`\eta` act transitively on each set
  $`\{x : \langle \eta, x \rangle = a,\ |x| = r\}`. The rotation is a product of two reflections: in
  $`x - y`, which exchanges $`x` and $`y`, and in a nonzero vector orthogonal to $`\eta` and $`y`.
* {forward}`TauCeti.apply_eq_of_inner_eq_of_norm_eq`: consequently, in dimension at least three, a
  function invariant under the rotations fixing $`\eta` takes the same value at two points with the
  same inner product with $`\eta` and the same norm.
-/

public section

noncomputable section

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- Real special orthogonal $`\iota \times \iota` matrices and the special orthogonal operator group
of {lean}`EuclideanSpace ℝ ι` are isomorphic as topological groups via
{name}`Matrix.toEuclideanCLM`. -/
def matrixSpecialOrthogonalContinuousMulEquivEuclidean :
    Matrix.specialOrthogonalGroup ι ℝ ≃ₜ* specialOrthogonalGroup (EuclideanSpace ℝ ι) where
  toFun A :=
    ⟨matrixUnitaryContinuousMulEquivEuclidean ι ℝ ⟨A.val, A.property.1⟩,
      mem_specialOrthogonalGroup_iff.2 <| by
        rw [coe_matrixUnitaryContinuousMulEquivEuclidean, Matrix.det_toEuclideanCLM]
        exact A.property.2⟩
  invFun g :=
    ⟨((matrixUnitaryContinuousMulEquivEuclidean ι ℝ).symm g.val).val,
      ((matrixUnitaryContinuousMulEquivEuclidean ι ℝ).symm g.val).property,
      MonoidHom.mem_mker.2 <| by
        have hg : (g.val : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι).det = 1 :=
          mem_specialOrthogonalGroup_iff.1 g.property
        simpa [coe_matrixUnitaryContinuousMulEquivEuclidean_symm,
          ← Matrix.det_toEuclideanCLM (ι := ι) (𝕜 := ℝ)] using hg⟩
  left_inv A := Subtype.ext <| by
    simpa only [coe_matrixUnitaryContinuousMulEquivEuclidean,
      coe_matrixUnitaryContinuousMulEquivEuclidean_symm] using
      StarAlgEquiv.symm_apply_apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A.val
  right_inv g := Subtype.ext <| Subtype.ext <| by
    simpa only [coe_matrixUnitaryContinuousMulEquivEuclidean,
      coe_matrixUnitaryContinuousMulEquivEuclidean_symm] using
      StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) g.val.val
  map_mul' A B := Subtype.ext <| Subtype.ext <| by
    simp only [Submonoid.coe_mul, Subgroup.coe_mul,
      coe_matrixUnitaryContinuousMulEquivEuclidean]
    exact map_mul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) A.val B.val
  continuous_toFun :=
    ((matrixUnitaryContinuousMulEquivEuclidean ι ℝ).continuous.comp
      (continuous_subtypeVal.subtype_mk fun A ↦ A.property.1)).subtype_mk _
  continuous_invFun :=
    (continuous_subtypeVal.comp
      ((matrixUnitaryContinuousMulEquivEuclidean ι ℝ).symm.continuous.comp
        continuous_subtypeVal)).subtype_mk _

/-- The underlying continuous linear map of
{name}`matrixSpecialOrthogonalContinuousMulEquivEuclidean` is {name}`Matrix.toEuclideanCLM`. -/
@[simp]
theorem coe_matrixSpecialOrthogonalContinuousMulEquivEuclidean
    (A : Matrix.specialOrthogonalGroup ι ℝ) :
    ((matrixSpecialOrthogonalContinuousMulEquivEuclidean ι A :
        unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) =
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A : Matrix ι ι ℝ) :=
  coe_matrixUnitaryContinuousMulEquivEuclidean ⟨A.val, A.property.1⟩

/-- The underlying matrix of {lean}`(matrixSpecialOrthogonalContinuousMulEquivEuclidean ι).symm` is
given by {lean}`(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm`. -/
@[simp]
theorem coe_matrixSpecialOrthogonalContinuousMulEquivEuclidean_symm
    (g : specialOrthogonalGroup (EuclideanSpace ℝ ι)) :
    (((matrixSpecialOrthogonalContinuousMulEquivEuclidean ι).symm g :
        Matrix.specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) =
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm
        ((g : unitary (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) :
          EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  coe_matrixUnitaryContinuousMulEquivEuclidean_symm g.val

/-! ### Rotations taking one unit vector to another -/

section Rotation

open Metric

variable {N : ℕ}

/-- The rotation {lean}`sphereRotation b y` of $`\mathbb{R}^N` taking the unit vector {lean}`b` to
the unit vector $`y \ne -b`, as an orthogonal operator. -/
noncomputable def sphereRotationUnitary (b y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    unitary (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
  (matrixSpecialOrthogonalContinuousMulEquivEuclidean (Fin N) (sphereRotation b y) :
    unitary (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))

/-- {lean}`sphereRotationUnitary b y` is the image of the special orthogonal matrix
{lean}`sphereRotation b y`, so it lies in {name}`TauCeti.specialOrthogonalGroup`. -/
theorem sphereRotationUnitary_def (b y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    sphereRotationUnitary b y =
      (matrixSpecialOrthogonalContinuousMulEquivEuclidean (Fin N) (sphereRotation b y) :
        unitary (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))) :=
  (rfl)

/-- The underlying continuous linear map of {lean}`sphereRotationUnitary b y` is the matrix
{lean}`sphereRotation b y` acting through {name}`Matrix.toEuclideanCLM`. -/
@[simp]
theorem coe_sphereRotationUnitary (b y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    (sphereRotationUnitary b y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ)
        (sphereRotation b y : Matrix (Fin N) (Fin N) ℝ) := by
  rw [sphereRotationUnitary_def, coe_matrixSpecialOrthogonalContinuousMulEquivEuclidean]

/-- The operator {lean}`sphereRotationUnitary b y` takes {lean}`b` to {lean}`y` when $`y \ne -b`. -/
theorem sphereRotationUnitary_apply_of_ne {b y : sphere (0 : EuclideanSpace ℝ (Fin N)) 1}
    (h : y ≠ -b) :
    (sphereRotationUnitary b y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) b =
      y := by
  rw [coe_sphereRotationUnitary,
    ← WithLp.toLp_ofLp (p := 2) (b : EuclideanSpace ℝ (Fin N)), Matrix.toEuclideanCLM_toLp,
    sphereRotation_mulVec h, WithLp.toLp_ofLp]

/-- The operator {forward_lean}`sphereRotationUnitary b y` depends continuously on $`y` away from
$`-b`. -/
theorem continuousOn_sphereRotationUnitary (b : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ContinuousOn (sphereRotationUnitary b) {-b}ᶜ :=
  continuous_subtypeVal.comp_continuousOn
    ((matrixSpecialOrthogonalContinuousMulEquivEuclidean (Fin N)).continuous.comp_continuousOn
      (continuousOn_sphereRotation b))

end Rotation

/-! ### Rotations fixing a vector -/

section Stabilizer

open _root_.Matrix
open scoped InnerProductSpace

/-- A real special orthogonal matrix acts on {lean}`EuclideanSpace ℝ ι` by matrix-vector
multiplication of coordinates. -/
theorem _root_.Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec
    (k : Matrix.specialOrthogonalGroup ι ℝ) (z : EuclideanSpace ℝ ι) :
    k • z = WithLp.toLp 2 ((k : Matrix ι ι ℝ) *ᵥ WithLp.ofLp z) := by
  rw [Submonoid.smul_def, ← WithLp.toLp_ofLp (p := 2) ((k : Matrix ι ι ℝ) • z),
    WithLp.ofLp_smul, Matrix.smul_eq_mulVec]

/-- *The stabilizer of {lean}`η` is transitive on the parallel spheres.* In dimension at least
three, two vectors {lean}`x` and {lean}`y` with the same inner product with {lean}`η` and the same
norm are related by a rotation fixing {lean}`η`. -/
theorem exists_mem_stabilizer_smul_eq (hι : 3 ≤ Fintype.card ι) {η x y : EuclideanSpace ℝ ι}
    (hinner : ⟪η, x⟫_ℝ = ⟪η, y⟫_ℝ) (hnorm : ‖x‖ = ‖y‖) :
    ∃ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η, k • x = y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨1, one_mem _, one_smul _ _⟩
  -- a nonzero vector `w` orthogonal to `η` and `y`, which exists in dimension at least three
  obtain ⟨w, hwK, hw0⟩ := exists_ne_zero_mem_orthogonal_pair (𝕜 := ℝ)
    (by rwa [finrank_euclideanSpace]) η y
  have hwη : ⟪w, η⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hwK η (Submodule.subset_span (by simp))
  have hwy : ⟪w, y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hwK y (Submodule.subset_span (by simp))
  -- the reflection in `v = x - y` exchanges `x` and `y`, as `|x| = |y|`, and fixes `η`
  set v := x - y with hv
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (sub_ne_zero.2 hxy)
  have hvx : ⟪v, v⟫_ℝ = 2 * ⟪v, x⟫_ℝ := by
    have : ⟪x, x⟫_ℝ = ⟪y, y⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
    simp only [hv, inner_sub_left, inner_sub_right, real_inner_comm x y] at this ⊢
    linarith
  have hvη : ⟪v, η⟫_ℝ = 0 := by
    rw [hv, inner_sub_left, real_inner_comm, hinner, real_inner_comm, sub_self]
  have hc : 2 / (WithLp.ofLp w ⬝ᵥ WithLp.ofLp w) * (WithLp.ofLp w ⬝ᵥ WithLp.ofLp w) = 2 :=
    div_mul_cancel₀ _ (by rwa [EuclideanSpace.ofLp_dotProduct_ofLp, inner_self_ne_zero])
  have hd : 2 / (WithLp.ofLp v ⬝ᵥ WithLp.ofLp v) * (WithLp.ofLp v ⬝ᵥ WithLp.ofLp v) = 2 :=
    div_mul_cancel₀ _ (by rwa [EuclideanSpace.ofLp_dotProduct_ofLp])
  have hRv : reflectionMatrix (WithLp.ofLp v) (2 / (WithLp.ofLp v ⬝ᵥ WithLp.ofLp v)) *ᵥ
      WithLp.ofLp x = WithLp.ofLp y := by
    have h1 : 2 / ⟪v, v⟫_ℝ * ⟪v, x⟫_ℝ = 1 := by
      have hvx0 : ⟪v, x⟫_ℝ ≠ 0 := fun h ↦ hvv (by rw [hvx, h, mul_zero])
      rw [hvx]
      field_simp
    rw [reflectionMatrix_mulVec]
    simp only [EuclideanSpace.ofLp_dotProduct_ofLp, h1, one_smul]
    rw [hv, WithLp.ofLp_sub, sub_sub_cancel]
  refine ⟨reflectionPair _ _ _ _ hc hd, ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff, Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec,
      coe_reflectionPair, ← mulVec_mulVec]
    simp only [reflectionMatrix_mulVec, EuclideanSpace.ofLp_dotProduct_ofLp, hvη, hwη, mul_zero,
      zero_smul, sub_zero, WithLp.toLp_ofLp]
  · rw [Matrix.SpecialOrthogonalGroup.smul_eq_toLp_mulVec, coe_reflectionPair, ← mulVec_mulVec,
      hRv, reflectionMatrix_mulVec]
    simp only [EuclideanSpace.ofLp_dotProduct_ofLp, hwy, mul_zero, zero_smul, sub_zero,
      WithLp.toLp_ofLp]

/-- In dimension at least three, a function invariant under the rotations fixing {lean}`η` takes the
same value at two vectors with the same inner product with {lean}`η` and the same norm. -/
theorem apply_eq_of_inner_eq_of_norm_eq {α : Type*} (hι : 3 ≤ Fintype.card ι)
    {η : EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → α}
    (hf : ∀ k ∈ MulAction.stabilizer (Matrix.specialOrthogonalGroup ι ℝ) η, ∀ x, f (k • x) = f x)
    {x y : EuclideanSpace ℝ ι} (hinner : ⟪η, x⟫_ℝ = ⟪η, y⟫_ℝ) (hnorm : ‖x‖ = ‖y‖) :
    f x = f y := by
  obtain ⟨k, hk, rfl⟩ := exists_mem_stabilizer_smul_eq hι hinner hnorm
  exact (hf k hk x).symm

end Stabilizer

end TauCeti
