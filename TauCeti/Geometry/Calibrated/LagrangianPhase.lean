/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Calibrated.SpecialLagrangian
public import TauCeti.Geometry.Manifold.Instances.Stiefel.EqualityLocus
public import TauCeti.Geometry.Manifold.Instances.Stiefel.UnitaryGroup
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Complex
import TauCeti.Topology.Grassmannian.FrameQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The oriented Lagrangian Grassmannian of $`\mathbb{C}^n` and its phase

An oriented real $`n`-plane of $`\mathbb{C}^n`, i.e. {forward_lean}`EuclideanSpace ℂ (Fin n)` is
_Lagrangian_ when the symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` vanishes on it. The oriented
Lagrangian planes form a closed, hence compact, subset
{forward_lean}`TauCeti.orientedLagrangianGrassmannian n` of the oriented Grassmannian; the oriented
span of an orthonormal frame is Lagrangian exactly when the frame is unitary.

The holomorphic volume form $`\Omega = dz_1 \land \cdots \land dz_n` has modulus at most one on
every oriented plane, and exactly one on the Lagrangian ones. Its value on an oriented Lagrangian
plane is therefore a point of the unit circle, the *phase* of the plane
({forward}`TauCeti.lagrangianPhase`). The phase is a continuous surjection onto the circle, and
reversing the orientation of a plane negates its phase, that is, adds $`\pi` to its angle.

In terms of unitary matrices: the columns of a unitary matrix $`A` form a unitary frame, whose
oriented span $`A \mathbb{R}^n` is an oriented Lagrangian plane of phase $`\det A`. Every oriented
Lagrangian plane arises in this way, and two unitary matrices give the same oriented plane exactly
when they differ by right multiplication by a real special orthogonal matrix. So, as a set, the
oriented Lagrangian Grassmannian is the orbit space $`U(n)/\operatorname{SO}(n)`, and the phase is
the map induced by the determinant $`U(n) \to U(1)`; its fibre over $`1` is the image of
$`\operatorname{SU}(n)`.

The fibres of the phase are the equality loci of the special Lagrangian forms: an oriented plane is
calibrated by $`\operatorname{Re}(e^{-i\theta} \Omega)` exactly when it is Lagrangian of phase
$`e^{i\theta}`. These are the possible oriented tangent planes of special Lagrangian submanifolds of
phase $`\theta`.

## Main definitions

* {forward_lean}`TauCeti.orientedLagrangianGrassmannian n`: the oriented Lagrangian planes of
  $`\mathbb{C}^n`.
* {forward}`TauCeti.lagrangianPhase`: the phase $`\Omega(v_1, \ldots, v_n)` of an oriented
  Lagrangian plane, for a positively oriented orthonormal frame $`v` of the plane.
* {forward_lean}`TauCeti.unitaryToOrientedLagrangian n`: the map $`A \mapsto A \mathbb{R}^n` from
  $`U(n)` to the oriented Lagrangian planes.

## Main results

* {forward}`TauCeti.ofStiefel_mem_orientedLagrangianGrassmannian_iff_orthonormal`: the oriented span
  of an orthonormal frame is Lagrangian exactly when the frame is unitary.
* {forward}`TauCeti.norm_orientedValue_standardComplexVolume_eq_one_iff`: an oriented plane is
  Lagrangian exactly when $`\Omega` has modulus one on it.
* {forward}`TauCeti.continuous_lagrangianPhase`, {forward}`TauCeti.lagrangianPhase_neg` and
  {forward}`TauCeti.lagrangianPhase_surjective`: the phase is a continuous surjection onto the
  circle, and reversing orientation negates it.
* {forward}`TauCeti.mem_equalityLocus_standardSpecialLagrangianForm_iff`: the equality planes of the
  special Lagrangian form of phase $`\theta` are the oriented Lagrangian planes of phase
  $`e^{i\theta}`.
* {forward}`TauCeti.coe_lagrangianPhase_unitaryToOrientedLagrangian`: the phase of $`A \mathbb{R}^n`
  is $`\det A`.
* {forward}`TauCeti.unitaryToOrientedLagrangian_surjective` and
  {forward}`TauCeti.unitaryToOrientedLagrangian_eq_iff`: the continuous map
  $`A \mapsto A \mathbb{R}^n` from $`U(n)` onto the oriented Lagrangian planes has the cosets of
  $`\operatorname{SO}(n)` as fibres.

## References

* R. Harvey and H. B. Lawson, _Calibrated geometries_, Acta Math. 148 (1982), §III.1.
* D. Joyce, _Lectures on special Lagrangian geometry_, in _Global Theory of Minimal Surfaces_,
  Clay Math. Proc. 2, AMS, 2005, Proposition 2.3.
* R. C. McLean, _Deformations of calibrated submanifolds_, Comm. Anal. Geom. 6 (1998), 705–747,
  Lemma 3.1.
-/

public section

noncomputable section

open Module TauCeti TauCeti.OrientedGrassmannian ContinuousAlternatingMap
open scoped InnerProductSpace

namespace TauCeti

open Matrix.UnitaryGroup

variable {n : ℕ}

/-! ### The oriented Lagrangian Grassmannian -/

variable (n) in
/-- The *oriented Lagrangian Grassmannian* of $`\mathbb{C}^n`: the oriented real {lean}`n`-planes on
which the symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` vanishes.
-/
def orientedLagrangianGrassmannian : Set (OrientedGrassmannian (EuclideanSpace ℂ (Fin n)) n) :=
  {p | (imInnerSymplecticForm (EuclideanSpace ℂ (Fin n))).IsLagrangian p.plane}

theorem mem_orientedLagrangianGrassmannian_iff
    {p : OrientedGrassmannian (EuclideanSpace ℂ (Fin n)) n} :
    p ∈ orientedLagrangianGrassmannian n ↔
      (imInnerSymplecticForm (EuclideanSpace ℂ (Fin n))).IsLagrangian p.plane :=
  Iff.rfl

/-- The oriented span of an orthonormal frame is Lagrangian exactly when
$`\operatorname{Im} \langle v(i), v(j) \rangle_{\mathbb{C}}` vanishes for all $`i` and $`j`. -/
@[simp]
theorem ofStiefel_mem_orientedLagrangianGrassmannian_iff
    {v : stiefel (EuclideanSpace ℂ (Fin n)) n} :
    ofStiefel v ∈ orientedLagrangianGrassmannian n ↔
      ∀ i j, (⟪(v : Fin n → EuclideanSpace ℂ (Fin n)) i,
        (v : Fin n → EuclideanSpace ℂ (Fin n)) j⟫_ℂ).im = 0 := by
  rw [mem_orientedLagrangianGrassmannian_iff, plane_ofStiefel]
  exact isLagrangian_imInnerSymplecticForm_span_iff
    (mem_stiefel_iff.1 v.property).linearIndependent (by simp)

/-- The oriented span of an orthonormal frame is Lagrangian exactly when the frame is unitary. -/
theorem ofStiefel_mem_orientedLagrangianGrassmannian_iff_orthonormal
    {v : stiefel (EuclideanSpace ℂ (Fin n)) n} :
    ofStiefel v ∈ orientedLagrangianGrassmannian n ↔
      Orthonormal ℂ (v : Fin n → EuclideanSpace ℂ (Fin n)) := by
  rw [ofStiefel_mem_orientedLagrangianGrassmannian_iff,
    (mem_stiefel_iff.1 v.property).complex_iff_forall_im_inner_eq_zero]

/-- Reversing the orientation of a plane does not change whether it is Lagrangian. -/
@[simp]
theorem neg_mem_orientedLagrangianGrassmannian_iff
    {p : OrientedGrassmannian (EuclideanSpace ℂ (Fin n)) n} :
    -p ∈ orientedLagrangianGrassmannian n ↔ p ∈ orientedLagrangianGrassmannian n := by
  simp [mem_orientedLagrangianGrassmannian_iff]

/-- The oriented Lagrangian Grassmannian is closed in the oriented Grassmannian. -/
theorem isClosed_orientedLagrangianGrassmannian :
    IsClosed (orientedLagrangianGrassmannian n) := by
  have h : ofStiefel ⁻¹' orientedLagrangianGrassmannian n =
      ⋂ i, ⋂ j, {v : stiefel (EuclideanSpace ℂ (Fin n)) n |
        (⟪(v : Fin n → EuclideanSpace ℂ (Fin n)) i,
          (v : Fin n → EuclideanSpace ℂ (Fin n)) j⟫_ℂ).im = 0} := by
    ext v
    simp
  rw [OrientedGrassmannian.isClosed_iff, h]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
    (Complex.continuous_im.comp (((continuous_apply i).comp continuous_subtypeVal).inner
      ((continuous_apply j).comp continuous_subtypeVal))) continuous_const

/-- The oriented Lagrangian Grassmannian is compact. -/
theorem isCompact_orientedLagrangianGrassmannian [NeZero n] :
    IsCompact (orientedLagrangianGrassmannian n) :=
  isClosed_orientedLagrangianGrassmannian.isCompact

instance [NeZero n] : CompactSpace (orientedLagrangianGrassmannian n) :=
  isCompact_iff_compactSpace.1 isCompact_orientedLagrangianGrassmannian

/-! ### The phase -/

/-- An oriented plane is Lagrangian exactly when the holomorphic volume form $`\Omega` has modulus
one on it. On every oriented plane its modulus is at most one
({forward}`TauCeti.norm_orientedValue_standardComplexVolume_le_one`). -/
theorem norm_orientedValue_standardComplexVolume_eq_one_iff [NeZero n]
    {p : OrientedGrassmannian (EuclideanSpace ℂ (Fin n)) n} :
    ‖(standardComplexVolume n).orientedValue p‖ = 1 ↔ p ∈ orientedLagrangianGrassmannian n := by
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  rw [orientedValue_ofStiefel, norm_standardComplexVolume_apply_eq_one_iff n
    (mem_stiefel_iff.1 v.property), ofStiefel_mem_orientedLagrangianGrassmannian_iff]

/-- The holomorphic volume form $`\Omega` has modulus at most one on every oriented plane. -/
theorem norm_orientedValue_standardComplexVolume_le_one [NeZero n]
    (p : OrientedGrassmannian (EuclideanSpace ℂ (Fin n)) n) :
    ‖(standardComplexVolume n).orientedValue p‖ ≤ 1 := by
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  rw [orientedValue_ofStiefel]
  exact norm_standardComplexVolume_apply_le_one n fun i ↦ ((mem_stiefel_iff.1 v.property).1 i).le

/-- The *phase* of an oriented Lagrangian plane of $`\mathbb{C}^n`: the value
$`\Omega(v_1, \ldots, v_n)` of the holomorphic volume form on a positively oriented orthonormal
frame of the plane, a point of the unit circle. -/
def lagrangianPhase [NeZero n] (p : orientedLagrangianGrassmannian n) : Circle :=
  ⟨(standardComplexVolume n).orientedValue p,
    mem_sphere_zero_iff_norm.2 (norm_orientedValue_standardComplexVolume_eq_one_iff.2 p.property)⟩

/-- The phase of an oriented Lagrangian plane is the value of $`\Omega` on the plane. -/
@[simp]
theorem coe_lagrangianPhase [NeZero n] (p : orientedLagrangianGrassmannian n) :
    (lagrangianPhase p : ℂ) = (standardComplexVolume n).orientedValue p :=
  (rfl)

/-- The phase of the oriented span of a unitary frame is the value of $`\Omega` on the frame. -/
theorem coe_lagrangianPhase_ofStiefel [NeZero n] {v : stiefel (EuclideanSpace ℂ (Fin n)) n}
    (hv : ofStiefel v ∈ orientedLagrangianGrassmannian n) :
    (lagrangianPhase ⟨ofStiefel v, hv⟩ : ℂ) = standardComplexVolume n v := by
  simp

/-- The phase depends continuously on the oriented Lagrangian plane. -/
@[fun_prop]
theorem continuous_lagrangianPhase [NeZero n] : Continuous (lagrangianPhase (n := n)) :=
  continuous_induced_rng.2
    ((standardComplexVolume n).continuous_orientedValue.comp continuous_subtypeVal)

/-- *Reversing orientation adds $`\pi` to the phase*: the plane with the opposite orientation has
the opposite phase. -/
@[simp]
theorem lagrangianPhase_neg [NeZero n] (p : orientedLagrangianGrassmannian n) :
    lagrangianPhase ⟨-(p : OrientedGrassmannian (EuclideanSpace ℂ (Fin n)) n),
      neg_mem_orientedLagrangianGrassmannian_iff.2 p.property⟩ = -lagrangianPhase p :=
  Circle.ext (by simp)

/-- *Special Lagrangian planes are the fibres of the phase.* An oriented plane is an equality plane
of the special Lagrangian form $`\operatorname{Re}(e^{-i\theta} \Omega)` exactly when it is
Lagrangian of phase $`e^{i\theta}`. -/
theorem mem_equalityLocus_standardSpecialLagrangianForm_iff [NeZero n] (θ : ℝ)
    {p : OrientedGrassmannian (EuclideanSpace ℂ (Fin n)) n} :
    p ∈ (standardSpecialLagrangianForm n θ).equalityLocus ↔
      ∃ hp : p ∈ orientedLagrangianGrassmannian n, lagrangianPhase ⟨p, hp⟩ = Circle.exp θ := by
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  have hle : ‖standardComplexVolume n v‖ ≤ 1 := by
    simpa using norm_orientedValue_standardComplexVolume_le_one (ofStiefel v)
  rw [ofStiefel_mem_equalityLocus_iff,
    standardSpecialLagrangianForm_apply_eq_one_iff_standardComplexVolume_eq n θ hle]
  refine ⟨fun h ↦ ⟨norm_orientedValue_standardComplexVolume_eq_one_iff.1 ?_, ?_⟩,
    fun ⟨hp, h⟩ ↦ ?_⟩
  · rw [orientedValue_ofStiefel, h, Complex.norm_exp_ofReal_mul_I]
  · exact Circle.ext (by rw [coe_lagrangianPhase_ofStiefel, h, Circle.coe_exp])
  · rw [← coe_lagrangianPhase_ofStiefel hp, h, Circle.coe_exp]

/-- Every point of the circle is the phase of an oriented Lagrangian plane. -/
theorem lagrangianPhase_surjective [NeZero n] :
    Function.Surjective (lagrangianPhase (n := n)) := by
  intro z
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  obtain ⟨p, hp⟩ := nonempty_equalityLocus
    (norm_standardSpecialLagrangianForm n (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)) θ)
    (NeZero.ne n)
  obtain ⟨hp', h⟩ := (mem_equalityLocus_standardSpecialLagrangianForm_iff θ).1 hp
  exact ⟨⟨p, hp'⟩, h⟩

/-! ### Unitary matrices -/

/-- The oriented span $`A \mathbb{R}^n` of the columns of a unitary matrix {lean}`A` is Lagrangian.
-/
theorem ofStiefel_columnFrame_mem_orientedLagrangianGrassmannian
    (A : Matrix.unitaryGroup (Fin n) ℂ) :
    ofStiefel (columnFrame A) ∈ orientedLagrangianGrassmannian n :=
  ofStiefel_mem_orientedLagrangianGrassmannian_iff_orthonormal.2 (orthonormal_columnFrame A)

/-- The holomorphic volume form takes the value $`\det A` on the columns of a unitary matrix
{lean}`A`. -/
@[simp]
theorem standardComplexVolume_columnFrame (A : Matrix.unitaryGroup (Fin n) ℂ) :
    standardComplexVolume n (columnFrame A) = (A : Matrix (Fin n) (Fin n) ℂ).det := by
  have h : (columnFrame A : Fin n → EuclideanSpace ℂ (Fin n)) =
      (toLinearIsometryEquiv A).toLinearIsometry.toLinearMap ∘
        EuclideanSpace.basisFun (Fin n) ℂ := by
    funext j
    simp
  rw [h, standardComplexVolume_comp_linearMap, det_toLinearIsometryEquiv,
    standardComplexVolume_basisFun, mul_one]

variable (n) in
/-- The map $`A \mapsto A \mathbb{R}^n` from the unitary group $`U(n)` to the oriented Lagrangian
Grassmannian: a unitary matrix goes to the oriented span of its columns. -/
def unitaryToOrientedLagrangian :
    Matrix.unitaryGroup (Fin n) ℂ → orientedLagrangianGrassmannian n :=
  fun A ↦ ⟨ofStiefel (columnFrame A), ofStiefel_columnFrame_mem_orientedLagrangianGrassmannian A⟩

/-- The plane $`A \mathbb{R}^n` is the oriented span of the columns of {lean}`A`. -/
@[simp]
theorem coe_unitaryToOrientedLagrangian (A : Matrix.unitaryGroup (Fin n) ℂ) :
    (unitaryToOrientedLagrangian n A : OrientedGrassmannian (EuclideanSpace ℂ (Fin n)) n) =
      ofStiefel (columnFrame A) :=
  (rfl)

/-- The plane $`A \mathbb{R}^n` depends continuously on the unitary matrix $`A`. -/
@[fun_prop]
theorem continuous_unitaryToOrientedLagrangian :
    Continuous (unitaryToOrientedLagrangian n) :=
  (continuous_ofStiefel.comp continuous_columnFrame).subtype_mk _

/-- *The phase of $`A \mathbb{R}^n` is $`\det A`.* The phase of the oriented Lagrangian plane
spanned by the columns of a unitary matrix is the determinant of the matrix. -/
theorem coe_lagrangianPhase_unitaryToOrientedLagrangian [NeZero n]
    (A : Matrix.unitaryGroup (Fin n) ℂ) :
    (lagrangianPhase (unitaryToOrientedLagrangian n A) : ℂ) =
      (A : Matrix (Fin n) (Fin n) ℂ).det := by
  rw [unitaryToOrientedLagrangian, coe_lagrangianPhase_ofStiefel,
    standardComplexVolume_columnFrame]

/-- The oriented Lagrangian planes of phase one are the planes $`A \mathbb{R}^n` with {lean}`A`
special unitary. -/
theorem lagrangianPhase_unitaryToOrientedLagrangian_eq_one_iff [NeZero n]
    (A : Matrix.unitaryGroup (Fin n) ℂ) :
    lagrangianPhase (unitaryToOrientedLagrangian n A) = 1 ↔
      (A : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [← Circle.coe_eq_one, coe_lagrangianPhase_unitaryToOrientedLagrangian,
    Matrix.mem_specialUnitaryGroup_iff, and_iff_right A.property]

/-- *Every oriented Lagrangian plane is $`A \mathbb{R}^n` for a unitary matrix $`A`*: the matrix
whose columns are a positively oriented orthonormal frame of the plane. -/
theorem unitaryToOrientedLagrangian_surjective [NeZero n] :
    Function.Surjective (unitaryToOrientedLagrangian n) := by
  rintro ⟨p, hp⟩
  obtain ⟨v, rfl⟩ := ofStiefel_surjective p
  have hv := ofStiefel_mem_orientedLagrangianGrassmannian_iff_orthonormal.1 hp
  let f : finiteOrthonormalFrame ℂ n n := ⟨fun j ↦ ((v : Fin n → EuclideanSpace ℂ (Fin n)) j).ofLp,
    by simpa using hv⟩
  refine ⟨(finiteOrthonormalFrame.unitaryHomeomorph ℂ n).symm f,
    Subtype.ext (congrArg ofStiefel (Subtype.ext (funext fun j ↦ ?_)))⟩
  ext i
  simp [f]

/-- *The fibres of $`A \mapsto A \mathbb{R}^n` are the cosets of $`\operatorname{SO}(n)`.* Two
unitary matrices span the same oriented Lagrangian plane exactly when one is the other times a real
special orthogonal matrix. -/
theorem unitaryToOrientedLagrangian_eq_iff {A B : Matrix.unitaryGroup (Fin n) ℂ} :
    unitaryToOrientedLagrangian n B = unitaryToOrientedLagrangian n A ↔
      ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
        (B : Matrix (Fin n) (Fin n) ℂ) = A * R.map (algebraMap ℝ ℂ) := by
  rw [← Subtype.coe_inj, coe_unitaryToOrientedLagrangian, coe_unitaryToOrientedLagrangian,
    ofStiefel_eq_ofStiefel_iff]
  -- A real change of frame `w j = ∑ i, R j i • v i` of the columns is right multiplication by
  -- the transpose `Rᵀ`, and `R` is special orthogonal exactly when `Rᵀ` is.
  have key (R : Matrix (Fin n) (Fin n) ℝ) :
      ((columnFrame B : Fin n → EuclideanSpace ℂ (Fin n)) = fun j ↦
        ∑ i, R j i • (columnFrame A : Fin n → EuclideanSpace ℂ (Fin n)) i) ↔
        (B : Matrix (Fin n) (Fin n) ℂ) = A * R.transpose.map (algebraMap ℝ ℂ) := by
    refine ⟨fun h ↦ Matrix.ext fun k j ↦ ?_, fun h ↦ funext fun j ↦ ?_⟩
    · have := congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x k) (congrFun h j)
      simpa [Matrix.mul_apply, mul_comm, Complex.real_smul] using this
    · ext k
      simp [h, Matrix.mul_apply, mul_comm, Complex.real_smul]
  have hT {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
      R.transpose ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hR ⊢
    exact ⟨Matrix.transpose_mem_unitaryGroup_iff.2 hR.1, by rw [Matrix.det_transpose, hR.2]⟩
  refine ⟨fun ⟨R, hR, h⟩ ↦ ⟨R.transpose, hT hR, (key R).1 h⟩, fun ⟨R, hR, h⟩ ↦
    ⟨R.transpose, hT hR, (key R.transpose).2 (by rwa [Matrix.transpose_transpose])⟩⟩

end TauCeti
