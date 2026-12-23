/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.StrictCauchySchwarz
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Skew
import scripts.DocRoles

set_option doc.verso true

/-!
# Oriented Euclidean planes

The quarter turn $`J` ({name}`Orientation.rightAngleRotation`) of an oriented Euclidean plane
carries the first vector of every positively oriented orthonormal basis $`(e_0, e_1)` to the
second, $`J e_0 = e_1`, and hence $`J e_1 = -e_0`. So in any such basis $`J` is the standard
quarter turn,
$`J(z) = \langle z, e_0\rangle e_1 - \langle z, e_1\rangle e_0`
({forward}`Orientation.rightAngleRotation_eq_inner_smul_sub_inner_smul`). The area form
$`\omega(x, y)` is nonzero exactly when $`x` is nonzero and $`y` is not a multiple of $`x`
({forward}`Orientation.areaForm_ne_zero_iff`). A linear map $`S` is symmetric exactly when $`J S` is
skew for $`\omega`
({forward}`Orientation.areaForm_rightAngleRotation_add_areaForm_rightAngleRotation_eq_zero_iff`).

For unit vectors $`a`, $`b` the inner product and the area form $`\omega` are the cosine and the
sine of the angle from $`a` to $`b`: $`\sqrt{1 - \langle a, b\rangle^2} = |\omega(a, b)|`, so
$`\langle a, b\rangle \in (-1, 1)` whenever $`\omega(a, b) \ne 0`.

For a unit vector $`e`, the pair $`(e, J(e))` is a positively oriented orthonormal frame. Every
vector expands in it ({forward}`Orientation.eq_inner_smul_add_inner_smul`, the quarter-turn case of
the expansion in any orthonormal pair of a plane,
{forward}`Orthonormal.eq_inner_smul_add_inner_smul`, whose coordinates satisfy Parseval's identity
{forward}`Orthonormal.inner_sq_add_inner_sq_eq_norm_sq`), an operator is determined by its matrix
entries in it ({forward}`Orientation.ext_inner_frame`), and the trace is the sum of its diagonal
entries ({forward}`Orientation.trace_eq_inner_add_inner`, the quarter-turn case of the same formula
in any orthonormal pair of a plane, {forward}`Orthonormal.trace_eq_inner_add_inner`). Products of
two values of the area form satisfy the Binet–Cauchy identity
$`\omega(a, b)\,\omega(u, v) = \langle a, u\rangle \langle b, v\rangle - \langle a, v\rangle \langle b, u\rangle`
({forward}`Orientation.areaForm_mul_areaForm`). The quarter turn is trace-free
({forward}`Orientation.trace_rightAngleRotation`), and every operator $`A` satisfies
$`J A + A^\dagger J = \operatorname{trace}(A)\, J`
({forward}`Orientation.rightAngleRotation_comp_add_adjoint_comp_eq_trace_smul_rightAngleRotation`).
The skew-adjoint part of $`A` is a multiple of $`J`:
$`A - A^\dagger = -\operatorname{trace}(J A)\, J`
({forward}`Orientation.sub_adjoint_eq_neg_trace_smul_rightAngleRotation`).

On the complex plane, the continuous oriented volume form is normalized on the standard complex
basis $`(1, I)`. On a pair of vectors it is the area form $`dx \land dy`,
$`(v, w) \mapsto \operatorname{Im}(\overline{v} w)`, and every real two-form on $`\mathbb{C}` is a
multiple of it ({forward}`ContinuousAlternatingMap.apply_eq_apply_one_I_mul_im`). So multiplying
both vectors by $`c` scales it by $`|c|^2` ({forward}`ContinuousAlternatingMap.apply_mul_mul`); in
particular it is invariant under multiplication by $`I`
({forward}`ContinuousAlternatingMap.apply_I_mul_I_mul`). Contracting $`(dx \land dy) c` with a
vector $`w` gives the one-form $`(\operatorname{re}(w)\, dy - \operatorname{im}(w)\, dx)\, c`
({forward}`Complex.orientation_volumeFormL_smulRight_curryLeft`).

An orthonormal basis $`b` of a Euclidean plane identifies the plane with $`\mathbb{C}` by
{name}`Complex.isometryOfOrthonormal` applied to $`b`, whose inverse sends $`x` to
$`\langle x, b_0\rangle + i \langle x, b_1\rangle`
({forward}`Complex.isometryOfOrthonormal_symm_apply_eq_mk`), and the complex coordinate so defined
carries the orientation of $`b` to the standard orientation of $`\mathbb{C}`
({forward}`Complex.map_isometryOfOrthonormal_symm_orientation`). This is the hypothesis under which
Mathlib computes the area form, the quarter turn, the Kähler form, the oriented angle and the
rotations of an oriented plane in a complex coordinate ({name}`Orientation.areaForm_map_complex`,
{name}`Orientation.rightAngleRotation_map_complex`, {name}`Orientation.kahler_map_complex`,
{name (scope := "Mathlib.Geometry.Euclidean.Angle.Oriented.Basic")}`Orientation.oangle_map_complex`,
{name (scope := "Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation")}`Orientation.rotation_map_complex`).

Congruence by an operator $`T` multiplies a skew-adjoint operator $`A` of a Euclidean plane by the
determinant, $`T A T^\star = \det T \cdot A`
({forward}`ContinuousLinearMap.mul_mul_star_eq_det_smul`). In an orthonormal basis this is the
identity $`M S M^T = \det M \cdot S` for $`2 \times 2` skew-symmetric matrices
({name}`Matrix.mul_mul_transpose_eq_det_smul_of_transpose_eq_neg_of_diag_eq_zero`). So an orthogonal
transformation commutes with every skew-adjoint operator when it preserves the orientation and
anticommutes with it when it reverses the orientation. A trace-free operator $`A` of a Euclidean
plane satisfies $`\operatorname{trace}(A^\star A A) = 0`
({forward}`ContinuousLinearMap.trace_star_mul_mul_eq_zero`), since $`A^2 = -(\det A) \cdot 1` by the
Cayley–Hamilton theorem; in an orthonormal basis $`(e_i)` this reads
$`\sum_i \langle A(A(e_i)), A(e_i)\rangle = 0`
({forward}`ContinuousLinearMap.sum_inner_apply_apply_eq_zero_of_trace_eq_zero`).
-/

public section

open ComplexConjugate

noncomputable section

namespace Orthonormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product plane, an orthonormal pair $`(e, e')` is an orthonormal basis: every
vector is {lean}`inner ℝ e v • e + inner ℝ e' v • e'`. -/
theorem eq_inner_smul_add_inner_smul {e e' : E} (h : Orthonormal ℝ ![e, e'])
    (hE : Module.finrank ℝ E = 2) (v : E) : v = inner ℝ e v • e + inner ℝ e' v • e' := by
  let b := (basisOfOrthonormalOfCardEqFinrank h (by simp [hE])).toOrthonormalBasis
    (by simpa using h)
  have hv := b.sum_repr' v
  simp only [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
  exact hv.symm

/-- In a real inner product plane, the trace is the sum of the diagonal entries in an orthonormal
pair $`(e, e')`: {lean}`LinearMap.trace ℝ E T = inner ℝ e (T e) + inner ℝ e' (T e')`. -/
theorem trace_eq_inner_add_inner {e e' : E} (h : Orthonormal ℝ ![e, e'])
    (hE : Module.finrank ℝ E = 2) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T = inner ℝ e (T e) + inner ℝ e' (T e') := by
  let b := (basisOfOrthonormalOfCardEqFinrank h (by simp [hE])).toOrthonormalBasis
    (by simpa using h)
  rw [LinearMap.trace_eq_sum_inner T b, Fin.sum_univ_two]
  simp [b]

/-- *Parseval's identity in a plane.* In a real inner product plane, the coordinates of {lean}`v` in
an orthonormal pair $`(e, e')` satisfy $`\langle e, v\rangle^2 + \langle e', v\rangle^2 = \|v\|^2`.
-/
theorem inner_sq_add_inner_sq_eq_norm_sq {e e' : E} (h : Orthonormal ℝ ![e, e'])
    (hE : Module.finrank ℝ E = 2) (v : E) :
    inner ℝ e v ^ 2 + inner ℝ e' v ^ 2 = ‖v‖ ^ 2 := by
  have hv := h.eq_inner_smul_add_inner_smul hE v
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => arg 3; rw [hv]
  simp only [inner_add_right, inner_smul_right]
  rw [real_inner_comm e v, real_inner_comm e' v]
  ring

end Orthonormal

namespace TauCeti

/-- *The direction of the frame coordinates of a vector.* If the coordinates
$`\langle e, v / \|v\|\rangle + \langle e', v / \|v\|\rangle i` of the direction of {lean}`v` in a
pair $`(e, e')` form a unit complex number {lean}`z`, then {lean}`z` is the direction $`c / \|c\|`
of the coordinates $`c = \langle e, v\rangle + \langle e', v\rangle i` of {lean}`v`; in particular
$`\|c\| = \|v\|`. -/
theorem eq_inner_add_inner_mul_I_div_norm_of_norm_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e e' v : E} {z : ℂ} (hz : ‖z‖ = 1)
    (h : z = inner ℝ e (‖v‖⁻¹ • v) + inner ℝ e' (‖v‖⁻¹ • v) * Complex.I) :
    z = ((inner ℝ e v : ℂ) + inner ℝ e' v * Complex.I) /
      ‖(inner ℝ e v : ℂ) + inner ℝ e' v * Complex.I‖ := by
  set c : ℂ := (inner ℝ e v : ℂ) + inner ℝ e' v * Complex.I
  have hzc : z = c / ‖v‖ := by
    rw [h]
    simp only [c, real_inner_smul_right]
    push_cast
    ring
  have hv : ‖v‖ ≠ 0 := fun h ↦ by simp [hzc, h] at hz
  rw [hzc, norm_div, Complex.norm_real, norm_norm, div_eq_one_iff_eq hv] at hz
  rw [hzc, hz]

end TauCeti

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2)) {b : OrthonormalBasis (Fin 2) ℝ E}

/-- The quarter turn of an oriented plane carries the first vector of a positively oriented
orthonormal basis to the second. -/
theorem rightAngleRotation_basis_zero (hb : b.toBasis.orientation = o) :
    o.rightAngleRotation (b 0) = b 1 := by
  have hω : o.areaForm (b 0) (b 1) = 1 := by
    have h : ![b 0, b 1] = b.toBasis := by
      ext i
      fin_cases i <;> simp
    rw [areaForm_to_volumeForm, o.volumeForm_robust b hb, h, Module.Basis.det_self]
  rw [← b.sum_repr' (o.rightAngleRotation (b 0)), Fin.sum_univ_two]
  simp [inner_rightAngleRotation_right, o.areaForm_swap (b 1), hω]

/-- The quarter turn of an oriented plane carries the second vector of a positively oriented
orthonormal basis to the negative of the first. -/
theorem rightAngleRotation_basis_one (hb : b.toBasis.orientation = o) :
    o.rightAngleRotation (b 1) = -b 0 := by
  rw [← o.rightAngleRotation_basis_zero hb, rightAngleRotation_rightAngleRotation]

/-- In a positively oriented orthonormal basis $`(e_0, e_1)`, the quarter turn of an oriented plane
is $`z \mapsto \langle z, e_0\rangle e_1 - \langle z, e_1\rangle e_0`. -/
theorem rightAngleRotation_eq_inner_smul_sub_inner_smul (hb : b.toBasis.orientation = o)
    (z : E) : o.rightAngleRotation z = inner ℝ z (b 0) • b 1 - inner ℝ z (b 1) • b 0 := by
  conv_lhs => rw [← b.sum_repr' z, Fin.sum_univ_two]
  simp [o.rightAngleRotation_basis_zero hb, o.rightAngleRotation_basis_one hb,
    real_inner_comm z, sub_eq_add_neg]

/-- In an oriented plane, {lean}`o.areaForm a x = 0` implies the scaled identity
{lean}`‖a‖ ^ 2 • x = inner ℝ a x • a`, including when $`a = 0`. -/
theorem sq_norm_smul_eq_of_areaForm_eq_zero {a x : E} (h : o.areaForm a x = 0) :
    ‖a‖ ^ 2 • x = inner ℝ a x • a := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_left, ← o.inner_mul_inner_add_areaForm_mul_areaForm,
    h, zero_mul, add_zero]

/-- The area form $`\omega(x, y)` is nonzero exactly when {lean}`x` is nonzero and {lean}`y` is not
a multiple of {lean}`x`. -/
theorem areaForm_ne_zero_iff {x y : E} :
    o.areaForm x y ≠ 0 ↔ x ≠ 0 ∧ ∀ c : ℝ, y ≠ c • x := by
  rw [← TauCeti.abs_real_inner_lt_norm_iff,
    ← pow_lt_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero, sq_abs, mul_pow,
    ← o.inner_sq_add_areaForm_sq x y, lt_add_iff_pos_right, sq_pos_iff]

/-- For unit vectors {lean}`a`, {lean}`b` of an oriented plane,
$`\sqrt{1 - \langle a, b\rangle^2} = |\omega(a, b)|`: the inner product and the area form are the
cosine and the sine of the angle from {lean}`a` to {lean}`b`. -/
theorem sqrt_one_sub_inner_sq_eq_abs_areaForm {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    √(1 - inner ℝ a b ^ 2) = |o.areaForm a b| := by
  have h := o.inner_sq_add_areaForm_sq a b
  rw [ha, hb, one_pow, one_mul] at h
  rw [← Real.sqrt_sq_eq_abs, ← h, add_sub_cancel_left]

/-- Two unit vectors of an oriented plane with nonzero area form are not parallel, so their inner
product lies in $`(-1, 1)`. -/
theorem inner_mem_Ioo_of_areaForm_ne_zero {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : o.areaForm a b ≠ 0) : inner ℝ a b ∈ Set.Ioo (-1) 1 := by
  have hsq := o.inner_sq_add_areaForm_sq a b
  rw [ha, hb, one_pow, one_mul] at hsq
  have hlt : inner ℝ a b ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero h]
  exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt)

/-- *Symmetric maps are the skew maps for the area form, rotated.* A linear map {lean}`S` of an
oriented Euclidean plane is symmetric exactly when $`J S`, for the quarter turn $`J`, is skew for
the area form: $`\omega(J(S(v)), w) + \omega(v, J(S(w))) = 0`. -/
theorem areaForm_rightAngleRotation_add_areaForm_rightAngleRotation_eq_zero_iff
    (S : E →ₗ[ℝ] E) :
    (∀ v w, o.areaForm (o.rightAngleRotation (S v)) w +
        o.areaForm v (o.rightAngleRotation (S w)) = 0) ↔ S.IsSymmetric := by
  -- `ω (J x) y = -⟪x, y⟫` and `ω x (J y) = ⟪x, y⟫`.
  have key (v w : E) : o.areaForm (o.rightAngleRotation (S v)) w +
      o.areaForm v (o.rightAngleRotation (S w)) = inner ℝ v (S w) - inner ℝ (S v) w := by
    rw [areaForm_rightAngleRotation_left, areaForm_rightAngleRotation_right, neg_add_eq_sub]
  simp only [LinearMap.IsSymmetric, key, sub_eq_zero, eq_comm (a := inner ℝ _ (S _))]

section Frame

open Module
open scoped InnerProductSpace

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

local notation "J" => o.rightAngleRotation

/-- The trace in the positively oriented orthonormal frame $`(e, J(e))` of an oriented plane:
$`\operatorname{trace}(T) = \langle e, T(e)\rangle + \langle J(e), T(J(e))\rangle`. -/
theorem trace_eq_inner_add_inner {e : E} (he : ‖e‖ = 1) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E T = ⟪e, T e⟫_ℝ + ⟪J e, T (J e)⟫_ℝ :=
  (TauCeti.orthonormal_self_apply_of_skew_of_sq_neg_id o.inner_rightAngleRotation_swap'
    o.rightAngleRotation_rightAngleRotation he).trace_eq_inner_add_inner Fact.out T

/-- Two linear maps of an oriented plane agree once their matrix entries in the frame $`(e, J(e))`
agree, for any nonzero {lean}`e`. -/
theorem ext_inner_frame {e : E} (he : e ≠ 0) {X Y : E →ₗ[ℝ] E}
    (h : ∀ v ∈ ({e, J e} : Set E), ∀ w ∈ ({e, J e} : Set E), ⟪X v, w⟫_ℝ = ⟪Y v, w⟫_ℝ) :
    X = Y := by
  set b := o.basisRightAngleRotation e he
  refine b.ext fun i ↦ InnerProductSpace.ext_inner_right_basis b fun j ↦ ?_
  have hb : ∀ k, b k ∈ ({e, J e} : Set E) := fun k ↦ by fin_cases k <;> simp [b]
  exact h _ (hb i) _ (hb j)

/-- Every vector of an oriented plane expands in the positively oriented orthonormal frame
$`(e, J(e))`: $`v = \langle e, v\rangle e + \langle J(e), v\rangle J(e)`. -/
theorem eq_inner_smul_add_inner_smul {e : E} (he : ‖e‖ = 1) (v : E) :
    v = ⟪e, v⟫_ℝ • e + ⟪J e, v⟫_ℝ • J e :=
  (TauCeti.orthonormal_self_apply_of_skew_of_sq_neg_id o.inner_rightAngleRotation_swap'
    o.rightAngleRotation_rightAngleRotation he).eq_inner_smul_add_inner_smul Fact.out v

/-- The quarter turn of an oriented plane is trace-free. -/
@[simp]
theorem trace_rightAngleRotation :
    LinearMap.trace ℝ E ((J : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = 0 := by
  simp [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]

/-- *The Binet–Cauchy identity in an oriented plane*:
$`\omega(a, b)\,\omega(u, v) = \langle a, u\rangle \langle b, v\rangle - \langle a, v\rangle \langle b, u\rangle`,
where $`\omega` is the area form. -/
theorem areaForm_mul_areaForm (a b u v : E) :
    o.areaForm a b * o.areaForm u v = ⟪a, u⟫_ℝ * ⟪b, v⟫_ℝ - ⟪a, v⟫_ℝ * ⟪b, u⟫_ℝ := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  have h (w : E) : ∃ s t : ℝ, w = s • e + t • J e := ⟨_, _, o.eq_inner_smul_add_inner_smul he w⟩
  obtain ⟨a₁, a₂, rfl⟩ := h a
  obtain ⟨b₁, b₂, rfl⟩ := h b
  obtain ⟨u₁, u₂, rfl⟩ := h u
  obtain ⟨v₁, v₂, rfl⟩ := h v
  simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, he]
  ring

/-- In an oriented plane, $`J A + A^\dagger J = \operatorname{trace}(A)\, J` for every operator
{lean}`A`. -/
theorem rightAngleRotation_comp_add_adjoint_comp_eq_trace_smul_rightAngleRotation (A : E →L[ℝ] E) :
    (J : E →L[ℝ] E) ∘L A + ContinuousLinearMap.adjoint A ∘L (J : E →L[ℝ] E) =
      LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) • (J : E →L[ℝ] E) := by
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 :=
    ⟨_, (o.finOrthonormalBasis two_pos Fact.out).orthonormal.1 0⟩
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  rw [o.trace_eq_inner_add_inner he]
  obtain ⟨a, c, h₁⟩ : ∃ a c : ℝ, A e = a • e + c • J e :=
    ⟨_, _, o.eq_inner_smul_add_inner_smul he _⟩
  obtain ⟨b, d, h₂⟩ : ∃ b d : ℝ, A (J e) = b • e + d • J e :=
    ⟨_, _, o.eq_inner_smul_add_inner_smul he _⟩
  refine ContinuousLinearMap.coe_injective (o.ext_inner_frame he0 ?_)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  simp [ContinuousLinearMap.adjoint_inner_left, h₁, h₂, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, he, real_inner_comm e (J e)]

/-- *The skew-adjoint part of an operator of an oriented plane is a multiple of the quarter turn*:
$`A - A^\dagger = -\operatorname{trace}(J A)\, J`. In the frame $`(e, J(e))` the coefficient
$`-\operatorname{trace}(J A) = \langle J(e), A(e)\rangle - \langle e, A(J(e))\rangle` is the
difference of the off-diagonal entries of {lean}`A`. -/
theorem sub_adjoint_eq_neg_trace_smul_rightAngleRotation (A : E →L[ℝ] E) :
    A - ContinuousLinearMap.adjoint A =
      -LinearMap.trace ℝ E ((J : E →L[ℝ] E) ∘L A : E →L[ℝ] E) • (J : E →L[ℝ] E) := by
  -- Apply the previous identity to `J A`, using `J J = -1` and `(J A)† J = A†`.
  have h := o.rightAngleRotation_comp_add_adjoint_comp_eq_trace_smul_rightAngleRotation
    ((J : E →L[ℝ] E) ∘L A)
  have hJJ : (J : E →L[ℝ] E) ∘L (J : E →L[ℝ] E) ∘L A = -A := by ext x; simp
  have hadj : ContinuousLinearMap.adjoint ((J : E →L[ℝ] E) ∘L A) ∘L (J : E →L[ℝ] E) =
      ContinuousLinearMap.adjoint A := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
    simp [ContinuousLinearMap.adjoint_inner_right]
  rw [hJJ, hadj, neg_add_eq_sub] at h
  rw [neg_smul, ← h, neg_sub]

end Frame

end Orientation

namespace Complex

open scoped InnerProductSpace in
/-- The complex coordinate of {lean}`x` given by {lean}`Complex.isometryOfOrthonormal b` is
$`\langle x, b_0\rangle + i \langle x, b_1\rangle`. -/
theorem isometryOfOrthonormal_symm_apply_eq_mk {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E) (x : E) :
    (Complex.isometryOfOrthonormal b).symm x = ⟨⟪x, b 0⟫_ℝ, ⟪x, b 1⟫_ℝ⟩ := by
  rw [Complex.isometryOfOrthonormal_symm_apply]
  apply Complex.ext <;> simp [b.coe_toBasis_repr_apply, b.repr_apply_apply, real_inner_comm]

/-- The complex coordinate of a Euclidean plane given by an orthonormal basis {lean}`b`, the inverse
of {lean}`Complex.isometryOfOrthonormal b`, carries the orientation of {lean}`b` to the standard
orientation of $`\mathbb{C}`. -/
theorem map_isometryOfOrthonormal_symm_orientation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 2) ℝ E) :
    Orientation.map (Fin 2) (Complex.isometryOfOrthonormal b).symm.toLinearEquiv
      b.toBasis.orientation = Complex.orientation := by
  rw [← Module.Basis.orientation_map, Complex.orientation]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.isometryOfOrthonormal_symm_apply]

attribute [local instance] Complex.finrank_real_complex_fact

/-- The normalized complex volume form evaluates to one on the basis $`(1, I)`. -/
theorem orientation_volumeFormL_one_I :
    Complex.orientation.volumeFormL ![1, I] = 1 := by
  simpa [coe_basisOneI] using
    Complex.orientation.volumeFormL_apply_orthonormal Complex.orthonormalBasisOneI rfl

/-- The continuous volume form of $`\mathbb{C}` is the area form $`dx \land dy`: on a pair of
vectors $`(v, w)` it is $`\operatorname{Im}(\operatorname{conj}(v) \cdot w)`. -/
theorem orientation_volumeFormL_apply (v : Fin 2 → ℂ) :
    Complex.orientation.volumeFormL v = (conj (v 0) * v 1).im := by
  rw [Orientation.volumeFormL_apply, ← Complex.areaForm, Orientation.areaForm_to_volumeForm]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Contracting the area form $`dx \land dy` of $`\mathbb{C}`, scaled by {lean}`c`, with a vector
{lean}`w` gives the one-form $`(\operatorname{re}(w)\, dy - \operatorname{im}(w)\, dx)\, c`. -/
theorem orientation_volumeFormL_smulRight_curryLeft {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (w : ℂ) :
    (Complex.orientation.volumeFormL.smulRight c).curryLeft w =
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ F 0
        ((w.re • imCLM - w.im • reCLM).smulRight c) := by
  ext v
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.smulRight_apply, Complex.orientation_volumeFormL_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.smulRight_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_im, conj_re, conj_im, neg_mul,
    sub_apply, smul_apply, imCLM_apply, smul_eq_mul, reCLM_apply]
  module

end Complex

namespace ContinuousAlternatingMap

open Complex

/-- Every real two-form on $`\mathbb{C}` is a multiple of the area form $`dx \land dy`: on a pair of
vectors $`(v, w)` it is its value on the basis $`(1, I)` times
$`\operatorname{Im}(\operatorname{conj}(v) \cdot w)`. -/
theorem apply_eq_apply_one_I_mul_im (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 2 → ℂ) :
    α v = α ![1, I] * (conj (v 0) * v 1).im := by
  have h := congrArg (· v) (α.toAlternatingMap.eq_smul_basis_det basisOneI)
  simp only [_root_.smul_apply, coe_toAlternatingMap, coe_basisOneI, smul_eq_mul,
    Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply, coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  simp only [mul_im, conj_re, conj_im]
  ring

/-- Multiplying both vectors by {lean}`c` scales a real two-form on $`\mathbb{C}` by $`|c|^2`:
$`\alpha(c u, c v) = |c|^2 \alpha(u, v)`. -/
theorem apply_mul_mul (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (c u v : ℂ) :
    α ![c * u, c * v] = ‖c‖ ^ 2 * α ![u, v] := by
  rw [apply_eq_apply_one_I_mul_im, apply_eq_apply_one_I_mul_im α ![u, v], ← normSq_eq_norm_sq,
    normSq_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_im, mul_re, conj_re, conj_im]
  ring

/-- Every real two-form on $`\mathbb{C}` is invariant under multiplication by {name}`I`:
$`\alpha(I u, I v) = \alpha(u, v)`. -/
@[simp]
theorem apply_I_mul_I_mul (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (u v : ℂ) :
    α ![I * u, I * v] = α ![u, v] := by
  rw [apply_mul_mul, norm_I, one_pow, one_mul]

/-- A real two-form on $`\mathbb{C}` takes the value $`\alpha(1, I)\, |u|^2` on the pair
$`(u, I u)`. -/
theorem apply_I_mul_eq_apply_one_I_mul_norm_sq (α : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (u : ℂ) :
    α ![u, I * u] = α ![1, I] * ‖u‖ ^ 2 := by
  rw [mul_comm I, mul_comm (α _), ← apply_mul_mul, mul_one]

end ContinuousAlternatingMap

namespace ContinuousLinearMap

open Matrix
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- *Congruence multiplies a skew-adjoint operator of a Euclidean plane by the determinant.* For a
skew-adjoint operator {lean}`A` of a two-dimensional real inner product space and any operator
{lean}`T`, $`T A T^\star = \det T \cdot A`. In particular an orthogonal transformation commutes with
{lean}`A` when it preserves the orientation and anticommutes with it when it reverses the
orientation. -/
theorem mul_mul_star_eq_det_smul (hE : Module.finrank ℝ E = 2) {A : E →L[ℝ] E}
    (hA : A ∈ skewAdjoint (E →L[ℝ] E)) (T : E →L[ℝ] E) : T * A * star T = T.det • A := by
  -- Read both sides as matrices in an orthonormal basis, through the star algebra equivalence
  -- `LinearMap.toMatrixOrthonormal`, where `A` becomes a skew-symmetric `2 × 2` matrix.
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  let φ := LinearMap.toMatrixOrthonormal b
  have hA' : (φ (A : E →ₗ[ℝ] E))ᵀ = -φ (A : E →ₗ[ℝ] E) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      ← map_star φ, ← toLinearMap_star, skewAdjoint.mem_iff.1 hA, toLinearMap_neg, map_neg]
  have hd := Matrix.diag_eq_zero_of_transpose_eq_neg hA' fun x hx ↦ by linarith
  have hT : T.det = (φ T).det := by
    simp [φ, LinearMap.toMatrixOrthonormal_apply, LinearMap.det_toMatrix]
  apply ContinuousLinearMap.coe_injective
  apply EquivLike.injective φ
  simpa only [toLinearMap_mul, toLinearMap_star, toLinearMap_smul, map_mul, map_star, map_smul, hT,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mul_mul_transpose_eq_det_smul_of_transpose_eq_neg_of_diag_eq_zero (φ T) hA' hd

/-- *A trace-free operator of a Euclidean plane*: if {tactic}`trace A = 0` in dimension two, then
$`\operatorname{trace}(A^\star A A) = 0`, as $`A^2 = -(\det A) \cdot 1`. In an orthonormal basis
$`(e_i)` this reads $`\sum_i \langle A(e_i), A(A(e_i))\rangle = 0`, the pointwise cancellation
behind the orthogonality of the convective term and the Laplacian of a planar divergence-free field.
-/
theorem trace_star_mul_mul_eq_zero (hE : Module.finrank ℝ E = 2) {A : E →L[ℝ] E}
    (hA : LinearMap.trace ℝ E A = 0) : LinearMap.trace ℝ E (star A * A * A) = 0 := by
  -- Read the traces as matrix traces in an orthonormal basis, through the star algebra
  -- equivalence `LinearMap.toMatrixOrthonormal`.
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  let φ := LinearMap.toMatrixOrthonormal b
  have htr (T : E →ₗ[ℝ] E) : LinearMap.trace ℝ E T = φ T 0 0 + φ T 1 1 := by
    simp [LinearMap.trace_eq_sum_inner T b, Fin.sum_univ_two, φ,
      LinearMap.toMatrixOrthonormal_apply_apply]
  rw [htr] at hA ⊢
  simp only [toLinearMap_star, map_mul, map_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply]
  have h₁₁ : φ A 1 1 = -φ A 0 0 := by linarith
  rw [h₁₁]
  ring

/-- For a trace-free operator {lean}`A` of a Euclidean plane,
$`\sum_i \langle A(A(e_i)), A(e_i)\rangle = 0` in every orthonormal basis $`(e_i)`: this is
$`\operatorname{trace}(A^\star A A) = 0` ({name}`ContinuousLinearMap.trace_star_mul_mul_eq_zero`)
written in the basis. -/
theorem sum_inner_apply_apply_eq_zero_of_trace_eq_zero {ι : Type*} [Fintype ι]
    (hE : Module.finrank ℝ E = 2) {A : E →L[ℝ] E} (hA : LinearMap.trace ℝ E A = 0)
    (e : OrthonormalBasis ι ℝ E) : ∑ i, ⟪A (A (e i)), A (e i)⟫_ℝ = 0 := by
  have h := trace_star_mul_mul_eq_zero hE hA
  rw [LinearMap.trace_eq_sum_inner _ e] at h
  simpa [star_eq_adjoint, adjoint_inner_right, real_inner_comm] using h

end ContinuousLinearMap
