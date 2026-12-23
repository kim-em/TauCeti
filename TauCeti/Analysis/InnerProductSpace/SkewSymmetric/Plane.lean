/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.TwoDim
import scripts.DocRoles

set_option doc.verso true

/-!
# Skew-symmetric maps of a Euclidean plane

Let $`f` be a skew-symmetric map of a two-dimensional real inner product space. For a nonzero vector
$`x`, $`f(x)` is orthogonal to $`x`, and the two-form $`\langle f(a), b \rangle` is read off from
the components of $`a` and $`b` along $`x` and along $`f(x)`:

$`\|x\|^2 \langle f(a), b \rangle = \langle x, a \rangle \langle f(x), b \rangle - \langle x, b \rangle \langle f(x), a \rangle`

({forward}`TauCeti.norm_sq_mul_inner_apply_of_skew`), which also holds for $`x = 0`. For the quarter
turn of an oriented plane, where $`\langle f(a), b \rangle` is the area form, this is Mathlib's
{name}`Orientation.inner_mul_areaForm_sub`; the statement here chooses no orientation, which suits a
field of complex structures on the fibres of a vector bundle. On the fibres of a Hermitian line,
with $`f = J` and $`x = \alpha` a section, this rewrites the wedge product of the differential
$`ds = 2 \langle \alpha, \nabla\alpha \rangle` of $`s = |\alpha|^2` with the phase form
$`\tau = \langle J(\alpha), \nabla\alpha \rangle / s` as
$`(ds \wedge \tau)(v, w) = 2 \langle J(\nabla_v \alpha), \nabla_w \alpha \rangle`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent")}`CovariantDerivative.IsHermitianLine.cutoffCurrent_apply_pair`).

## Main results

* {forward}`TauCeti.norm_sq_mul_inner_apply_of_skew`: the two-form $`\langle f(a), b \rangle` in the
  frame of a vector $`x`.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- *A skew-symmetric map of a Euclidean plane in the frame of a vector.* Let {lean}`f` be a
skew-symmetric map of a two-dimensional real inner product space. For every vector {lean}`x`,
$`\|x\|^2 \langle f(a), b \rangle = \langle x, a \rangle \langle f(x), b \rangle - \langle x, b \rangle \langle f(x), a \rangle`:
the two-form $`\langle f(a), b \rangle` is read off from the components of {lean}`a` and {lean}`b`
along {lean}`x` and along {lean}`f x`. -/
theorem norm_sq_mul_inner_apply_of_skew (hE : Module.finrank ℝ E = 2) {f : E → E}
    (hf : ∀ x y, inner ℝ (f x) y = -inner ℝ x (f y)) (x a b : E) :
    ‖x‖ ^ 2 * inner ℝ (f a) b =
      inner ℝ x a * inner ℝ (f x) b - inner ℝ x b * inner ℝ (f x) a := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have : Fact (Module.finrank ℝ E = 2) := ⟨hE⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_two
  -- For a unit vector `u`, complete `u` to an orthonormal basis `(u, u')` of the plane; expanding
  -- `a` and `b` in it, the components along `u'` cancel since `⟪f u', u⟫ = -⟪f u, u'⟫`.
  have key : ∀ u : E, ‖u‖ = 1 →
      inner ℝ (f a) b = inner ℝ u a * inner ℝ (f u) b - inner ℝ u b * inner ℝ (f u) a := by
    intro u hu
    set o : Orientation ℝ E (Fin 2) := (Module.finBasisOfFinrankEq ℝ E hE).orientation
    set u' := o.rightAngleRotation u
    have hon := orthonormal_self_apply_of_skew_of_sq_neg_id o.inner_rightAngleRotation_swap'
      o.rightAngleRotation_rightAngleRotation hu
    have ha := hon.eq_inner_smul_add_inner_smul hE a
    have hb := hon.eq_inner_smul_add_inner_smul hE b
    have hmain : inner ℝ (f a) b =
        inner ℝ u a * inner ℝ (f u) b + inner ℝ u' a * inner ℝ (f u') b := by
      rw [hf]
      conv_lhs => rw [ha]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hf u b, hf u' b]
      ring
    have hp : inner ℝ (f u') b = -inner ℝ (f u) u' * inner ℝ u b := by
      conv_lhs => rw [hb]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_apply_self_eq_zero_of_skew hf, hf, real_inner_comm u' (f u)]
      ring
    have hq : inner ℝ (f u) a = inner ℝ (f u) u' * inner ℝ u' a := by
      conv_lhs => rw [ha]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        inner_apply_self_eq_zero_of_skew hf]
      ring
    rw [hmain, hp, hq]
    ring
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [key (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]),
    apply_smul_of_skew hf]
  simp only [real_inner_smul_left]
  field_simp

end TauCeti
