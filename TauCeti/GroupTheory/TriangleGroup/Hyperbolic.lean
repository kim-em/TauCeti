/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.GroupTheory.TriangleGroup.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Data.Nat.Cast.Order.Field
import TauCeti.GroupTheory.TriangleGroup.Euclidean
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
import scripts.DocRoles

set_option doc.verso true

/-!
# Hyperbolic triangle groups are infinite

For nonzero natural parameters $`a`, $`b`, and $`c`, the triangle group $`\Delta(a, b, c)` is
_hyperbolic_ when $`1/a + 1/b + 1/c < 1`. This file proves that such a group is infinite, by an
explicit representation in $`\operatorname{PSL}(2, \mathbb{R})` in which the commutator of the
generators $`x` and $`y` goes to a hyperbolic element.

Write $`\theta_1 = \pi / a`, $`\theta_2 = \pi / b`, $`\theta_3 = \pi / c`. For real $`t`, the
matrices

$`X = \begin{pmatrix} \cos \theta_1 & \sin \theta_1 \\ -\sin \theta_1 & \cos \theta_1 \end{pmatrix}`,
$`Y = \begin{pmatrix} \cos \theta_2 & e^{t} \sin \theta_2 \\ -e^{-t} \sin \theta_2 & \cos \theta_2 \end{pmatrix}`

({forward_lean}`Matrix.SpecialLinearGroup.conjRotation θ₁ 0` and
{forward_lean}`Matrix.SpecialLinearGroup.conjRotation θ₂ t`) lie in
$`\operatorname{SL}(2, \mathbb{R})`, and have traces $`2 \cos \theta_1` and $`2 \cos \theta_2`, so
their classes in $`\operatorname{PSL}(2, \mathbb{R})` have orders dividing $`a` and $`b`. The trace
of $`Y \cdot X` is $`2 \cos \theta_1 \cos \theta_2 - 2 \cosh t \sin \theta_1 \sin \theta_2`, and the
hyperbolicity of $`(a, b, c)` is exactly what makes

$`\kappa = (\cos \theta_1 \cos \theta_2 + \cos \theta_3) / (\sin \theta_1 \sin \theta_2)`

greater than $`1` ({name}`TauCeti.one_lt_cos_mul_cos_add_cos_div_sin_mul_sin`): as
$`\cos \theta_1 \cos \theta_2 - \sin \theta_1 \sin \theta_2 = -\cos (\pi - \theta_1 - \theta_2)`,
the inequality $`\kappa > 1` says $`\cos (\pi - \theta_1 - \theta_2) < \cos \theta_3`, that is
$`\theta_3 < \pi - \theta_1 - \theta_2`. For $`t = \operatorname{arcosh}(\kappa) > 0` the trace of
$`Y \cdot X` is then $`-2 \cos \theta_3`, so the class of $`Y \cdot X` has order dividing $`c`, and
the universal property of the triangle group gives a homomorphism
{forward (full := TauCeti.TriangleGroup.pslRep)}`pslRep` from $`\Delta(a, b, c)` to
$`\operatorname{PSL}(2, \mathbb{R})`
sending $`x` and $`y` to the classes of $`X` and $`Y`. Finally, by the Fricke trace identity, the
commutator $`X \cdot Y \cdot X^{-1} \cdot Y^{-1}` has trace
$`2 + 4 (\sin \theta_1 \sin \theta_2 \sinh t)^2 > 2`, so its class is a hyperbolic element of
$`\operatorname{PSL}(2, \mathbb{R})` and has infinite order.

Only the infiniteness of the image is proved; neither the faithfulness of the representation nor
the discreteness of its image is claimed.

## Main results

* {forward}`TauCeti.TriangleGroup.pslRep`: for $`2 \le a, b, c` and $`t` with
  $`\cosh t \sin \theta_1 \sin \theta_2 = \cos \theta_1 \cos \theta_2 + \cos \theta_3`, the
  representation from $`\Delta(a, b, c)` to $`\operatorname{PSL}(2, \mathbb{R})`;
  {forward (full := TauCeti.TriangleGroup.pslRep_commutator_x_y)}`pslRep_commutator_x_y` computes
  its value on the commutator of $`x` and $`y`.
* {forward}`TauCeti.TriangleGroup.not_isOfFinOrder_commutator_x_y_of_inv_add_inv_add_inv_lt_one`: if
  $`1/a + 1/b + 1/c < 1` with $`a, b, c` nonzero, then the commutator of $`x` and $`y` has infinite
  order in $`\Delta(a, b, c)`.
* {forward}`TauCeti.TriangleGroup.infinite_of_inv_add_inv_add_inv_lt_one`: the hyperbolic triangle
  groups are infinite.
* {forward}`TauCeti.TriangleGroup.infinite_of_inv_add_inv_add_inv_le_one`: together with the
  Euclidean case, every triangle group with nonzero parameters and $`1/a + 1/b + 1/c \le 1` is
  infinite.

## References

* E. Girondo, G. González-Diez, _Introduction to Compact Riemann Surfaces and Dessins d'Enfants_,
  LMS Student Texts 79, Cambridge University Press, 2012, §2.4 (hyperbolic triangle groups, there
  realized through reflections in the sides of a hyperbolic triangle rather than through the
  matrices used here).
* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of Chicago
  Press, 1992, §2.1 (hyperbolic elements of $`\operatorname{PSL}(2, \mathbb{R})` and their traces).
-/

public section

noncomputable section

open Real Matrix
open scoped commutatorElement MatrixGroups

namespace TauCeti

namespace TriangleGroup

variable {a b c : ℕ}

/-- The representation of the triangle group $`\Delta(a, b, c)` in
$`\operatorname{PSL}(2, \mathbb{R})` sending {name}`x` and {name}`y` to the classes of the
conjugated rotations $`X = \operatorname{conjRotation}(\pi / a, 0)` and
$`Y = \operatorname{conjRotation}(\pi / b, t)`, and {name}`z` to the class of $`(Y \cdot X)^{-1}`.
It requires $`2 \le a, b, c` and
{lean}`cosh t * (sin (π / a) * sin (π / b)) = cos (π / a) * cos (π / b) + cos (π / c)`, which makes
$`Y \cdot X` of trace $`-2 \cos (\pi / c)`; a nonzero such {lean}`t` exists when
$`1/a + 1/b + 1/c < 1`. -/
def pslRep (t : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ht : cosh t * (sin (π / a) * sin (π / b)) = cos (π / a) * cos (π / b) + cos (π / c)) :
    TriangleGroup a b c →* PSL(2, ℝ) :=
  lift (SpecialLinearGroup.conjRotation (π / a) 0 : PSL(2, ℝ))
    (SpecialLinearGroup.conjRotation (π / b) t)
    ((SpecialLinearGroup.conjRotation (π / b) t : PSL(2, ℝ)) *
      SpecialLinearGroup.conjRotation (π / a) 0)⁻¹
    (ProjectiveSpecialLinearGroup.mk_pow_eq_one_of_trace_sq_eq_two_mul_cos_pi_div_sq ha
      (by rw [SpecialLinearGroup.trace_conjRotation]))
    (ProjectiveSpecialLinearGroup.mk_pow_eq_one_of_trace_sq_eq_two_mul_cos_pi_div_sq hb
      (by rw [SpecialLinearGroup.trace_conjRotation]))
    (by
      rw [inv_pow, inv_eq_one, ← QuotientGroup.mk_mul]
      refine ProjectiveSpecialLinearGroup.mk_pow_eq_one_of_trace_sq_eq_two_mul_cos_pi_div_sq hc ?_
      rw [SpecialLinearGroup.trace_conjRotation_mul_conjRotation, mul_assoc 2 (cosh t), ht]
      ring)
    (by group)

variable (t : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
  (ht : cosh t * (sin (π / a) * sin (π / b)) = cos (π / a) * cos (π / b) + cos (π / c))

@[simp]
theorem pslRep_x :
    pslRep t ha hb hc ht (x a b c) = (SpecialLinearGroup.conjRotation (π / a) 0 : PSL(2, ℝ)) :=
  lift_x ..

@[simp]
theorem pslRep_y :
    pslRep t ha hb hc ht (y a b c) = (SpecialLinearGroup.conjRotation (π / b) t : PSL(2, ℝ)) :=
  lift_y ..

@[simp]
theorem pslRep_z :
    pslRep t ha hb hc ht (z a b c) =
      ((SpecialLinearGroup.conjRotation (π / b) t : PSL(2, ℝ)) *
        SpecialLinearGroup.conjRotation (π / a) 0)⁻¹ :=
  lift_z ..

/-- The commutator of {name}`x` and {name}`y` goes to the class of the commutator of the two
conjugated rotations, a matrix of trace
{lean}`2 + 4 * (Real.sin (π / a) * Real.sin (π / b) * Real.sinh t) ^ 2`
({name}`Matrix.SpecialLinearGroup.trace_commutatorElement_conjRotation`). -/
theorem pslRep_commutator_x_y :
    pslRep t ha hb hc ht ⁅x a b c, y a b c⁆ =
      ((⁅SpecialLinearGroup.conjRotation (π / a) 0, SpecialLinearGroup.conjRotation (π / b) t⁆ :
        SL(2, ℝ)) : PSL(2, ℝ)) := by
  simp [commutatorElement_def]

/-- *Hyperbolic triangle groups have elements of infinite order.* If $`1/a + 1/b + 1/c < 1` with
$`a, b, c` nonzero, then the commutator of the generators {name}`x` and {name}`y` of the triangle
group $`\Delta(a, b, c)` has infinite order. The witness is a representation of $`\Delta(a, b, c)`
in $`\operatorname{PSL}(2, \mathbb{R})` sending {name}`x` and {name}`y` to elliptic elements whose
commutator is hyperbolic. -/
theorem not_isOfFinOrder_commutator_x_y_of_inv_add_inv_add_inv_lt_one {a b c : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (h : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1) :
    ¬ IsOfFinOrder ⁅x a b c, y a b c⁆ := by
  have hR : (a : ℝ)⁻¹ + (b : ℝ)⁻¹ + (c : ℝ)⁻¹ < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at this
    exact this
  have ha₀ : (0 : ℝ) ≤ (a : ℝ)⁻¹ := by positivity
  have hb₀ : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
  have hc₀ : (0 : ℝ) ≤ (c : ℝ)⁻¹ := by positivity
  have ha₂ := two_le_of_cast_inv_lt_one (α := ℝ) ha (by linarith)
  have hb₂ := two_le_of_cast_inv_lt_one (α := ℝ) hb (by linarith)
  have hc₂ := two_le_of_cast_inv_lt_one (α := ℝ) hc (by linarith)
  obtain ⟨t, htpos, hcosh⟩ := exists_pos_cosh_mul_sin_mul_sin_eq
    (α := π / a) (β := π / b) (γ := π / c)
    (div_pos pi_pos (Nat.cast_pos.2 (by omega)))
    (div_pos pi_pos (Nat.cast_pos.2 (by omega))) (by positivity) (by
      have := mul_lt_mul_of_pos_left hR pi_pos
      simp only [div_eq_mul_inv]
      linarith)
  have ht : t ≠ 0 := htpos.ne'
  intro hfin
  have hρ := (pslRep t ha₂ hb₂ hc₂ hcosh).isOfFinOrder hfin
  rw [pslRep_commutator_x_y] at hρ
  -- The image of the commutator is the class of a matrix of trace greater than `2`.
  refine ProjectiveSpecialLinearGroup.not_isOfFinOrder_mk_of_two_lt_abs_trace ?_ hρ
  have hs : sin (π / a) * sin (π / b) * sinh t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sin_pi_div_pos (Nat.one_lt_cast.2 ha₂)).ne'
      (sin_pi_div_pos (Nat.one_lt_cast.2 hb₂)).ne') (sinh_ne_zero.2 ht)
  have hs₂ : 0 < (sin (π / a) * sin (π / b) * sinh t) ^ 2 := by positivity
  rw [SpecialLinearGroup.trace_commutatorElement_conjRotation, abs_of_pos (by positivity)]
  linarith

/-- *Hyperbolic triangle groups are infinite.* If $`1/a + 1/b + 1/c < 1` with $`a, b, c` nonzero,
then the triangle group $`\Delta(a, b, c)` is infinite. -/
theorem infinite_of_inv_add_inv_add_inv_lt_one {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1) : Infinite (TriangleGroup a b c) := by
  rw [← not_finite_iff_infinite]
  intro
  exact not_isOfFinOrder_commutator_x_y_of_inv_add_inv_add_inv_lt_one ha hb hc h
    (isOfFinOrder_of_finite _)

/-- *Euclidean and hyperbolic triangle groups are infinite.* If $`1/a + 1/b + 1/c \le 1` with
$`a, b, c` nonzero, then the triangle group $`\Delta(a, b, c)` is infinite. -/
theorem infinite_of_inv_add_inv_add_inv_le_one {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ ≤ 1) : Infinite (TriangleGroup a b c) :=
  h.lt_or_eq.elim (infinite_of_inv_add_inv_add_inv_lt_one ha hb hc)
    (infinite_of_inv_add_inv_add_inv_eq_one ha hb hc)

end TriangleGroup

end TauCeti
