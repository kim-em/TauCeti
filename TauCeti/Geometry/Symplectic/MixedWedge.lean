/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import TauCeti.Geometry.Symplectic.Volume
public import TauCeti.LinearAlgebra.Orientation.Basis
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The four-dimensional mixed-wedge lemma

Let $`E` be a real vector space containing two planes, spanned by $`e_1, f_1` and by $`e_2, f_2` and
oriented by these pairs, and let $`\omega_0` be a two-form that is a product for this splitting: it
pairs the two planes trivially, $`\omega_0(x, y) = 0` for $`x \in \{e_1, f_1\}` and
$`y \in \{e_2, f_2\}`. If $`\omega_0` and a second two-form $`\beta` are both positive on each
plane, $`\omega_0(e_i, f_i) > 0` and $`\beta(e_i, f_i) > 0`, then the four-form
$`\omega_0 \land \beta` is positive on $`(e_1, f_1, e_2, f_2)`
({forward}`ContinuousAlternatingMap.pairedWedge_mul_apply_pos_of_cross_eq_zero`). Its value there is
$`\omega_0(e_1, f_1) \beta(e_2, f_2) + \omega_0(e_2, f_2) \beta(e_1, f_1)`: the other four terms of
the six-term formula {name}`ContinuousAlternatingMap.pairedWedge_mul_apply_two_two` each contain a
value of $`\omega_0` on a pair from different planes. No condition is imposed on $`\beta` across the
planes.

The square of $`\omega_0` is positive there as well, with value
$`2 \omega_0(e_1, f_1) \omega_0(e_2, f_2)`. If also $`\beta^2 > 0` on $`(e_1, f_1, e_2, f_2)`, the
binomial formula
$`(a \omega_0 + b \beta)^2 = a^2 \omega_0^2 + 2 a b \omega_0 \land \beta + b^2 \beta^2` shows that
every form on the segment from $`\omega_0` to $`\beta` has positive square there
({forward}`ContinuousAlternatingMap.wedgePow_two_apply_pos_of_mem_segment`). On a four-dimensional
space the volume criterion {name}`ContinuousAlternatingMap.wedgePow_ne_zero_iff` then makes every
form on that segment nondegenerate
({forward}`ContinuousAlternatingMap.nondegenerate_of_mem_segment`): the linear interpolation from
$`\omega_0` to $`\beta` is a path of linear symplectic forms.

Positivity of a top-degree form is a property of an orientation rather than of a basis: its values
on two bases differ by their change-of-basis determinant. When $`(e_1, f_1, e_2, f_2)` is a basis,
$`\omega_0 \land \beta` and the squares along the segment are therefore positive on every basis
inducing the product orientation
({forward}`ContinuousAlternatingMap.pairedWedge_mul_apply_basis_pos_of_cross_eq_zero` and
{forward}`ContinuousAlternatingMap.wedgePow_two_apply_basis_pos_of_mem_segment`), so these
conclusions are unchanged by orientation-preserving linear changes of coordinates. Pulling all forms
back along a linear map commutes with the wedge
({name}`ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap`), so the statements may
equally be read for the pullbacks along a linear map of the vectors.

This is the pointwise linear algebra of the interpolation step in Gromov's recognition of the
standard symplectic structures on $`\mathbb{R}^4` and on $`S^2 \times S^2`: for an
orientation-preserving map $`F` whose differential carries the two coordinate planes to positive
symplectic planes of $`\omega`, so that also $`(F^* \omega)^2 > 0`, the forms
$`(1 - t) \omega_0 + t F^* \omega` are symplectic. This nondegeneracy is the pointwise input to
Moser's argument along that path, which further needs the forms to be cohomologous and the resulting
time-dependent vector field to integrate, for instance by compactness or compact support of the
deformation.

## Main results

* {forward}`ContinuousAlternatingMap.pairedWedge_mul_apply_of_cross_eq_zero`: the value of
  $`\omega_0 \land \beta` on $`(e_1, f_1, e_2, f_2)` for a product form $`\omega_0`.
* {forward}`ContinuousAlternatingMap.pairedWedge_mul_apply_pos_of_cross_eq_zero`: the mixed-wedge
  lemma, $`\omega_0 \land \beta > 0`.
* {forward}`ContinuousAlternatingMap.apply_add_apply_eq_of_cross_eq_zero`: the Kähler component
  $`\beta(e_1, f_1) + \beta(e_2, f_2)` of a two-form is the same in every quadruple on which
  $`\omega_0` takes the standard values $`\omega_0(e_1, f_1) = \omega_0(e_2, f_2) = 1`, in dimension
  four.
* {forward}`ContinuousAlternatingMap.wedgePow_two_apply_of_cross_eq_zero`: the value of
  $`\omega_0^2`.
* {forward}`ContinuousAlternatingMap.wedgePow_two_apply_pos_of_mem_segment`: positivity of the
  squares along the segment from $`\omega_0` to $`\beta`.
* {forward}`ContinuousAlternatingMap.nondegenerate_of_mem_segment`: nondegeneracy of every form on
  that segment, in dimension four.
* {forward}`ContinuousAlternatingMap.pairedWedge_mul_apply_basis_pos_of_cross_eq_zero` and
  {forward}`ContinuousAlternatingMap.wedgePow_two_apply_basis_pos_of_mem_segment`: the same
  positivity on every basis of the product orientation.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Section 9.4.
-/

public section

open Module

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {ω₀ β : E [⋀^Fin 2]→L[ℝ] ℝ} {e₁ f₁ e₂ f₂ : E}

/-- For a two-form {lean}`ω₀` pairing the planes spanned by $`e_1, f_1` and by $`e_2, f_2`
trivially, the four-form $`\omega_0 \land \beta` takes on $`(e_1, f_1, e_2, f_2)` the value
$`\omega_0(e_1, f_1) \beta(e_2, f_2) + \omega_0(e_2, f_2) \beta(e_1, f_1)`, for every two-form
{lean}`β`. -/
theorem pairedWedge_mul_apply_of_cross_eq_zero (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω₀ β
        ![e₁, f₁, e₂, f₂] =
      ω₀ ![e₁, f₁] * β ![e₂, f₂] + ω₀ ![e₂, f₂] * β ![e₁, f₁] := by
  rw [pairedWedge_mul_apply_two_two, h₁, h₂, h₃, h₄]
  ring

/-- *The Kähler component in a symplectic frame.* On a four-dimensional space, let a two-form
{lean}`ω₀` take the standard values on the two quadruples $`(e_1, f_1, e_2, f_2)` and
$`(e_1', f_1', e_2', f_2')`: $`\omega_0(e_1, f_1) = \omega_0(e_2, f_2) = 1` and {lean}`ω₀` vanishes
on the four pairs across the two planes, and likewise for the primed vectors. Then every two-form
{lean}`β` has the same Kähler component $`\beta(e_1, f_1) + \beta(e_2, f_2)` on both quadruples: it
is the ratio of $`\omega_0 \land \beta` to $`\omega_0^2 / 2`, two four-forms whose values on the two
quadruples differ by the same determinant. -/
theorem apply_add_apply_eq_of_cross_eq_zero (hE : finrank ℝ E = 4)
    (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0) (h₃ : ω₀ ![f₁, e₂] = 0)
    (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : ω₀ ![e₁, f₁] = 1) (hω₂ : ω₀ ![e₂, f₂] = 1)
    {e₁' f₁' e₂' f₂' : E} (h₁' : ω₀ ![e₁', e₂'] = 0) (h₂' : ω₀ ![e₁', f₂'] = 0)
    (h₃' : ω₀ ![f₁', e₂'] = 0) (h₄' : ω₀ ![f₁', f₂'] = 0) (hω₁' : ω₀ ![e₁', f₁'] = 1)
    (hω₂' : ω₀ ![e₂', f₂'] = 1) (β : E [⋀^Fin 2]→L[ℝ] ℝ) :
    β ![e₁', f₁'] + β ![e₂', f₂'] = β ![e₁, f₁] + β ![e₂, f₂] := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_eq_succ hE
  let b := finBasisOfFinrankEq ℝ E hE
  -- The values of `ω₀ ∧ β` and `ω₀ ∧ ω₀` on both quadruples, as multiples of their values on `b`.
  have hβ := pairedWedge_mul_apply_of_cross_eq_zero h₁ h₂ h₃ h₄ β
  have hβ' := pairedWedge_mul_apply_of_cross_eq_zero h₁' h₂' h₃' h₄' β
  have hω := pairedWedge_mul_apply_of_cross_eq_zero h₁ h₂ h₃ h₄ ω₀
  have hω' := pairedWedge_mul_apply_of_cross_eq_zero h₁' h₂' h₃' h₄' ω₀
  rw [apply_eq_det_mul _ b] at hβ hβ' hω hω'
  rw [hω₁, hω₂] at hβ hω
  rw [hω₁', hω₂'] at hβ' hω'
  -- The squares are both `2`, so the two quadruples have the same determinant on `b`.
  have hne : pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      ω₀ ω₀ b ≠ 0 := fun h ↦ by norm_num [h] at hω
  have hdet : b.det ![e₁', f₁', e₂', f₂'] = b.det ![e₁, f₁, e₂, f₂] :=
    mul_right_cancel₀ hne (by linarith)
  rw [hdet] at hβ'
  linarith

/-- *The mixed-wedge lemma.* Let {lean}`ω₀` pair the planes spanned by $`e_1, f_1` and by
$`e_2, f_2` trivially and be positive on both, $`\omega_0(e_i, f_i) > 0`. If a two-form {lean}`β` is
positive on both planes as well, then $`\omega_0 \land \beta` is positive on
$`(e_1, f_1, e_2, f_2)`. -/
theorem pairedWedge_mul_apply_pos_of_cross_eq_zero (h₁ : ω₀ ![e₁, e₂] = 0)
    (h₂ : ω₀ ![e₁, f₂] = 0) (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0)
    (hω₁ : 0 < ω₀ ![e₁, f₁]) (hω₂ : 0 < ω₀ ![e₂, f₂]) (hβ₁ : 0 < β ![e₁, f₁])
    (hβ₂ : 0 < β ![e₂, f₂]) :
    0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω₀ β
      ![e₁, f₁, e₂, f₂] := by
  rw [pairedWedge_mul_apply_of_cross_eq_zero h₁ h₂ h₃ h₄]
  positivity

/-- For a two-form {lean}`ω₀` pairing the planes spanned by $`e_1, f_1` and by $`e_2, f_2`
trivially, the square $`\omega_0^2` takes on $`(e_1, f_1, e_2, f_2)` the value
$`2 \omega_0(e_1, f_1) \omega_0(e_2, f_2)`. -/
theorem wedgePow_two_apply_of_cross_eq_zero (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) :
    wedgePow ω₀ 2 ![e₁, f₁, e₂, f₂] = 2 * (ω₀ ![e₁, f₁] * ω₀ ![e₂, f₂]) := by
  rw [wedgePow_two_eq, pairedWedge_mul_apply_of_cross_eq_zero h₁ h₂ h₃ h₄]
  ring

/-- Let {lean}`ω₀` pair the planes spanned by $`e_1, f_1` and by $`e_2, f_2` trivially, and let
{lean}`ω₀` and {lean}`β` both be positive on both planes. If $`\beta^2` is positive on
$`(e_1, f_1, e_2, f_2)`, then so is the square of every two-form on the segment from {lean}`ω₀` to
{lean}`β`. -/
theorem wedgePow_two_apply_pos_of_mem_segment (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : 0 < ω₀ ![e₁, f₁])
    (hω₂ : 0 < ω₀ ![e₂, f₂]) (hβ₁ : 0 < β ![e₁, f₁]) (hβ₂ : 0 < β ![e₂, f₂])
    (hβ : 0 < wedgePow β 2 ![e₁, f₁, e₂, f₂]) {γ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hγ : γ ∈ segment ℝ ω₀ β) :
    0 < wedgePow γ 2 ![e₁, f₁, e₂, f₂] := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hγ
  have hmix := pairedWedge_mul_apply_pos_of_cross_eq_zero h₁ h₂ h₃ h₄ hω₁ hω₂ hβ₁ hβ₂
  have hω : 0 < wedgePow ω₀ 2 ![e₁, f₁, e₂, f₂] := by
    rw [wedgePow_two_apply_of_cross_eq_zero h₁ h₂ h₃ h₄]
    positivity
  rw [wedgePow_two_add, wedgePow_smul, wedgePow_smul, pairedWedge_smul_left,
    pairedWedge_smul_right]
  simp only [add_apply, smul_apply, smul_eq_mul]
  -- All three terms are nonnegative, and the first or the last is positive since `a + b = 1`.
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    nlinarith
  · nlinarith [mul_pos (mul_pos ha' ha') hω, mul_nonneg (mul_nonneg ha hb) hmix.le,
      mul_nonneg (mul_nonneg hb hb) hβ.le]

/-- On a four-dimensional space, let {lean}`ω₀` pair the planes spanned by $`e_1, f_1` and by
$`e_2, f_2` trivially, and let {lean}`ω₀` and {lean}`β` both be positive on both planes. If
$`\beta^2` is positive on $`(e_1, f_1, e_2, f_2)`, then every two-form {lean}`γ` on the segment from
{lean}`ω₀` to {lean}`β` is nondegenerate: the only vector {lean}`v` with $`\gamma(v, w) = 0` for
every $`w` is zero. -/
theorem nondegenerate_of_mem_segment [FiniteDimensional ℝ E] (hE : finrank ℝ E = 4)
    (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0) (h₃ : ω₀ ![f₁, e₂] = 0)
    (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : 0 < ω₀ ![e₁, f₁]) (hω₂ : 0 < ω₀ ![e₂, f₂])
    (hβ₁ : 0 < β ![e₁, f₁]) (hβ₂ : 0 < β ![e₂, f₂]) (hβ : 0 < wedgePow β 2 ![e₁, f₁, e₂, f₂])
    {γ : E [⋀^Fin 2]→L[ℝ] ℝ} (hγ : γ ∈ segment ℝ ω₀ β) (v : E) (hv : ∀ w, γ ![v, w] = 0) :
    v = 0 := by
  refine (wedgePow_ne_zero_iff (n := 2) hE γ).1 (fun h ↦ ?_) v hv
  have hpos := wedgePow_two_apply_pos_of_mem_segment h₁ h₂ h₃ h₄ hω₁ hω₂ hβ₁ hβ₂ hβ hγ
  rw [h] at hpos
  exact lt_irrefl _ hpos

/-- *The mixed-wedge lemma, for an orientation.* Let $`(e_1, f_1, e_2, f_2)` be a basis {lean}`b₀`,
let {lean}`ω₀` pair the planes spanned by $`e_1, f_1` and by $`e_2, f_2` trivially, and let
{lean}`ω₀` and {lean}`β` both be positive on both planes. Then $`\omega_0 \land \beta` is positive
on every basis with the orientation of {lean}`b₀`. -/
theorem pairedWedge_mul_apply_basis_pos_of_cross_eq_zero {b₀ : Basis (Fin 4) ℝ E}
    (hb₀ : ⇑b₀ = ![e₁, f₁, e₂, f₂]) (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : 0 < ω₀ ![e₁, f₁])
    (hω₂ : 0 < ω₀ ![e₂, f₂]) (hβ₁ : 0 < β ![e₁, f₁]) (hβ₂ : 0 < β ![e₂, f₂])
    {b : Basis (Fin 4) ℝ E} (hb : b.orientation = b₀.orientation) :
    0 < pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω₀ β
      b := by
  refine (toAlternatingMap _).apply_pos_of_orientation_eq hb ?_
  rw [coe_toAlternatingMap, hb₀]
  exact pairedWedge_mul_apply_pos_of_cross_eq_zero h₁ h₂ h₃ h₄ hω₁ hω₂ hβ₁ hβ₂

/-- Let $`(e_1, f_1, e_2, f_2)` be a basis {lean}`b₀`, let {lean}`ω₀` pair the planes spanned by
$`e_1, f_1` and by $`e_2, f_2` trivially, and let {lean}`ω₀` and {lean}`β` both be positive on both
planes. If $`\beta^2` is positive on {lean}`b₀`, then the square of every two-form on the segment
from {lean}`ω₀` to {lean}`β` is positive on every basis with the orientation of {lean}`b₀`. -/
theorem wedgePow_two_apply_basis_pos_of_mem_segment {b₀ : Basis (Fin 4) ℝ E}
    (hb₀ : ⇑b₀ = ![e₁, f₁, e₂, f₂]) (h₁ : ω₀ ![e₁, e₂] = 0) (h₂ : ω₀ ![e₁, f₂] = 0)
    (h₃ : ω₀ ![f₁, e₂] = 0) (h₄ : ω₀ ![f₁, f₂] = 0) (hω₁ : 0 < ω₀ ![e₁, f₁])
    (hω₂ : 0 < ω₀ ![e₂, f₂]) (hβ₁ : 0 < β ![e₁, f₁]) (hβ₂ : 0 < β ![e₂, f₂])
    (hβ : 0 < wedgePow β 2 b₀) {γ : E [⋀^Fin 2]→L[ℝ] ℝ} (hγ : γ ∈ segment ℝ ω₀ β)
    {b : Basis (Fin 4) ℝ E} (hb : b.orientation = b₀.orientation) :
    0 < wedgePow γ 2 b := by
  refine (toAlternatingMap (wedgePow γ 2)).apply_pos_of_orientation_eq hb ?_
  rw [coe_toAlternatingMap, hb₀]
  rw [hb₀] at hβ
  exact wedgePow_two_apply_pos_of_mem_segment h₁ h₂ h₃ h₄ hω₁ hω₂ hβ₁ hβ₂ hβ hγ

end ContinuousAlternatingMap
