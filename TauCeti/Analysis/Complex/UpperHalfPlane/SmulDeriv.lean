/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivative of the $`\operatorname{PSL}(2, \mathbb{R})`- and
$`\operatorname{GL}(2, \mathbb{R})`-actions on the upper half-plane

A Möbius transformation of the upper half-plane is holomorphic, with derivative
$`\det g / \operatorname{denom}(g, z)^2` at $`z`, where
{forward_lean (ns := UpperHalfPlane)}`denom g z = c * z + d` is Mathlib's automorphy factor
({name}`UpperHalfPlane.hasStrictDerivAt_smul`). A representative in
$`\operatorname{SL}(2, \mathbb{R})` has determinant $`1`, so the derivative is
{forward_lean (ns := UpperHalfPlane)}`(denom g z ^ 2)⁻¹`; squaring the automorphy factor cancels the
sign ambiguity of the representative, so this depends only on the class in
$`\operatorname{PSL}(2, \mathbb{R})`. That well-defined derivative is
{forward}`Matrix.ProjectiveSpecialLinearGroup.smulDeriv`, the quantity the effective projective
action attaches to a point.

By the chain rule the derivative is a cocycle for the action
({forward}`Matrix.ProjectiveSpecialLinearGroup.smulDeriv_mul`); restricted to the stabilizer of a
point it therefore becomes a character, which is what governs the stabilizers of a discrete
subgroup.

Viewing $`\mathbb{H}` as a real manifold, every $`g \in \operatorname{GL}(2, \mathbb{R})` acts,
antiholomorphically when $`\det g < 0`, with real derivative Mathlib's
{forward_lean}`UpperHalfPlane.smulFDeriv g z`: multiplication by $`\det g/(cz + d)^2`, followed by
complex conjugation when $`\det g < 0`. It multiplies every length by $`|\det g|/|cz + d|^2`, which
is the ratio $`\operatorname{Im}(g \cdot z)/\operatorname{Im} z` by
{name}`UpperHalfPlane.im_smul_eq_div_normSq`.

## Main declarations

* {forward}`Matrix.ProjectiveSpecialLinearGroup.smulDeriv`: the derivative at $`z : \mathbb{H}` of
  the Möbius transformation attached to $`q : \operatorname{PSL}(2, \mathbb{R})`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.hasStrictDerivAt_coe_smul` and
  {forward}`Matrix.ProjectiveSpecialLinearGroup.deriv_coe_smul`: it is the complex derivative of
  that transformation, read through Mathlib's partial inverse {name}`UpperHalfPlane.ofComplex` of
  the inclusion $`\mathbb{H} \to \mathbb{C}`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.deriv_smul_mul_smulDeriv_of_eventuallyEq`: the
  derivative of a function invariant under a Möbius transformation.
* {forward}`UpperHalfPlane.comp_ofComplex_comp_coe_smul_ofComplex`: composing
  {forward_lean (ns := UpperHalfPlane)}`f ∘ ofComplex` with the Möbius transformation
  {forward_lean (ns := UpperHalfPlane)}`fun w ↦ (g : GL (Fin 2) ℝ) • ofComplex w` of $`\mathbb{C}`
  gives $`\tau \mapsto f (g \cdot \tau)` read through
  {forward_lean (ns := UpperHalfPlane)}`ofComplex`.
* {forward}`TauCeti.UpperHalfPlane.contDiffAt_comp_psl_smul`: precomposition with the Möbius
  transformation of $`g \in \operatorname{PSL}(2, \mathbb{R})` preserves regularity of class $`C^n`,
  read through {forward_lean (ns := UpperHalfPlane)}`ofComplex`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.smulDeriv_mul`: the chain rule
  $`(q_1 \cdot q_2)' z = q_1' (q_2 \cdot z) \cdot q_2' z`, and
  {forward}`Matrix.ProjectiveSpecialLinearGroup.smulDeriv_inv` for the inverse.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.norm_smulDeriv_of_smul_eq_self`: the derivative at a
  fixed point is unimodular, so a transformation fixing a point rotates about it.
* {forward}`Matrix.SpecialLinearGroup.conj_denom_eq_inv_of_smul_eq_self`: at a fixed point of
  $`g \in \operatorname{SL}(2, \mathbb{R})` the automorphy factor is unimodular, so its conjugate is
  its inverse.
* {forward}`Matrix.SpecialLinearGroup.sq_add_sq_eq_one_of_smul_eq_self`: the same unimodularity in
  coordinates, $`(g_{10} \operatorname{Re} z + g_{11})^2 + (g_{10} \operatorname{Im} z)^2 = 1`.
* {forward}`Matrix.SpecialLinearGroup.im_smul_vadd_I`: the height formula
  $`\operatorname{Im} (g \cdot (x + i)) = 1 / ((g_{10} x + g_{11})^2 + g_{10}^2)`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.smulDeriv_dilation`: the dilation
  $`z \mapsto \exp s \cdot z` has derivative $`\exp s`.
* {forward}`Matrix.GeneralLinearGroup.tangentSpaceCastModel_mfderiv_smul`: in model coordinates, the
  differential of the action of $`g \in \operatorname{GL}(2, \mathbb{R})` is
  {name}`UpperHalfPlane.smulFDeriv`; its smoothness is
  {name}`TauCeti.UpperHalfPlane.instContMDiffConstSMulGLReal`.
* {forward}`Matrix.GeneralLinearGroup.norm_smulFDeriv_apply` and
  {forward}`Matrix.GeneralLinearGroup.inner_smulFDeriv_apply`:
  {forward_lean}`UpperHalfPlane.smulFDeriv g z` multiplies lengths by
  $`\operatorname{Im}(g \cdot z)/\operatorname{Im} z` and real inner products by
  $`(\operatorname{Im}(g \cdot z)/\operatorname{Im} z)^2`.

## References

* Alan Beardon, _The Geometry of Discrete Groups_, Graduate Texts in Mathematics 91,
  Springer, 1983, Chapter 7.
* Svetlana Katok, _Fuchsian Groups_, Chicago Lectures in Mathematics, University of
  Chicago Press, 1992, §§2.1–2.4.
-/

public section

noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- The automorphy factor changes sign along with its matrix, so squaring it gives a function of
the class in $`\operatorname{PSL}(2, \mathbb{R})`. -/
theorem denom_mapGL_neg (g : SL(2, ℝ)) (z : ℂ) :
    denom (mapGL ℝ (-g)) z = -denom (mapGL ℝ g) z := by
  simp [denom]
  ring

/-- *The automorphy factor at a fixed point is unimodular.* The imaginary part of $`g \cdot z` is
{lean}`im z` divided by the squared modulus of the automorphy factor, so fixing {lean}`z` forces
that modulus to be $`1`. -/
theorem normSq_denom_eq_one_of_smul_eq_self {g : SL(2, ℝ)} {z : ℍ} (hz : g • z = z) :
    Complex.normSq (denom (mapGL ℝ g) (z : ℂ)) = 1 := by
  have him := UpperHalfPlane.im_smul_eq_div_normSq (mapGL ℝ g) z
  have hmapGL : mapGL ℝ g • z = z := by
    rwa [MulAction.compHom_smul_def] at hz
  rw [hmapGL, det_mapGL] at him
  have hne := UpperHalfPlane.normSq_denom_ne_zero (mapGL ℝ g) z.im_ne_zero
  rw [Units.val_one, abs_one, one_mul, eq_div_iff hne] at him
  exact mul_left_cancel₀ z.im_ne_zero (by rw [him, mul_one])

open scoped ComplexConjugate in
/-- At a fixed point the automorphy factor is unimodular
({name}`Matrix.SpecialLinearGroup.normSq_denom_eq_one_of_smul_eq_self`), so its conjugate is its
inverse. -/
theorem conj_denom_eq_inv_of_smul_eq_self {g : SL(2, ℝ)} {z : ℍ} (hz : g • z = z) :
    conj (denom (mapGL ℝ g) (z : ℂ)) = (denom (mapGL ℝ g) (z : ℂ))⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [mul_comm, Complex.mul_conj, normSq_denom_eq_one_of_smul_eq_self hz, Complex.ofReal_one]

/-- At a point {lean}`z` fixed by $`g \in \operatorname{SL}(2, \mathbb{R})`, the automorphy factor
has modulus $`1` ({name}`Matrix.SpecialLinearGroup.normSq_denom_eq_one_of_smul_eq_self`), in
coordinates $`(g_{10} \operatorname{Re} z + g_{11})^2 + (g_{10} \operatorname{Im} z)^2 = 1`. -/
theorem sq_add_sq_eq_one_of_smul_eq_self {g : SL(2, ℝ)} {z : ℍ} (hz : g • z = z) :
    (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 = 1 := by
  have h := normSq_denom_eq_one_of_smul_eq_self hz
  simp [denom, Complex.normSq_apply] at h
  linear_combination h

/-- The height formula at $`x + i`: for $`g \in \operatorname{SL}(2, \mathbb{R})` with lower row
$`(g_{10}, g_{11})`,
$`\operatorname{Im} (g \cdot (x + i)) = 1 / ((g_{10} x + g_{11})^2 + g_{10}^2)`. -/
theorem im_smul_vadd_I (g : SL(2, ℝ)) (x : ℝ) :
    (g • (x +ᵥ UpperHalfPlane.I)).im = 1 / ((g 1 0 * x + g 1 1) ^ 2 + g 1 0 ^ 2) := by
  simp [UpperHalfPlane.im_smul_eq_div_normSq, denom, Complex.normSq_apply, ← mapGL_smul]
  ring

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The derivative at $`z : \mathbb{H}` of the Möbius transformation of the upper half-plane
attached to $`q : \operatorname{PSL}(2, \mathbb{R})`; see
{forward}`Matrix.ProjectiveSpecialLinearGroup.deriv_coe_smul`. On a representative
$`g : \operatorname{SL}(2, \mathbb{R})` it is {forward_lean}`(denom g z ^ 2)⁻¹`, independent of the
representative by {name}`Matrix.SpecialLinearGroup.denom_mapGL_neg`. -/
def smulDeriv (q : PSL(2, ℝ)) (z : ℍ) : ℂ :=
  Quotient.liftOn' q (fun g : SL(2, ℝ) ↦ (denom (mapGL ℝ g) (z : ℂ) ^ 2)⁻¹) <| by
    rintro a b hab
    rw [QuotientGroup.leftRel_apply, mem_center_iff_eq_one_or_eq_neg_one] at hab
    rcases hab with h | h
    · rw [inv_mul_eq_one] at h
      rw [h]
    · have hb : b = -a := by simpa using congrArg (a * ·) h
      subst hb
      rw [Matrix.SpecialLinearGroup.denom_mapGL_neg, neg_sq]

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.SpecialLinearGroup

/-- The derivative of the transformation of a representative, in terms of its automorphy
factor. -/
@[simp]
theorem smulDeriv_coe (g : SL(2, ℝ)) (z : ℍ) :
    Matrix.ProjectiveSpecialLinearGroup.smulDeriv (g : PSL(2, ℝ)) z =
      (denom (mapGL ℝ g) (z : ℂ) ^ 2)⁻¹ := (rfl)

end Matrix.SpecialLinearGroup

namespace Matrix.ProjectiveSpecialLinearGroup

/-- A Möbius transformation of $`\mathbb{H}` has nowhere vanishing derivative. -/
@[simp]
theorem smulDeriv_ne_zero (q : PSL(2, ℝ)) (z : ℍ) : smulDeriv q z ≠ 0 := by
  induction q using QuotientGroup.induction_on with | _ g =>
  simp [denom_ne_zero]

/-- *A Möbius transformation of $`\mathbb{H}` fixing a point is a rotation there*: its derivative at
a fixed point has modulus one. -/
theorem norm_smulDeriv_of_smul_eq_self {q : PSL(2, ℝ)} {z : ℍ} (hz : q • z = z) :
    ‖smulDeriv q z‖ = 1 := by
  induction q using QuotientGroup.induction_on with | _ g =>
  have h := Matrix.SpecialLinearGroup.normSq_denom_eq_one_of_smul_eq_self
    (by rwa [pslMk_smul] at hz)
  rw [Complex.normSq_eq_norm_sq] at h
  rw [smulDeriv_coe, norm_inv, norm_pow, h, inv_one]

/-- The identity transformation has derivative $`1`. -/
@[simp]
theorem smulDeriv_one (z : ℍ) : smulDeriv 1 z = 1 := by
  have h : ((1 : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := map_one (QuotientGroup.mk' _)
  rw [← h, smulDeriv_coe]
  simp

/-- *The chain rule for the $`\operatorname{PSL}(2, \mathbb{R})`-action*: the derivative is a
cocycle. -/
@[simp]
theorem smulDeriv_mul (q₁ q₂ : PSL(2, ℝ)) (z : ℍ) :
    smulDeriv (q₁ * q₂) z = smulDeriv q₁ (q₂ • z) * smulDeriv q₂ z := by
  induction q₁ using QuotientGroup.induction_on with | _ a =>
  induction q₂ using QuotientGroup.induction_on with | _ b =>
  have hmul : ((a : PSL(2, ℝ)) * (b : PSL(2, ℝ))) = ((a * b : SL(2, ℝ)) : PSL(2, ℝ)) :=
    (map_mul (QuotientGroup.mk' _) a b).symm
  have hb : ((b : PSL(2, ℝ)) • z) = (mapGL ℝ b) • z := by
    rw [pslMk_smul]
    rfl
  rw [hmul, smulDeriv_coe, smulDeriv_coe, hb, smulDeriv_coe, map_mul, denom_cocycle_σ,
    σ_eq_refl_of_det_pos (by simp)]
  simp [mul_pow, mul_comm]

/-- The inverse transformation has the inverse derivative at the image point. -/
@[simp]
theorem smulDeriv_inv (q : PSL(2, ℝ)) (z : ℍ) :
    smulDeriv q⁻¹ (q • z) = (smulDeriv q z)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← smulDeriv_mul, inv_mul_cancel, smulDeriv_one]

/-- *{name}`smulDeriv` is the derivative of the Möbius transformation.* The transformation is read
on $`\mathbb{C}` through Mathlib's partial inverse {name}`UpperHalfPlane.ofComplex` of the inclusion
$`\mathbb{H} \to \mathbb{C}`, which is the identity on the upper half-plane and so does not affect
the derivative there. -/
theorem hasStrictDerivAt_coe_smul (q : PSL(2, ℝ)) (z : ℍ) :
    HasStrictDerivAt (fun w : ℂ ↦ ((q • ofComplex w : ℍ) : ℂ)) (smulDeriv q z) (z : ℂ) := by
  induction q using QuotientGroup.induction_on with | _ g =>
  have h := UpperHalfPlane.hasStrictDerivAt_smul (g := mapGL ℝ g) (by simp) z
  have hfun : (fun w : ℂ ↦ (((g : PSL(2, ℝ)) • ofComplex w : ℍ) : ℂ)) =
      fun w : ℂ ↦ ((mapGL ℝ g • ofComplex w : ℍ) : ℂ) := by
    funext w
    rw [pslMk_smul]
    rfl
  rw [hfun, smulDeriv_coe]
  simpa [one_div] using h

/-- The derivative of a Möbius transformation of $`\mathbb{H}`, in the form {name}`deriv`. -/
@[simp]
theorem deriv_coe_smul (q : PSL(2, ℝ)) (z : ℍ) :
    deriv (fun w : ℂ ↦ ((q • ofComplex w : ℍ) : ℂ)) (z : ℂ) = smulDeriv q z :=
  (hasStrictDerivAt_coe_smul q z).hasDerivAt.deriv

/-- *The derivative of an invariant function.* If a function {lean}`W` on $`\mathbb{C}` is unchanged
near {lean}`z` by the Möbius transformation attached to {lean}`q`, read on $`\mathbb{C}` through
{name}`UpperHalfPlane.ofComplex`, then by the chain rule its derivative at {lean}`z` is its
derivative at $`q \cdot z` times {lean}`smulDeriv q z`. (If {lean}`W` is not differentiable at
$`q \cdot z`, then by invariance it is not differentiable at {lean}`z` either, and both sides
vanish.) -/
theorem deriv_smul_mul_smulDeriv_of_eventuallyEq {W : ℂ → ℂ} (q : PSL(2, ℝ)) {z : ℍ}
    (hW : (fun w : ℂ ↦ W ((q • ofComplex w : ℍ) : ℂ)) =ᶠ[nhds (z : ℂ)] W) :
    deriv W ((q • z : ℍ) : ℂ) * smulDeriv q z = deriv W z := by
  by_cases hd : DifferentiableAt ℂ W ((q • z : ℍ) : ℂ)
  · have h := hd.hasDerivAt.comp_of_eq (z : ℂ) (hasStrictDerivAt_coe_smul q z).hasDerivAt
      (by rw [ofComplex_apply])
    rw [← hW.deriv_eq, ← h.deriv, Function.comp_def]
  · have hz : ¬ DifferentiableAt ℂ W (z : ℂ) := fun hz ↦ hd (by
      -- the invariance runs both ways, so `W` is differentiable at `q • z` if it is at `z`
      have hg := (hasStrictDerivAt_coe_smul q⁻¹ (q • z)).hasDerivAt
      have hc := hz.hasDerivAt.comp_of_eq ((q • z : ℍ) : ℂ) hg
        (by rw [ofComplex_apply, inv_smul_smul])
      refine hc.differentiableAt.congr_of_eventuallyEq ?_
      have hW' : ∀ᶠ y in nhds (((q⁻¹ • ofComplex ((q • z : ℍ) : ℂ) : ℍ)) : ℂ),
          W ((q • ofComplex y : ℍ) : ℂ) = W y := by
        rwa [ofComplex_apply, inv_smul_smul]
      filter_upwards [hg.continuousAt.eventually hW',
        isOpen_upperHalfPlaneSet.mem_nhds (q • z).coe_im_pos] with u hu hu'
      simp only [Function.comp_apply]
      rw [ofComplex_apply, smul_inv_smul, ofComplex_apply_of_im_pos hu'] at hu
      rw [ofComplex_apply_of_im_pos hu']
      exact hu)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hz, zero_mul]

-- Not `@[simp]`: `smulDeriv_coe` rewrites the left-hand side first. Use it via `rw`.
/-- The derivative of the dilation $`z \mapsto \exp s \cdot z` is $`\exp s`. -/
theorem smulDeriv_dilation (s : ℝ) (z : ℍ) : smulDeriv (↑(dilation s)) z = Real.exp s := by
  rw [smulDeriv_coe]
  simp only [denom, mapGL_coe_matrix, map_apply_coe, Matrix.map_apply,
    Algebra.algebraMap_self_apply, coe_dilation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero,
    zero_mul, zero_add]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_inj, ← Real.exp_natCast_mul,
    ← Real.exp_neg]
  congr 1
  push_cast
  ring

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.GeneralLinearGroup

open Manifold

open scoped Manifold

/-- In the model coordinates of the inclusion chart, the differential of the action of
$`g \in \operatorname{GL}(2, \mathbb{R})` on $`\mathbb{H}` is Mathlib's real derivative
{lean}`UpperHalfPlane.smulFDeriv g z`. -/
theorem tangentSpaceCastModel_mfderiv_smul (g : GL (Fin 2) ℝ) (z : ℍ)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (g • z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • ·) z v) =
      smulFDeriv g z (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v) := by
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g • · : ℍ → ℍ) z :=
    (contMDiff_const_smul (n := 1) g).mdifferentiableAt one_ne_zero
  rw [hg.tangentSpaceCastModel_mfderiv_apply]
  have hwritten : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z (g • ·) =
      (fun x : ℍ ↦ ((g • x : ℍ) : ℂ)) ∘ (chartAt ℂ z).symm := by
    ext w
    simp [writtenInExtChartAt]
  have hlocal : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z (g • ·)
      =ᶠ[nhds (z : ℂ)] fun w ↦ ↑(g • ofComplex w) := by
    rw [hwritten]
    exact TauCeti.UpperHalfPlane.comp_chartAt_symm_eventuallyEq _ z
  have hchart : extChartAt 𝓘(ℝ, ℂ) z z = (z : ℂ) := by simp
  rw [hchart, hlocal.fderiv_eq, (hasStrictFDerivAt_smul g z).hasFDerivAt.fderiv]

/-- The real derivative of the action of $`g \in \operatorname{GL}(2, \mathbb{R})` multiplies
lengths by $`\operatorname{Im}(g \cdot z)/\operatorname{Im} z`. -/
theorem norm_smulFDeriv_apply (g : GL (Fin 2) ℝ) (z : ℍ) (v : ℂ) :
    ‖smulFDeriv g z v‖ = (g • z).im / z.im * ‖v‖ := by
  have hz := z.im_pos.ne'
  have hd := denom_ne_zero g z
  rw [im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  simp [smulFDeriv, norm_σ, norm_pow, field]

/-- The real derivative of the action of $`g \in \operatorname{GL}(2, \mathbb{R})` multiplies real
inner products by $`(\operatorname{Im}(g \cdot z)/\operatorname{Im} z)^2`. -/
theorem inner_smulFDeriv_apply (g : GL (Fin 2) ℝ) (z : ℍ) (v w : ℂ) :
    inner ℝ (smulFDeriv g z v) (smulFDeriv g z w) = ((g • z).im / z.im) ^ 2 * inner ℝ v w := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    norm_smulFDeriv_apply, norm_smulFDeriv_apply, norm_smulFDeriv_apply]
  ring

end Matrix.GeneralLinearGroup

namespace UpperHalfPlane

/-- Composing {lean}`f ∘ ofComplex` with the Möbius transformation
{forward_lean (ns := UpperHalfPlane)}`fun w ↦ (g : GL (Fin 2) ℝ) • ofComplex w`, read through
{name}`ofComplex`, gives $`\tau \mapsto f (g \cdot \tau)` read through {name}`ofComplex`. -/
theorem comp_ofComplex_comp_coe_smul_ofComplex {g : GL (Fin 2) ℝ} (f : ℍ → ℂ) :
    (f ∘ ofComplex) ∘ (fun w ↦ ((g • ofComplex w : ℍ) : ℂ)) =
      (fun τ ↦ f (g • τ)) ∘ ofComplex := by
  funext w
  simp [ofComplex_apply]

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- If {lean}`f` is $`C^n` at $`g \cdot z`, read through {name}`ofComplex`, then so is
$`\tau \mapsto f (g \cdot \tau)` at {lean}`z`, for every $`g \in \operatorname{PSL}(2, \mathbb{R})`.
-/
theorem contDiffAt_comp_psl_smul {n : WithTop ℕ∞} (g : PSL(2, ℝ)) {f : ℍ → ℂ} {z : ℍ}
    (hf : ContDiffAt ℝ n (f ∘ ofComplex) (g • z : ℍ)) :
    ContDiffAt ℝ n ((fun τ ↦ f (g • τ)) ∘ ofComplex) z := by
  induction g using QuotientGroup.induction_on with | _ a =>
  simp only [pslMk_smul, ← mapGL_smul] at hf ⊢
  rw [← comp_ofComplex_comp_coe_smul_ofComplex]
  refine ContDiffAt.comp (z : ℂ) ?_
    ((analyticAt_smul (g := mapGL ℝ a) (by simp) z).contDiffAt.restrict_scalars ℝ)
  rw [ofComplex_apply]
  exact hf

end TauCeti.UpperHalfPlane
