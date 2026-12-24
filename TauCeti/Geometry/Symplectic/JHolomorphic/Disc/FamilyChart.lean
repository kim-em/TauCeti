/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.LinearAlgebra.Complex.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Charts given by a family of pseudoholomorphic discs

Let $`J`, a map assigning to each point of $`V` a continuous $`\mathbb{R}`-linear endomorphism of
$`V`, be an almost complex structure on a real normed space $`V`, written in coordinates, and let
$`N` be a real normed space. A map $`\Phi : \mathbb{C} \times N \to V` is a family of
$`J`-holomorphic discs when every slice $`z \mapsto \Phi (z, w)` solves the Cauchy–Riemann equation
$`\partial_s u + J(u) \partial_t u = 0`. In the local theory of pseudoholomorphic curves in an
almost complex four-manifold (McDuff–Salamon, Appendix E.6, the block normalization of E.6.2), such
a family is built from the discs $`u_x` with centre $`u_x(0) = x`, for $`x` running over a
complement $`N` of the $`J`-complex tangent line spanned by $`\xi_0` and $`J \xi_0`, and with fixed
first jet $`\partial_s u_x(0) = \xi_0`. The family $`\Phi (z, x) = u_x(z)` is then inverted, and in
the coordinates $`\Psi = \Phi^{-1}` the structure $`J` becomes block upper triangular:

$`\Psi_* J = \begin{pmatrix} i & J_3 \\ 0 & J_4 \end{pmatrix}`,  $`J_3(0) = 0`,  $`J_4(0) = i`.

This file proves the statements about the coordinates $`\Psi` that only use that the slices of
$`\Phi` are $`J`-holomorphic, together with the centres and the first jet at the base point. The
discs themselves, and the regularity of $`\Phi`, are inputs.

* *The derivative at a centre.* If $`J(\Phi p)^2 = -1` and the slice through $`p` solves the
  Cauchy–Riemann equation at $`p`, the derivative of $`\Phi` at $`p` is complex linear on the first
  factor: $`D\Phi(i \zeta, 0) = J(\Phi p) D\Phi(\zeta, 0)`
  ({forward}`TauCeti.fderiv_apply_I_mul_mk_zero_of_cauchyRiemann`). When $`V` is a complex space and
  $`J(\Phi p)` is multiplication by $`i`, this is the formula
  $`D\Phi(\zeta, w) = \zeta \xi_0 + D\Phi(0, w)` with $`\xi_0 = \partial_s \Phi(p)`
  ({forward}`TauCeti.fderiv_apply_eq_smul_add_of_cauchyRiemann`); for centres $`\Phi (0, x) = x` the
  second term is $`x` itself.

When the tangent line of the central disc and the derivative of the centre map are complementary,
$`\Phi` restricts to a partial homeomorphism around the base point which is $`C^{\mathcal{l}}` with
$`C^{\mathcal{l}}` inverse
({name (scope := "TauCeti.Analysis.Calculus.InverseFunctionTheorem.Prod")}`ContDiffOn.exists_openPartialHomeomorph_of_bijective_coprod`),
and the derivative of the inverse sends the tangent vectors of the central disc onto the horizontal
line, $`D\Psi(D(\Phi(\cdot, p_2)) \zeta) = (\zeta, 0)`
({name (scope := "TauCeti.Analysis.Calculus.FDeriv.Equiv.Prod")}`OpenPartialHomeomorph.fderiv_symm_apply_fderiv_slice_left_apply`);
both are general facts about maps out of a product, proved in
{module -checked}`TauCeti.Analysis.Calculus.InverseFunctionTheorem.Prod` and
{module -checked}`TauCeti.Analysis.Calculus.FDeriv.Equiv.Prod` respectively.

The remaining statements hold for every partial homeomorphism $`e` with $`e = \Phi` as functions, so
a consumer may shrink the chart freely. The structure $`J` read in the chart is
$`\operatorname{pullbackEnd}(e, J, p) = D\Psi \circ J(\Phi p) \circ D\Phi`.

* *The block form.* At every point of the source whose slice is $`J`-holomorphic, the structure read
  in the chart is multiplication by $`i` on the horizontal vectors $`(\zeta, 0)`
  ({forward}`OpenPartialHomeomorph.pullbackEnd_apply_mk_zero_of_cauchyRiemann`), so it is
  $`(\zeta, w) \mapsto (i \zeta + J_3 w, J_4 w)`
  ({forward}`OpenPartialHomeomorph.pullbackEnd_apply_mk_of_cauchyRiemann`), and its normal block
  $`J_4 w = \operatorname{pullbackEnd}(e, J, p)(0, w)_2` is an almost complex structure on $`N`
  ({forward (full := OpenPartialHomeomorph.snd_pullbackEnd_apply_zero_mk_snd_pullbackEnd_apply_zero_mk_of_cauchyRiemann)}`snd_pullbackEnd_apply_zero_mk_snd_pullbackEnd_apply_zero_mk_of_cauchyRiemann`
  in the {name}`OpenPartialHomeomorph` namespace).
* *The base point.* If $`N` is a complex space and the derivative of the centre map is complex
  linear for $`J(\Phi p_0)`, the structure read in the chart at $`p_0` is multiplication by $`i`
  ({forward}`OpenPartialHomeomorph.pullbackEnd_eq_I_smul_of_cauchyRiemann`): $`J_3(p_0) = 0` and
  $`J_4(p_0) = i`.
* *The normal component of a curve.* For a $`J`-holomorphic map $`v`, the normal component $`b` of
  $`\Psi \circ v = (a, b)` solves the Cauchy–Riemann equation
  $`\partial_s b + J_4(a, b) \partial_t b = 0`, in which the horizontal component $`a` enters only
  through the coefficient
  ({forward}`OpenPartialHomeomorph.fderiv_snd_symm_comp_add_snd_pullbackEnd_eq_zero_of_cauchyRiemann`).
  This decoupling is what the block normalization is for: a second branch through the same point,
  written in these coordinates, has a normal component that solves a Cauchy–Riemann equation of its
  own, with coefficient $`J_4(a, b)` and coupled to $`a` only through that coefficient.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.6 (Lemma E.6.2 and its proof).
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. (2) 141 (1995), 35–85.
-/

public noncomputable section

open Complex

namespace TauCeti

variable {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup N]
  [NormedSpace ℝ N] {J : V → V →L[ℝ] V} {Φ : ℂ × N → V} {p : ℂ × N}

/-- *A family of discs is complex linear along its discs.* Let $`J(\Phi p)^2 = -1`, and let the
slice {lean}`fun z ↦ Φ (z, p.2)` through {lean}`p` solve the Cauchy–Riemann equation
$`\partial_s u + J(u) \partial_t u = 0` at {lean}`p.1`. Then the derivative of {lean}`Φ` at
{lean}`p` intertwines multiplication by $`i` on the first factor with $`J(\Phi p)`. -/
theorem fderiv_apply_I_mul_mk_zero_of_cauchyRiemann (hsq : ∀ v, J (Φ p) (J (Φ p) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 1 +
      J (Φ p) (fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 I) = 0) (ζ : ℂ) :
    fderiv ℝ Φ p (I * ζ, 0) = J (Φ p) (fderiv ℝ Φ p (ζ, 0)) := by
  -- Where `Φ` is not differentiable both sides vanish.
  by_cases hΦ : DifferentiableAt ℝ Φ p
  swap
  · simp [fderiv_zero_of_not_differentiableAt hΦ]
  have hd : DifferentiableAt ℝ Φ (p.1, p.2) := hΦ
  have h := (LinearMap.forall_apply_I_mul_eq_iff
    (fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 : ℂ →ₗ[ℝ] V) (A := (J (Φ p) : V →ₗ[ℝ] V)) hsq).2 hCR ζ
  simpa [fderiv_slice_left hd] using h

/-- *The derivative of a family of discs at a centre.* Let {lean}`V` be a complex normed space and
let the slice of {lean}`Φ` through {lean}`p` solve the Cauchy–Riemann equation at {lean}`p.1` for a
structure that is multiplication by $`i` at {lean}`Φ p`. Then
$`D\Phi(\zeta, w) = \zeta \xi_0 + D\Phi(0, w)` with $`\xi_0 = D\Phi(1, 0)`, which is the first jet
$`\partial_s \Phi(p)` of the slice when {lean}`Φ` is differentiable at {lean}`p`. For centres
$`\Phi(p_1, x) = x` the second term is $`x`, and the derivative is
$`(\zeta, x) \mapsto \zeta \xi_0 + x`. -/
theorem fderiv_apply_eq_smul_add_of_cauchyRiemann {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {J : V → V →L[ℝ] V} {Φ : ℂ × N → V} (hJ : ∀ v, J (Φ p) v = I • v)
    (hCR : fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 1 +
      J (Φ p) (fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 I) = 0) (ζ : ℂ) (w : N) :
    fderiv ℝ Φ p (ζ, w) = ζ • fderiv ℝ Φ p (1, 0) + fderiv ℝ Φ p (0, w) := by
  -- On the first factor the derivative commutes with `I`, so it is complex linear there.
  let L : ℂ →ₗ[ℝ] V := (fderiv ℝ Φ p).toLinearMap.comp (LinearMap.inl ℝ ℂ N)
  have hL (z : ℂ) : L (I • z) = I • L z := by
    simpa [L, hJ] using
      fderiv_apply_I_mul_mk_zero_of_cauchyRiemann (fun v ↦ by simp [hJ, smul_smul]) hCR z
  have hζw : ((ζ, w) : ℂ × N) = (ζ, 0) + (0, w) := by simp
  rw [hζw, map_add]
  simpa [L] using congrArg (· + fderiv ℝ Φ p (0, w)) (L.map_smul_of_map_I_smul hL ζ 1)

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup N]
  [NormedSpace ℝ N] {J : V → V →L[ℝ] V} {e : OpenPartialHomeomorph (ℂ × N) V} {p : ℂ × N}

/-- *The structure read in a disc-family chart is standard on horizontal vectors.* At a point
{lean}`p` of the source of a chart {lean}`e` whose slice {lean}`fun z ↦ e (z, p.2)` solves the
Cauchy–Riemann equation at {lean}`p.1`, with $`J(e p)^2 = -1`, the structure
{lean}`e.pullbackEnd J p` read in the chart sends $`(\zeta, 0)` to $`(i \zeta, 0)`. -/
theorem pullbackEnd_apply_mk_zero_of_cauchyRiemann (hp : p ∈ e.source) (he : DifferentiableAt ℝ e p)
    (hs : DifferentiableAt ℝ e.symm (e p)) (hsq : ∀ v, J (e p) (J (e p) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ e (z, p.2)) p.1 1 +
      J (e p) (fderiv ℝ (fun z ↦ e (z, p.2)) p.1 I) = 0) (ζ : ℂ) :
    e.pullbackEnd J p (ζ, 0) = (I * ζ, 0) := by
  rw [pullbackEnd_apply, ← fderiv_apply_I_mul_mk_zero_of_cauchyRiemann hsq hCR,
    e.fderiv_symm_apply_fderiv_apply_of_mem_source hp he hs]

/-- *The block form of the structure read in a disc-family chart.* Under the hypotheses of
{name}`OpenPartialHomeomorph.pullbackEnd_apply_mk_zero_of_cauchyRiemann`, the structure read in the
chart at {lean}`p` is block upper triangular, $`(\zeta, w) \mapsto (i \zeta + J_3 w, J_4 w)` with
$`J_3 w = ` {lean}`(e.pullbackEnd J p (0, w)).1` and
$`J_4 w = \operatorname{pullbackEnd}(e, J, p)(0, w)_2`. -/
theorem pullbackEnd_apply_mk_of_cauchyRiemann (hp : p ∈ e.source) (he : DifferentiableAt ℝ e p)
    (hs : DifferentiableAt ℝ e.symm (e p)) (hsq : ∀ v, J (e p) (J (e p) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ e (z, p.2)) p.1 1 +
      J (e p) (fderiv ℝ (fun z ↦ e (z, p.2)) p.1 I) = 0) (ζ : ℂ) (w : N) :
    e.pullbackEnd J p (ζ, w) =
      (I * ζ + (e.pullbackEnd J p (0, w)).1, (e.pullbackEnd J p (0, w)).2) := by
  have hζw : ((ζ, w) : ℂ × N) = (ζ, 0) + (0, w) := by simp
  rw [hζw, map_add, pullbackEnd_apply_mk_zero_of_cauchyRiemann hp he hs hsq hCR, Prod.mk_add_mk,
    zero_add]

/-- *The normal block is an almost complex structure.* Under the hypotheses of
{name}`OpenPartialHomeomorph.pullbackEnd_apply_mk_zero_of_cauchyRiemann`, the normal block
$`J_4 w = \operatorname{pullbackEnd}(e, J, p)(0, w)_2` of the structure read in the chart squares to
$`-1`. -/
theorem snd_pullbackEnd_apply_zero_mk_snd_pullbackEnd_apply_zero_mk_of_cauchyRiemann
    (hp : p ∈ e.source) (he : DifferentiableAt ℝ e p) (hs : DifferentiableAt ℝ e.symm (e p))
    (hsq : ∀ v, J (e p) (J (e p) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ e (z, p.2)) p.1 1 +
      J (e p) (fderiv ℝ (fun z ↦ e (z, p.2)) p.1 I) = 0) (w : N) :
    (e.pullbackEnd J p (0, (e.pullbackEnd J p (0, w)).2)).2 = -w := by
  have h := congrArg Prod.snd (e.pullbackEnd_apply_pullbackEnd_apply hp he hs hsq (0, w))
  rwa [pullbackEnd_apply_mk_of_cauchyRiemann hp he hs hsq hCR] at h

/-- *The structure read in a disc-family chart at its base point.* Let {lean}`N` be a complex space,
let {lean}`p₀` lie in the source of a chart {lean}`e` whose slice {lean}`fun z ↦ e (z, p₀.2)` solves
the Cauchy–Riemann equation at {lean}`p₀.1`, with $`J(e p_0)^2 = -1`, and let the centre map
{lean}`fun w ↦ e (p₀.1, w)` have a derivative {lean}`W` that is complex linear for $`J(e p_0)`. Then
the structure read in the chart at {lean}`p₀` is multiplication by $`i`: in the block form
$`(\zeta, w) \mapsto (i \zeta + J_3 w, J_4 w)`, $`J_3(p_0) = 0` and $`J_4(p_0) = i`. -/
theorem pullbackEnd_eq_I_smul_of_cauchyRiemann [NormedSpace ℂ N] [IsScalarTower ℝ ℂ N] {p₀ : ℂ × N}
    (hp₀ : p₀ ∈ e.source) (he : DifferentiableAt ℝ e p₀) (hs : DifferentiableAt ℝ e.symm (e p₀))
    (hsq : ∀ v, J (e p₀) (J (e p₀) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ e (z, p₀.2)) p₀.1 1 +
      J (e p₀) (fderiv ℝ (fun z ↦ e (z, p₀.2)) p₀.1 I) = 0)
    {W : N →L[ℝ] V} (hW : HasFDerivAt (fun w ↦ e (p₀.1, w)) W p₀.2)
    (hWJ : ∀ w, J (e p₀) (W w) = W (I • w)) :
    e.pullbackEnd J p₀ = I • ContinuousLinearMap.id ℝ (ℂ × N) := by
  have hd : DifferentiableAt ℝ e (p₀.1, p₀.2) := he
  -- On vertical vectors the derivative of `e` is `W`, which is complex linear.
  have hW' (x : N) : fderiv ℝ e p₀ (0, x) = W x := by
    simpa [fderiv_slice_right hd] using congrArg (· x) hW.fderiv
  have hvert (w : N) : e.pullbackEnd J p₀ (0, w) = (0, I • w) := by
    rw [pullbackEnd_apply, hW' w, hWJ, ← hW' (I • w),
      e.fderiv_symm_apply_fderiv_apply_of_mem_source hp₀ he hs]
  refine ContinuousLinearMap.ext fun q ↦ ?_
  rw [pullbackEnd_apply_mk_of_cauchyRiemann hp₀ he hs hsq hCR, hvert]
  ext <;> simp

/-- *The normal component of a curve solves its own Cauchy–Riemann equation.* Let
$`v : \mathbb{C} \to V` solve the Cauchy–Riemann equation $`\partial_s v + J(v) \partial_t v = 0` at
{lean}`ζ`, with {lean}`v ζ` in the target of a chart {lean}`e`, and let the slice of {lean}`e`
through $`q = ` {lean}`e.symm (v ζ)` solve it at $`q_1`, with $`J(v \zeta)^2 = -1`. Then the normal
component $`b = (e^{-1} \circ v)_2` of the curve read in the chart solves
$`\partial_s b + J_4(q) \partial_t b = 0`, where
$`J_4(q) w = \operatorname{pullbackEnd}(e, J, q)(0, w)_2` is the normal block of the structure read
in the chart. -/
theorem fderiv_snd_symm_comp_add_snd_pullbackEnd_eq_zero_of_cauchyRiemann {v : ℂ → V} {ζ : ℂ}
    (ht : v ζ ∈ e.target) (hv : DifferentiableAt ℝ v ζ)
    (he : DifferentiableAt ℝ e (e.symm (v ζ))) (hs : DifferentiableAt ℝ e.symm (v ζ))
    (hsq : ∀ u, J (v ζ) (J (v ζ) u) = -u)
    (hvCR : fderiv ℝ v ζ 1 + J (v ζ) (fderiv ℝ v ζ I) = 0)
    (hCR : fderiv ℝ (fun z ↦ e (z, (e.symm (v ζ)).2)) (e.symm (v ζ)).1 1 +
      J (v ζ) (fderiv ℝ (fun z ↦ e (z, (e.symm (v ζ)).2)) (e.symm (v ζ)).1 I) = 0) :
    fderiv ℝ (fun z ↦ (e.symm (v z)).2) ζ 1 +
      (e.pullbackEnd J (e.symm (v ζ)) (0, fderiv ℝ (fun z ↦ (e.symm (v z)).2) ζ I)).2 = 0 := by
  have hq := e.map_target ht
  have heq : e (e.symm (v ζ)) = v ζ := e.right_inv ht
  have hs' : DifferentiableAt ℝ e.symm (e (e.symm (v ζ))) := by rwa [heq]
  -- The curve read in the chart solves the Cauchy–Riemann equation of the structure read there.
  have h := congrArg Prod.snd (e.fderiv_symm_comp_add_pullbackEnd_eq_zero ht hv he hs hvCR)
  -- Its normal component is the second component of the curve.
  have hsnd (x : ℂ) : fderiv ℝ (fun z ↦ (e.symm (v z)).2) ζ x =
      (fderiv ℝ (fun z ↦ e.symm (v z)) ζ x).2 := by
    have hd : DifferentiableAt ℝ (fun z ↦ e.symm (v z)) ζ := hs.comp ζ hv
    simp [fderiv.snd hd]
  rw [Prod.snd_add,
    pullbackEnd_apply_mk_of_cauchyRiemann hq he hs' (by rwa [heq]) (by rwa [heq])] at h
  rwa [hsnd, hsnd]

end OpenPartialHomeomorph
