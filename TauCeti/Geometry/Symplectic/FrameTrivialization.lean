/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.ODE.FrameTrivialization
public import TauCeti.Geometry.Symplectic.Duality
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Preservation of infinitesimal symplecticity under frame trivialization

Pulling a linearized symplectic ODE on $`(V, \omega)` back along a moving symplectic frame $`\Phi`
from $`\mathbb{R}` to continuous $`\mathbb{R}`-linear maps from $`F` to $`V` into
$`(F, \operatorname{Im} \langle \cdot, \cdot \rangle)` adds $`-\Phi(t)^{-1} \Phi'(t)` to the
conjugated coefficient $`\Phi(t)^{-1} S(t) \Phi(t)`, yielding the coefficient
{name}`TauCeti.trivializedCoeff` of $`\Phi` and $`S` at $`t`, yet
preserves infinitesimal symplecticity
({forward (full := TauCeti.SymplecticForm.im_inner_trivializedCoeff_add_eq_zero)}`SymplecticForm.im_inner_trivializedCoeff_add_eq_zero`),
supplying the $`H^0`-symmetry needed in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Trivialization` and
{module -checked}`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Cylinder`. Adapts
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization")}`TauCeti.isSymmetric_frameConnection`
({module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization`).

For a one-periodic frame and coefficient, the trivialized coefficient is a loop on the circle,
$`C^1` when $`\Phi` is $`C^2` and $`S` is $`C^1`, whose return map is nondegenerate when that of
$`S` is
({forward (full := TauCeti.SymplecticForm.exists_loop_eq_trivializedCoeff)}`SymplecticForm.exists_loop_eq_trivializedCoeff`):
the input of the invertibility of the stationary cylinder operator
$`\partial s + i (\partial t - S_{\Phi})` in a unitary trivialization. The same holds for a frame
that is periodic up to a constant map $`P`, $`P \circ \Phi(t + 1) = \Phi(t)`, with the return map of
$`S` replaced by $`P` composed with it
({forward (full := TauCeti.SymplecticForm.exists_loop_eq_trivializedCoeff_of_comp)}`SymplecticForm.exists_loop_eq_trivializedCoeff_of_comp`),
as for a frame along a periodic orbit of a manifold written relative to the linearized flow.

## References

* D. Salamon, _Lectures on Floer homology_, IAS/Park City Math. Ser. *7* (1999), Lecture 2, §2.2.
-/

public section

noncomputable section

namespace TauCeti.SymplecticForm

variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If {lean}`Φ` is differentiable with invertible value at {lean}`t` and pulls {lean}`ω` back to
$`\operatorname{Im} \langle \cdot, \cdot \rangle` on {lean}`F`, {lean}`trivializedCoeff Φ S t` is
infinitesimally symplectic on {lean}`F` whenever {lean}`S t` is for {lean}`ω`. -/
theorem im_inner_trivializedCoeff_add_eq_zero (ω : SymplecticForm V) {Φ : ℝ → F →L[ℝ] V}
    {S : ℝ → V →L[ℝ] V} {t : ℝ} (hΦd : DifferentiableAt ℝ Φ t) (hΦ : (Φ t).IsInvertible)
    (hω : ∀ r v w, ω (Φ r v) (Φ r w) = (inner ℂ v w).im)
    (hS : ∀ v w, ω (S t v) w + ω v (S t w) = 0) (v w : F) :
    (inner ℂ (trivializedCoeff Φ S t v) w).im + (inner ℂ v (trivializedCoeff Φ S t w)).im = 0 := by
  have hdΦ (u : F) : HasDerivAt (fun r ↦ Φ r u) (deriv Φ t u) t := by
    simpa using hΦd.hasDerivAt.clm_apply (hasDerivAt_const t u)
  have hdω := ω.hasDerivAt_apply_comp (hdΦ v) (hdΦ w)
  rw [funext fun r ↦ hω r v w] at hdω
  have h0 := hdω.unique (hasDerivAt_const t _)
  rw [← hω t (trivializedCoeff Φ S t v) w, ← hω t v (trivializedCoeff Φ S t w),
    trivializedCoeff_apply, trivializedCoeff_apply, hΦ.self_apply_inverse, hΦ.self_apply_inverse]
  simp only [map_sub, LinearMap.sub_apply]; linarith [hS (Φ t v) (Φ t w)]

/-- *The trivialized loop of a frame that is periodic up to a constant map.* Let {lean}`Φ` be a
$`C^2` frame with invertible values pulling {lean}`ω` back to
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, with $`P \circ \Phi(t + 1) = \Phi(t)` for a fixed
map {lean}`P`, as for a frame along a periodic orbit written relative to the linearized flow, and
let {lean}`S` be a $`C^1` infinitesimally symplectic coefficient with
$`P \circ S(t + 1) = S(t) \circ P`. Then the trivialized coefficient is a $`C^1` loop on the circle,
infinitesimally symplectic for $`\operatorname{Im} \langle \cdot, \cdot \rangle`, whose return map
is nondegenerate when $`P \circ \Psi(1)` is, for the return map $`\Psi(1)` of {lean}`S`. For
$`P = 1` this is {forward}`SymplecticForm.exists_loop_eq_trivializedCoeff`. -/
theorem exists_loop_eq_trivializedCoeff_of_comp [CompleteSpace F] (ω : SymplecticForm V)
    {Φ : ℝ → F →L[ℝ] V} (hΦ : ContDiff ℝ 2 Φ) {P : V →L[ℝ] V}
    (hΦp : ∀ t, P ∘L Φ (t + 1) = Φ t)
    (hΦi : ∀ t, (Φ t).IsInvertible) (hΦω : ∀ t v w, ω (Φ t v) (Φ t w) = (inner ℂ v w).im)
    {S : ℝ → V →L[ℝ] V} (hS : ContDiff ℝ 1 S) (hSp : ∀ t, P ∘L S (t + 1) = S t ∘L P)
    (hSω : ∀ t v w, ω (S t v) w + ω v (S t w) = 0)
    (hdet : LinearMap.det ((1 - P ∘L dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F), (fun t : ℝ ↦ T t) = trivializedCoeff Φ S ∧
      ContDiff ℝ 1 (fun t : ℝ ↦ T t) ∧
      (∀ θ v w, (inner ℂ (T θ v) w).im + (inner ℂ v (T θ w)).im = 0) ∧
      LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ T t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have hΦ₁ : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hper := periodic_trivializedCoeff_of_comp (hΦ₁.differentiable one_ne_zero) hΦi hΦp hSp
  have hT₁ := contDiff_trivializedCoeff (n := 1) hΦ hΦi hS
  let T : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
    ⟨hper.lift, continuous_coinduced_dom.2 hT₁.continuous⟩
  have hT : (fun t : ℝ ↦ T t) = trivializedCoeff Φ S := funext fun t ↦ hper.lift_coe t
  refine ⟨T, hT, hT ▸ hT₁, fun θ v w ↦ ?_, ?_⟩
  · induction θ using QuotientAddGroup.induction_on with | H t => ?_
    rw [show T t = trivializedCoeff Φ S t from congrFun hT t]
    exact ω.im_inner_trivializedCoeff_add_eq_zero (hΦ₁.differentiable one_ne_zero t) (hΦi t) hΦω
      (hSω t) v w
  · rw [hT, det_one_sub_dysonSeriesLeft_trivializedCoeff_of_comp hΦ₁ hΦi hS.continuous
      (by simpa using hΦp 0)]
    exact hdet

/-- *The trivialized coefficient as a loop.* Let {lean}`Φ` be a $`C^2` one-periodic frame
{lean}`F →L[ℝ] V` with invertible values carrying $`\operatorname{Im} \langle \cdot, \cdot \rangle`
to {lean}`ω`, and let {lean}`S` be a $`C^1` one-periodic loop of infinitesimally symplectic maps of
$`(V, \omega)` whose return map has no eigenvalue $`1`, $`\det (1 - \Psi(1)) \ne 0`. Then
$`S_{\Phi} = \operatorname{trivializedCoeff}(\Phi, S)` is a loop on the circle
$`\mathbb{R} / \mathbb{Z}`, $`C^1` in $`t`, infinitesimally symplectic for
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, with $`\det (1 - \Psi_{\Phi}(1)) \ne 0` for its
return map. -/
theorem exists_loop_eq_trivializedCoeff [CompleteSpace F] (ω : SymplecticForm V)
    {Φ : ℝ → F →L[ℝ] V} (hΦ : ContDiff ℝ 2 Φ) (hΦp : Function.Periodic Φ 1)
    (hΦi : ∀ t, (Φ t).IsInvertible) (hΦω : ∀ t v w, ω (Φ t v) (Φ t w) = (inner ℂ v w).im)
    {S : ℝ → V →L[ℝ] V} (hS : ContDiff ℝ 1 S) (hSp : Function.Periodic S 1)
    (hSω : ∀ t v w, ω (S t v) w + ω v (S t w) = 0)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F), (fun t : ℝ ↦ T t) = trivializedCoeff Φ S ∧
      ContDiff ℝ 1 (fun t : ℝ ↦ T t) ∧
      (∀ θ v w, (inner ℂ (T θ v) w).im + (inner ℂ v (T θ w)).im = 0) ∧
      LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ T t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 :=
  ω.exists_loop_eq_trivializedCoeff_of_comp hΦ (P := 1)
    (fun t ↦ by rw [hΦp t, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]) hΦi hΦω hS
    (fun t ↦ by rw [hSp t, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_id]) hSω
    (by rwa [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp])

end TauCeti.SymplecticForm
