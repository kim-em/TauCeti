/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.FrameTrivialization
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
public import TauCeti.Geometry.Symplectic.FrameTrivialization
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

set_option doc.verso true

/-!
# Frame trivialization of the Hamiltonian Floer asymptotic and cylinder operators

The Sobolev operators {name}`TauCeti.CircleSobolev.loopOperator` and
{name (scope := "TauCeti.Analysis.Sobolev.Circle.LinearODE.Cylinder")}`TauCeti.CircleSobolev.cylinderOperator`
act on loops and cylinders valued in a fixed complex Hilbert model
$`(F, I, \operatorname{Im} \langle \cdot, \cdot \rangle)`, whereas linearized Hamiltonian Floer
operators along an orbit in $`(V, \omega)` carry time-dependent $`J_t` and $`S_t = dX_{H_t}(x(t))`.
Pulling back along a frame $`\Phi`, a map from $`\mathbb{R}` to continuous $`\mathbb{R}`-linear maps
from $`F` to $`V` via $`S_{\Phi}(t) = \Phi(t)^{-1} (S(t) \Phi(t) - \Phi'(t))`
({name}`TauCeti.trivializedCoeff`) reduces them to $`F`, feeding
{module -checked}`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Cylinder` alongside
{name (full := TauCeti.SymplecticForm.isInvertible_loopOperator_iff_isNondegenerateFixedPt_of_trivializedCoeff)}`SymplecticForm.isInvertible_loopOperator_iff_isNondegenerateFixedPt_of_trivializedCoeff`
({module}`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator`): intertwining
{name (full := TauCeti.Floer.asymptoticOperator)}`Floer.asymptoticOperator` and
{name (full := TauCeti.Floer.stationaryCylinderOperator)}`Floer.stationaryCylinderOperator` and
preserving infinitesimal symplecticity on {lean}`AddCircle (1 : ℝ)`. Adapts
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization")}`TauCeti.orbitTorusVerticalOperator_frame_apply`
({module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization`).

## References

* D. Salamon, _Lectures on Floer homology_, IAS/Park City Math. Ser. *7* (1999), Lecture 2, §2.2.
* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611.
-/

public section

noncomputable section

open ContinuousLinearMap

namespace TauCeti

namespace Floer

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- When {lean}`Φ` and {lean}`ζ` are differentiable at {lean}`t` and invertible {lean}`Φ t`
intertwines {lean}`J₀ t` with {lean}`J t`, {lean}`Φ` pulls {lean}`asymptoticOperator J S` back to
{lean}`asymptoticOperator J₀ (trivializedCoeff Φ S)`. This generalizes
{name (scope := "TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Frame")}`TauCeti.Floer.asymptoticOperator_frame_apply`,
whose model structure {lean}`J₀` is constant, to a time-dependent {lean}`J₀`. -/
theorem asymptoticOperator_frame_apply_trivializedCoeff {Φ : ℝ → F →L[ℝ] V}
    {J : ℝ → AlmostComplexStructure V} {J₀ : ℝ → AlmostComplexStructure F} {S : ℝ → V →L[ℝ] V}
    {ζ : ℝ → F} {t : ℝ}
    (hΦd : DifferentiableAt ℝ Φ t) (hΦ : (Φ t).IsInvertible)
    (hJ : ∀ v, J t (Φ t v) = Φ t (J₀ t v)) (hζ : DifferentiableAt ℝ ζ t) :
    asymptoticOperator J S (fun r ↦ Φ r (ζ r)) t =
      Φ t (asymptoticOperator J₀ (trivializedCoeff Φ S) ζ t) := by
  rw [asymptoticOperator_def, deriv_clm_apply_sub_eq_apply_deriv_sub_trivializedCoeff hΦd hΦ hζ,
    hJ, asymptoticOperator_def]

/-- When {lean}`Φ` is differentiable at {lean}`z.2` with invertible {lean}`Φ z.2` intertwining
{lean}`J₀ z.2` with {lean}`J z.2` and {lean}`η` is differentiable at {lean}`z`, {lean}`Φ` pulls
{lean}`stationaryCylinderOperator J S` back to
{lean}`stationaryCylinderOperator J₀ (trivializedCoeff Φ S)`. -/
theorem stationaryCylinderOperator_frame_apply {Φ : ℝ → F →L[ℝ] V}
    {J : ℝ → AlmostComplexStructure V} {J₀ : ℝ → AlmostComplexStructure F} {S : ℝ → V →L[ℝ] V}
    {η : ℝ × ℝ → F} {z : ℝ × ℝ} (hΦd : DifferentiableAt ℝ Φ z.2) (hΦ : (Φ z.2).IsInvertible)
    (hJ : ∀ v, J z.2 (Φ z.2 v) = Φ z.2 (J₀ z.2 v)) (hη : DifferentiableAt ℝ η z) :
    stationaryCylinderOperator J S (fun w ↦ Φ w.2 (η w)) z =
      Φ z.2 (stationaryCylinderOperator J₀ (trivializedCoeff Φ S) η z) := by
  have hd : HasFDerivAt (fun w : ℝ × ℝ ↦ Φ w.2 (η w)) ((Φ z.2).comp (fderiv ℝ η z) +
      ((fderiv ℝ Φ z.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).flip (η z)) z :=
    (hΦd.hasFDerivAt.comp z hasFDerivAt_snd).clm_apply hη.hasFDerivAt
  rw [stationaryCylinderOperator_def, hd.fderiv, stationaryCylinderOperator_def]
  simp only [add_apply, coe_comp, Function.comp_apply, flip_apply, coe_snd', stdComplexLineReal_eq,
    stdComplexLineImag_eq, map_zero, zero_apply, add_zero, fderiv_apply_one_eq_deriv, map_add,
    map_sub, trivializedCoeff_apply, hΦ.self_apply_inverse, ← hJ]
  abel

end Floer

namespace SymplecticForm

section SymplecticOrbit

variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Along {lean}`x` where each $`H_t` is $`C^2` at $`x(t)`, a loop {lean}`S` trivializing
$`dX_{H_t}(x(t))` in a differentiable invertible symplectic frame {lean}`Φ` is infinitesimally
symplectic on {lean}`AddCircle (1 : ℝ)`. -/
theorem im_inner_apply_add_eq_zero_of_trivializedCoeff (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    {x : ℝ → V} (hH : ∀ t, ContDiffAt ℝ 2 (H t) (x t)) {Φ : ℝ → F →L[ℝ] V}
    (hΦd : Differentiable ℝ Φ) (hΦ : ∀ t, (Φ t).IsInvertible)
    (hω : ∀ t v w, ω (Φ t v) (Φ t w) = (inner ℂ v w).im) {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hS : ∀ t : ℝ, S t =
      trivializedCoeff Φ (fun r ↦ fderiv ℝ (ω.hamiltonianVectorField (H r)) (x r)) t)
    (θ : AddCircle (1 : ℝ)) (v w : F) :
    (inner ℂ (S θ v) w).im + (inner ℂ v (S θ w)).im = 0 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  exact hS t ▸ ω.im_inner_trivializedCoeff_add_eq_zero (hΦd t) (hΦ t) hω
    (ω.apply_fderiv_hamiltonianVectorField_add (hH t)) v w

end SymplecticOrbit

end SymplecticForm

end TauCeti
