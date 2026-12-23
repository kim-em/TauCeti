/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.PeriodicDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Frame trivialization of nonautonomous linear ODEs

To analyze $`\xi' = S_t \xi` on a Banach space $`V` via operators on a model space $`F` (such as
circle Sobolev spaces), a frame $`\Phi`, a function from $`\mathbb{R}` to continuous
$`\mathbb{R}`-linear maps from $`F` to $`V` pulls $`\xi(t) = \Phi(t) \zeta(t)` back to $`F` by
replacing $`S` with $`S_{\Phi}(t) = \Phi(t)^{-1} (S(t) \Phi(t) - \Phi'(t))`
({forward}`TauCeti.trivializedCoeff`), feeding
{module -checked}`TauCeti.Geometry.Symplectic.FrameTrivialization` and
{module -checked}`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Trivialization`. When
$`\Phi, \zeta` are differentiable at $`t` and $`\Phi t` is invertible, $`\Phi t` intertwines
$`\zeta' - S_{\Phi}(t) \zeta` with $`\xi' - S_t \xi`; $`S_{\Phi}` is $`C^n` for complete $`F`,
$`C^{n+1}` invertible $`\Phi` and $`C^n` $`S` (in particular continuous for $`C^1` $`\Phi` and
continuous $`S`), inherits $`T`-periodicity, and sends $`S_t - \delta \cdot K_t` to
$`S_{\Phi}(t) - \delta \cdot K_0`. The propagator of $`\zeta' = S_{\Phi}(t) \zeta` is that of
$`\xi' = S_t \xi` read in the frame ({forward}`TauCeti.dysonSeriesLeft_trivializedCoeff_apply`), so
for a frame with $`\Phi d = \Phi 0` the two return maps at time $`d` are conjugate and $`1` minus
either has the same determinant (the case $`P = 1` of
{forward}`TauCeti.det_one_sub_dysonSeriesLeft_trivializedCoeff_of_comp` below). Adapts
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization")}`TauCeti.frameConnection`
({module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Trivialization`).

A frame along a periodic orbit written relative to the linearized flow is periodic only up to the
derivative $`P` of the return map: $`P \circ \Phi(t + T) = \Phi(t)`, so that
$`P \circ \Phi'(t + T) = \Phi'(t)` ({name}`TauCeti.comp_deriv_add_eq`). For such frames the
trivialized coefficient is still $`T`-periodic
({forward}`TauCeti.periodic_trivializedCoeff_of_comp`), and the return map at time $`d` of the
trivialized equation is conjugate to $`P \circ \Psi(d)`
({forward}`TauCeti.det_one_sub_dysonSeriesLeft_trivializedCoeff_of_comp`).

## References

* D. Salamon, _Lectures on Floer homology_, IAS/Park City Math. Ser. *7* (1999), Lecture 2, §2.2.
-/

public section

noncomputable section

open ContinuousLinearMap Function

namespace TauCeti

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The trivialized ODE coefficient $`S_{\Phi}(t) = \Phi(t)^{-1} (S(t) \Phi(t) - \Phi'(t))` along
{lean}`Φ`. -/
def trivializedCoeff (Φ : ℝ → F →L[ℝ] V) (S : ℝ → V →L[ℝ] V) (t : ℝ) : F →L[ℝ] F :=
  (Φ t).inverse ∘L (S t ∘L Φ t - deriv Φ t)

/-- Operator-level unfolding of {name}`trivializedCoeff`. -/
theorem trivializedCoeff_def (Φ : ℝ → F →L[ℝ] V) (S : ℝ → V →L[ℝ] V) (t : ℝ) :
    trivializedCoeff Φ S t = (Φ t).inverse ∘L (S t ∘L Φ t - deriv Φ t) := (rfl)

/-- Pointwise evaluation of {name}`trivializedCoeff`. -/
@[simp] theorem trivializedCoeff_apply (Φ : ℝ → F →L[ℝ] V) (S : ℝ → V →L[ℝ] V) (t : ℝ) (v : F) :
    trivializedCoeff Φ S t v = (Φ t).inverse (S t (Φ t v) - deriv Φ t v) := (rfl)

/-- Trivializing along the constant identity frame leaves the ODE coefficient unchanged. -/
@[simp] theorem trivializedCoeff_const_id (S : ℝ → F →L[ℝ] F) (t : ℝ) :
    trivializedCoeff (fun _ ↦ ContinuousLinearMap.id ℝ F) S t = S t :=
  ContinuousLinearMap.ext fun _ ↦ by simp [trivializedCoeff_apply]

/-- Trivializing along a constant continuous linear equivalence conjugates $`S_t`. -/
@[simp] theorem trivializedCoeff_const_equiv (e : F ≃L[ℝ] V) (S : ℝ → V →L[ℝ] V) (t : ℝ) :
    trivializedCoeff (fun _ ↦ (e : F →L[ℝ] V)) S t =
      (e.symm : V →L[ℝ] F) ∘L S t ∘L (e : F →L[ℝ] V) :=
  ContinuousLinearMap.ext fun _ ↦ by simp [trivializedCoeff_apply]

/-- If {lean}`Φ` and {lean}`ζ` are differentiable at {lean}`t` and {lean}`Φ t` is invertible,
{lean}`Φ t` maps {lean}`deriv ζ t - trivializedCoeff Φ S t (ζ t)` to
{lean}`deriv (fun r ↦ Φ r (ζ r)) t - S t (Φ t (ζ t))`. -/
theorem deriv_clm_apply_sub_eq_apply_deriv_sub_trivializedCoeff {Φ : ℝ → F →L[ℝ] V}
    {S : ℝ → V →L[ℝ] V} {ζ : ℝ → F} {t : ℝ} (hΦd : DifferentiableAt ℝ Φ t)
    (hΦ : (Φ t).IsInvertible) (hζ : DifferentiableAt ℝ ζ t) :
    deriv (fun r ↦ Φ r (ζ r)) t - S t (Φ t (ζ t)) =
      Φ t (deriv ζ t - trivializedCoeff Φ S t (ζ t)) := by
  rw [(hΦd.hasDerivAt.clm_apply hζ.hasDerivAt).deriv, map_sub, trivializedCoeff_apply,
    hΦ.self_apply_inverse]
  abel

/-- When {lean}`Φ` and {lean}`ζ` are differentiable at {lean}`t` and {lean}`Φ t` is invertible,
{lean}`fun r ↦ Φ r (ζ r)` solves $`\xi' = S_t \xi` at {lean}`t` iff {lean}`ζ` solves
$`\zeta' = S_{\Phi}(t) \zeta` at {lean}`t`. -/
theorem hasDerivAt_clm_apply_iff_hasDerivAt_trivializedCoeff {Φ : ℝ → F →L[ℝ] V}
    {S : ℝ → V →L[ℝ] V} {ζ : ℝ → F} {t : ℝ} (hΦd : DifferentiableAt ℝ Φ t)
    (hΦ : (Φ t).IsInvertible) (hζ : DifferentiableAt ℝ ζ t) :
    HasDerivAt (fun r ↦ Φ r (ζ r)) (S t (Φ t (ζ t))) t ↔
      HasDerivAt ζ (trivializedCoeff Φ S t (ζ t)) t := by
  have hd := hΦd.hasDerivAt.clm_apply hζ.hasDerivAt
  refine ⟨fun h ↦ ?_, fun h ↦ (hΦd.hasDerivAt.clm_apply h).congr_deriv ?_⟩
  · have hsub : Φ t (deriv ζ t - trivializedCoeff Φ S t (ζ t)) = 0 := by
      rw [map_sub, trivializedCoeff_apply, hΦ.self_apply_inverse, ← hd.unique h]; abel
    exact (sub_eq_zero.1 (hΦ.injective (hsub.trans (map_zero (Φ t)).symm))) ▸ hζ.hasDerivAt
  · rw [trivializedCoeff_apply, hΦ.self_apply_inverse]; abel

/-- For complete {lean}`F`, a $`C^{n+1}` frame {lean}`Φ` with invertible values and a $`C^n`
coefficient {lean}`S`, {lean}`trivializedCoeff Φ S` is $`C^n`. -/
theorem contDiff_trivializedCoeff [CompleteSpace F] {n : ℕ} {Φ : ℝ → F →L[ℝ] V}
    {S : ℝ → V →L[ℝ] V} (hΦ : ContDiff ℝ (n + 1) Φ) (hinv : ∀ t, (Φ t).IsInvertible)
    (hS : ContDiff ℝ n S) : ContDiff ℝ n (trivializedCoeff Φ S) := by
  have hΦn : ContDiff ℝ n Φ := hΦ.of_le (by norm_cast; omega)
  have hderiv : ContDiff ℝ n (deriv Φ) := (contDiff_succ_iff_deriv.1 hΦ).2.2
  exact (hΦn.clm_inverse hinv).clm_comp ((hS.clm_comp hΦn).sub hderiv)

/-- For complete {lean}`F`, $`C^1` {lean}`Φ` with invertible values, and continuous {lean}`S`,
{lean}`trivializedCoeff Φ S` is continuous. -/
theorem continuous_trivializedCoeff [CompleteSpace F] {Φ : ℝ → F →L[ℝ] V} {S : ℝ → V →L[ℝ] V}
    (hΦ : ContDiff ℝ 1 Φ) (hinv : ∀ t, (Φ t).IsInvertible) (hS : Continuous S) :
    Continuous (trivializedCoeff Φ S) :=
  (contDiff_trivializedCoeff (n := 0) (by simpa using hΦ) hinv (contDiff_zero.2 hS)).continuous

/-- Periodicity of {lean}`Φ` and {lean}`S` passes to {lean}`trivializedCoeff Φ S`. -/
theorem periodic_trivializedCoeff {Φ : ℝ → F →L[ℝ] V} {S : ℝ → V →L[ℝ] V} {T : ℝ}
    (hΦ : Periodic Φ T) (hS : Periodic S T) : Periodic (trivializedCoeff Φ S) T := fun t ↦ by
  simp only [trivializedCoeff_def, hΦ t, hS t, hΦ.deriv t]

/-- *Periodicity of the trivialized coefficient for a frame that is periodic up to a constant map.*
Let {lean}`Φ` be a differentiable frame with invertible values with $`P \circ \Phi(t + T) = \Phi(t)`
for a fixed map {lean}`P`, as for a frame along a periodic orbit written relative to the linearized
flow, and let {lean}`S` satisfy $`P \circ S(t + T) = S(t) \circ P`. Then
{lean}`trivializedCoeff Φ S` is {lean}`T`-periodic. For $`P = 1` this is
{name}`periodic_trivializedCoeff`. -/
theorem periodic_trivializedCoeff_of_comp {Φ : ℝ → F →L[ℝ] V} {S : ℝ → V →L[ℝ] V} {T : ℝ}
    {P : V →L[ℝ] V} (hΦd : Differentiable ℝ Φ) (hinv : ∀ t, (Φ t).IsInvertible)
    (hΦ : ∀ t, P ∘L Φ (t + T) = Φ t) (hS : ∀ t, P ∘L S (t + T) = S t ∘L P) :
    Periodic (trivializedCoeff Φ S) T := fun t ↦ by
  -- Differentiating `P ∘ Φ(· + T) = Φ` gives `P ∘ Φ'(t + T) = Φ'(t)`.
  have hd : P ∘L deriv Φ (t + T) = deriv Φ t := comp_deriv_add_eq (hΦd _) (hΦd t).hasDerivAt hΦ
  have hΦ' (w : F) : P (Φ (t + T) w) = Φ t w := DFunLike.congr_fun (hΦ t) w
  have hS' (w : V) : P (S (t + T) w) = S t (P w) := DFunLike.congr_fun (hS t) w
  have hd' (w : F) : P (deriv Φ (t + T) w) = deriv Φ t w := DFunLike.congr_fun hd w
  -- Both sides are determined by their images under the injective map `Φ t = P ∘ Φ(t + T)`.
  ext v
  refine (hinv t).injective ?_
  rw [trivializedCoeff_apply Φ S t, (hinv t).self_apply_inverse,
    ← hΦ' (trivializedCoeff Φ S (t + T) v)]
  simp only [trivializedCoeff_apply, (hinv (t + T)).self_apply_inverse, map_sub, hS', hΦ', hd']

/-- Subtracting $`\delta \cdot K_t` from $`S_t`, where $`K_t` intertwines {lean}`K₀` through
invertible {lean}`Φ t`, subtracts $`\delta \cdot K_0` from {lean}`trivializedCoeff Φ S t`. -/
theorem trivializedCoeff_sub_smul {Φ : ℝ → F →L[ℝ] V} {S K : ℝ → V →L[ℝ] V} {K₀ : F →L[ℝ] F}
    {t : ℝ} (hΦ : (Φ t).IsInvertible) (hK : ∀ v, K t (Φ t v) = Φ t (K₀ v)) (δ : ℝ) :
    trivializedCoeff Φ (fun r ↦ S r - δ • K r) t = trivializedCoeff Φ S t - δ • K₀ := by
  ext v
  simp only [trivializedCoeff_apply, sub_apply, smul_apply, hK, sub_right_comm _ (δ • Φ t (K₀ v)),
    map_sub, map_smul, hΦ.inverse_apply_self]

section Propagator

variable [CompleteSpace F] [CompleteSpace V]

/-- *The propagator in a frame.* For a $`C^1` frame {lean}`Φ` with invertible values and a
continuous coefficient {lean}`S`, the propagator of the trivialized equation
$`\zeta' = S_{\Phi}(t) \zeta` is that of $`\xi' = S_t \xi` read in the frame:
$`\Psi_{\Phi}(t) v = \Phi(t)^{-1} (\Psi(t) (\Phi(0) v))`. -/
theorem dysonSeriesLeft_trivializedCoeff_apply {Φ : ℝ → F →L[ℝ] V} {S : ℝ → V →L[ℝ] V}
    (hΦ : ContDiff ℝ 1 Φ) (hinv : ∀ t, (Φ t).IsInvertible) (hS : Continuous S) (t : ℝ) (v : F) :
    dysonSeriesLeft (trivializedCoeff Φ S) t v =
      (Φ t).inverse (dysonSeriesLeft S t (Φ 0 v)) := by
  have hΦd := hΦ.differentiable one_ne_zero
  have hΨd : Differentiable ℝ fun t ↦ (Φ t).inverse :=
    ((hΦ.clm_inverse hinv).differentiable one_ne_zero)
  -- `ζ(r) = Φ(r)⁻¹ (Ψ(r) (Φ(0) v))` solves the trivialized equation, since `Φ ζ` solves `ξ' = S ξ`.
  set ζ : ℝ → F := fun r ↦ (Φ r).inverse (dysonSeriesLeft S r (Φ 0 v))
  have hζd : Differentiable ℝ ζ := hΨd.clm_apply fun r ↦
    (hasDerivAt_dysonSeriesLeft_apply hS (Φ 0 v) r).differentiableAt
  have hζ (r : ℝ) : HasDerivAt ζ (trivializedCoeff Φ S r (ζ r)) r := by
    refine (hasDerivAt_clm_apply_iff_hasDerivAt_trivializedCoeff (hΦd r) (hinv r) (hζd r)).1 ?_
    simp only [ζ, (hinv _).self_apply_inverse]
    exact hasDerivAt_dysonSeriesLeft_apply hS (Φ 0 v) r
  have h0 : ζ 0 = v := by simp [ζ, dysonSeriesLeft_zero, (hinv 0).inverse_apply_self]
  have h := (eq_dysonSeriesLeft_apply (continuous_trivializedCoeff hΦ hinv hS) hζ t).symm
  rwa [h0] at h

/-- *The return map in a frame that is periodic up to a constant map.* For a $`C^1` frame {lean}`Φ`
with invertible values with {lean}`P ∘ Φ d = Φ 0` for a map {lean}`P`, and a continuous coefficient
{lean}`S`, the return map at time {lean}`d` of the trivialized equation
$`\zeta' = S_{\Phi}(t) \zeta` is conjugate by {lean}`Φ 0` to $`P \circ \Psi(d)`, for the return map
$`\Psi(d)` of $`\xi' = S_t \xi`, so $`1` minus either has the same determinant. -/
theorem det_one_sub_dysonSeriesLeft_trivializedCoeff_of_comp {Φ : ℝ → F →L[ℝ] V}
    {S : ℝ → V →L[ℝ] V} (hΦ : ContDiff ℝ 1 Φ) (hinv : ∀ t, (Φ t).IsInvertible) (hS : Continuous S)
    {d : ℝ} {P : V →L[ℝ] V} (hd : P ∘L Φ d = Φ 0) :
    LinearMap.det ((1 - dysonSeriesLeft (trivializedCoeff Φ S) d : F →L[ℝ] F) : F →ₗ[ℝ] F) =
      LinearMap.det ((1 - P ∘L dysonSeriesLeft S d : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
  obtain ⟨e, he⟩ := hinv 0
  -- `Φ d⁻¹ = Φ 0⁻¹ ∘ P`, since `Φ 0 = P ∘ Φ d`.
  have hinv' (w : V) : (Φ d).inverse w = e.symm (P w) := by
    refine e.injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply, ← ContinuousLinearEquiv.coe_coe, he, ← hd,
      ContinuousLinearMap.comp_apply, (hinv d).self_apply_inverse]
  have h : ((1 - dysonSeriesLeft (trivializedCoeff Φ S) d : F →L[ℝ] F) : F →ₗ[ℝ] F) =
      (e.symm.toLinearEquiv : V →ₗ[ℝ] F) ∘ₗ
        ((1 - P ∘L dysonSeriesLeft S d : V →L[ℝ] V) : V →ₗ[ℝ] V) ∘ₗ
          (e.symm.toLinearEquiv.symm : F →ₗ[ℝ] V) := by
    refine LinearMap.ext fun v ↦ ?_
    simp [dysonSeriesLeft_trivializedCoeff_apply hΦ hinv hS, hinv', ← he]
  rw [h, LinearMap.det_conj]

end Propagator

end TauCeti
