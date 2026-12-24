/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Operator
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.Schrodinger.Stationary
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic regularity of the classical Laplacian on the $`L^2` Bessel-potential scale

Let $`E` be a finite-dimensional real inner product space. If a real $`C^2` function $`f` on $`E`
and its classical Laplacian $`\Delta f` both lie in the Bessel-potential space $`H^s(E)`, then $`f`
lies in $`H^{s + 2}(E)`
({forward}`TemperedDistribution.mem_realSobolevFunctions_add_two_of_laplacian`).

The classical Laplacian of a $`C^2` function is its distributional Laplacian, by Green's second
identity against compactly supported test functions
({name}`ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian`). So $`-\Delta f = -\Delta f`
holds weakly, and elliptic regularity for weak solutions of $`-\Delta h + P h = g`, here with
$`P = 0`
({name}`TauCeti.mem_realSobolevFunctions_add_two_of_integral_mul_neg_laplacian_add_mul_eq`), gives
$`f \in H^{s + 2}`. No decay of $`f` beyond square integrability is needed.

This is the step that turns a classical semilinear equation $`\Delta f = F(f)` into a gain of two
Sobolev orders once $`F(f) \in H^s` is known.

The same weak equation, in its distributional form
({name}`TauCeti.neg_laplacian_add_eq_of_integral_mul_neg_laplacian_add_mul_eq`), identifies the two
Laplacians as tempered distributions when $`f` and $`\Delta f` are square integrable
({forward}`TemperedDistribution.laplacian_toTemperedDistribution_ofRealCLM_compLp`). For the $`L^2`
function $`f` of an element $`u \in H^{s+2}(E)`, the $`L^2` function of
{name}`BesselPotentialSpace.laplacianCLM` applied to $`s` and $`u` is $`\Delta f` without assuming
$`\Delta f \in L^2` ({name}`BesselPotentialSpace.coeFn_inclusionLp_laplacianCLM_ae_eq`, in
{module}`TauCeti.Analysis.Sobolev.BesselPotential.Operator`). For every $`u \in H^{s+2}(E)`,
$`s \ge 0`, the $`L^2` function of $`\Delta u` satisfies Green's identity
$`\int (\Delta u)\, \varphi = \int u\, \Delta \varphi` against smooth compactly supported real
$`\varphi` ({forward}`BesselPotentialSpace.integral_inclusionLp_laplacianCLM_mul`), the form in
which the stationary Schrödinger operator $`-\Delta + P` is realized on $`H^2(E)` in
{module -checked}`TauCeti.Analysis.PDE.Schrodinger.Realization`.

## References

* L. C. Evans, _Partial Differential Equations_, Chapter 6, §6.3.
* M. E. Taylor, _Partial Differential Equations I_, Chapter 4, §1 and §4.
-/

public section

noncomputable section

namespace TemperedDistribution

open MeasureTheory TauCeti Complex InnerProductSpace Laplacian
open scoped SchwartzMap Distributions ContDiff BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A real $`C^2` function {lean}`f` is a weak solution of $`-\Delta h = -\Delta f`, in the form of
the stationary Schrödinger equation with zero potential: this is Green's second identity. -/
private theorem integral_mul_neg_laplacian_add_zero_mul_eq {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ z, f z * (-Δ φ z + (0 : E → ℝ) z * φ z) = ∫ z, (-Δ f) z * φ z := by
  rw [integral_mul_neg_laplacian_add_mul_eq_integral_neg_laplacian_add_mul_mul hf φ hφ hφc]
  simp only [Pi.zero_apply, zero_mul, add_zero, Pi.neg_apply]

/-- *Elliptic regularity of the classical Laplacian.* A real $`C^2` function {lean}`f` with
{lean}`f` and $`\Delta f` in $`H^s(E)` lies in $`H^{s + 2}(E)`. -/
theorem mem_realSobolevFunctions_add_two_of_laplacian {s : ℝ} {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hmem : f ∈ realSobolevFunctions E s 2) (hΔ : Δ f ∈ realSobolevFunctions E s 2) :
    f ∈ realSobolevFunctions E (s + 2) 2 :=
  mem_realSobolevFunctions_add_two_of_integral_mul_neg_laplacian_add_mul_eq (P := 0) hmem
    (by simp only [Pi.zero_apply, zero_mul]; exact zero_mem _) (neg_mem hΔ)
    (integral_mul_neg_laplacian_add_zero_mul_eq hf)

/-- *The classical Laplacian is the distributional Laplacian.* If a real $`C^2` function {lean}`f`
and its classical Laplacian $`\Delta f` are square integrable, represented by {lean}`u` and
{lean}`v` in $`L^2(E)`, then the distributional Laplacian of {lean}`u` is {lean}`v`. -/
theorem laplacian_toTemperedDistribution_ofRealCLM_compLp {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {u v : Lp ℝ 2 (volume : Measure E)} (hu : u =ᵐ[volume] f) (hv : v =ᵐ[volume] Δ f) :
    Δ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u) : 𝓢'(E, ℂ)) =
      Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v) := by
  have hfu : MemLp f 2 volume := (Lp.memLp u).ae_eq hu
  have hfv : MemLp (Δ f) 2 volume := (Lp.memLp v).ae_eq hv
  -- The weak equation `-Δh = -Δf` gives `-Δu + u = u - v` as tempered distributions.
  have h := neg_laplacian_add_eq_of_integral_mul_neg_laplacian_add_mul_eq (P := 0) hfu
    (by simp only [Pi.zero_apply, zero_mul]; exact MemLp.zero')
    hfv.neg (integral_mul_neg_laplacian_add_zero_mul_eq hf) hu (uR := u - v) (by
      filter_upwards [Lp.coeFn_sub u v, hu, hv] with z h₁ h₂ h₃
      simp only [h₁, Pi.sub_apply, h₂, h₃, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, zero_mul,
        sub_zero]
      ring)
  have hsub : Complex.ofRealCLM.compLp (u - v) =
      Complex.ofRealCLM.compLp u - Complex.ofRealCLM.compLp v := by
    simpa only [ContinuousLinearMap.compLpₗ_apply] using
      map_sub (Complex.ofRealCLM.compLpₗ 2 (volume : Measure E)) u v
  rw [hsub, Lp.toTemperedDistribution_sub, one_smul] at h
  rw [← neg_inj, ← add_right_cancel_iff (a := (Lp.toTemperedDistribution
    (Complex.ofRealCLM.compLp u) : 𝓢'(E, ℂ))), h]
  abel

end TemperedDistribution

namespace BesselPotentialSpace

open MeasureTheory TemperedDistribution Laplacian
open scoped SchwartzMap ContDiff BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *Green's identity on the Bessel-potential scale.* For $`s \ge 0`, $`u \in H^{s+2}(E)` and a
smooth compactly supported real function {lean}`φ`, the $`L^2` functions of $`\Delta u` and
{lean}`u` satisfy $`\int (\Delta u)\, \varphi = \int u\, \Delta \varphi`. -/
theorem integral_inclusionLp_laplacianCLM_mul {s : ℝ} (hs : 0 ≤ s) (u : H^{s + 2}(E))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, inclusionLp hs (laplacianCLM s u) x * (φ x : ℂ) =
      ∫ x, inclusionLp (by linarith) u x * (Δ φ x : ℂ) := by
  -- Both sides are the tempered distributions of `Δu` and `u` evaluated at `φ` and `Δφ`.
  set ψ : 𝓢(E, ℂ) := (hc.toSchwartzMap hφ).postcompCLM Complex.ofRealCLM
  have hT : (inclusionLp hs (laplacianCLM s u) : 𝓢'(E, ℂ)) =
      Δ (inclusionLp (by linarith) u : 𝓢'(E, ℂ)) := by
    rw [toTemperedDistribution_inclusionLp, toTemperedDistribution_inclusionLp,
      toDistr_laplacianCLM]
  -- The Schwartz function of `φ` has the values of `φ`.
  have hcoe : ⇑(hc.toSchwartzMap hφ) = φ := funext (hc.toSchwartzMap_toFun hφ)
  have h := congrArg (fun T : 𝓢'(E, ℂ) ↦ T ψ) hT
  simp only [laplacian_apply_apply, ψ, SchwartzMap.laplacian_postcompCLM,
    Lp.toTemperedDistribution_apply, SchwartzMap.postcompCLM_apply,
    SchwartzMap.laplacian_apply, hcoe, Complex.ofRealCLM_apply, smul_eq_mul] at h
  rw [integral_congr_ae (.of_forall fun x ↦ mul_comm _ _), h]
  exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

end BesselPotentialSpace
