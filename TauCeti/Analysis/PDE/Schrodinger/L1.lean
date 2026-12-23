/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Dispersive
public import TauCeti.Analysis.PDE.Schrodinger.TemperedDistribution
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Young
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schrödinger propagator from $`L^1` to $`L^{\infty}`

On a finite-dimensional real inner product space $`E` of dimension $`n`, the Schrödinger propagator
$`S(t) = \exp(it\Delta)` is, for $`t \ne 0`, convolution with the kernel
$`K_t(x) = (4\pi i t)^{-n/2} \exp(i \|x\|^2 / (4t))` ({name}`TauCeti.schrodingerKernel`), whose
modulus is the constant $`(4\pi|t|)^{-n/2}`. The kernel representation and the dispersive estimate
$`\|S(t) f\|_{\infty} \le (4\pi|t|)^{-n/2} \|f\|_1` are proved in
{module}`TauCeti.Analysis.PDE.Schrodinger.Dispersive` for the $`L^2` functions which are also
integrable, the data on which the $`L^2` propagator acts. This file extends the estimate to all of
$`L^1` as a bounded operator.

The convolution $`K_t \star f`, $`x \mapsto \int K_t(x - y) f(y) \, dy`, is defined at every point
for every integrable $`f`, and it is a continuous function bounded by $`(4\pi|t|)^{-n/2} \|f\|_1`
({forward}`TauCeti.continuous_integral_schrodingerKernel_smul`,
{name}`TauCeti.norm_integral_schrodingerKernel_smul_le`). The kernel lies in $`L^{\infty}`
({forward}`TauCeti.memLp_top_schrodingerKernel`), so convolution with it from $`L^1` to
$`L^{\infty}` ({name}`MeasureTheory.Lp.convolutionL1Top`) gives the bounded operator

{forward}`TauCeti.schrodingerPropagatorL1` $`F\ t : L^1(E, F) \to L^{\infty}(E, F)`, a continuous
$`\mathbb{C}`-linear map $`f \mapsto K_t \star f`,

of norm at most $`(4\pi|t|)^{-n/2}` ({forward}`TauCeti.norm_schrodingerPropagatorL1_le`). For
$`t \ne 0` it is the Schrödinger propagator on $`L^1`:

* on the integrable $`L^2` functions it agrees almost everywhere with the unitary propagator
  {name}`TauCeti.schrodingerPropagator`
  ({forward}`TauCeti.schrodingerPropagatorL1_ae_eq_schrodingerPropagator`);
* on every $`f \in L^1` it agrees with the propagator
  {name}`TemperedDistribution.schrodingerPropagator` on tempered distributions: the tempered
  distribution $`S(t) f` is the bounded function $`K_t \star f`
  ({forward}`TemperedDistribution.schrodingerPropagator_toTemperedDistribution_eq_schrodingerPropagatorL1`).

So for every integrable $`f` and $`t \ne 0` the solution $`S(t) f` of the free Schrödinger equation
with initial value $`f`, a priori only a tempered distribution, is a bounded continuous function,
and $`\|S(t) f\|_{\infty} \le (4\pi|t|)^{-n/2} \|f\|_1`.

## The argument

The kernel is continuous and of constant modulus, so dominated convergence makes $`K_t \star f`
continuous and the triangle inequality bounds it. The two operators $`L^1 \to \mathcal{S}'`,
$`f \mapsto S(t) f` and $`f \mapsto K_t \star f`, are continuous, and they agree on Schwartz
functions, which lie in $`L^1 \cap L^2`, by the kernel representation of the $`L^2` propagator
({name}`TauCeti.schrodingerPropagator_ae_eq_integral`). Schwartz functions are dense in $`L^1`
({name}`ContinuousLinearMap.ext_schwartzMap_toLp`), so the two operators agree.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2.
-/

public section

noncomputable section

open MeasureTheory Complex Real
open scoped SchwartzMap ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The convolution with the Schrödinger kernel -/

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- For integrable {lean}`f`, the convolution $`x \mapsto \int K_t(x - y) f(y) \, dy` is continuous.
-/
theorem continuous_integral_schrodingerKernel_smul (t : ℝ) {f : E → F} (hf : Integrable f) :
    Continuous fun x ↦ ∫ y, schrodingerKernel t (x - y) • f y := by
  -- The integral is the convolution `f ⋆ K_t` along `(c, v) ↦ c • v`.
  refine (BddAbove.continuous_convolution_right_of_integrable
    (ContinuousLinearMap.lsmul ℂ ℂ (E := F)).flip
    ⟨_, Set.forall_mem_range.2 fun x ↦ (norm_schrodingerKernel t x).le⟩ hf
    (continuous_schrodingerKernel t)).congr fun x ↦ ?_
  simp only [convolution_def, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply]

/-- The Schrödinger kernel $`K_t` is essentially bounded. -/
theorem memLp_top_schrodingerKernel (t : ℝ) : MemLp (schrodingerKernel (E := E) t) ∞ volume :=
  memLp_top_of_bound (continuous_schrodingerKernel t).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun x ↦ (norm_schrodingerKernel t x).le)

variable (F) in
/-- *The Schrödinger propagator from $`L^1` to $`L^{\infty}`*: convolution with the kernel
$`K_t(x) = (4\pi i t)^{-n/2} \exp(i \|x\|^2 / (4t))`,
$`f \mapsto (x \mapsto \int K_t(x - y) f(y) \, dy)`, of norm at most $`(4\pi|t|)^{-n/2}`
({forward}`TauCeti.norm_schrodingerPropagatorL1_le`). It is the convolution operator
{name}`MeasureTheory.Lp.convolutionL1Top` with the class of $`K_t` in $`L^{\infty}`. For $`t \ne 0`
and complete {lean}`F` this is the propagator $`S(t) = \exp(it\Delta)` on $`L^1`
({forward}`TemperedDistribution.schrodingerPropagator_toTemperedDistribution_eq_schrodingerPropagatorL1`).
At $`t = 0`, where the propagator is the identity and has no such extension, it is a junk value. It
is also zero for incomplete {lean}`F`, where every Bochner integral vanishes, as
{name}`MeasureTheory.convolution` does. -/
def schrodingerPropagatorL1 (t : ℝ) :
    Lp F 1 (volume : Measure E) →L[ℂ] Lp F ∞ (volume : Measure E) :=
  Lp.convolutionL1Top F ((memLp_top_schrodingerKernel t).toLp _)

/-- $`S(t) f` is the convolution $`x \mapsto \int K_t(x - y) f(y) \, dy` almost everywhere. -/
theorem schrodingerPropagatorL1_ae_eq_integral (t : ℝ) (f : Lp F 1 (volume : Measure E)) :
    schrodingerPropagatorL1 F t f =ᵐ[volume] fun x ↦ ∫ y, schrodingerKernel t (x - y) • f y :=
  Lp.coeFn_convolutionL1Top (memLp_top_schrodingerKernel t).coeFn_toLp f

/-- *The dispersive estimate on $`L^1`*: the propagator $`S(t)` from $`L^1` to $`L^{\infty}` has
norm at most $`(4\pi|t|)^{-n/2}`. -/
theorem norm_schrodingerPropagatorL1_le (t : ℝ) :
    ‖schrodingerPropagatorL1 (E := E) F t‖ ≤ (4 * π * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  refine (Lp.norm_convolutionL1Top_le _).trans (Lp.norm_le_of_ae_bound_top (by positivity) ?_)
  filter_upwards [(memLp_top_schrodingerKernel t).coeFn_toLp] with x hx
  rw [hx, norm_schrodingerKernel]

/-- *The dispersive estimate on $`L^1`*: $`\|S(t) f\|_{\infty} \le (4\pi|t|)^{-n/2} \|f\|_1` for
every $`f \in L^1`.
-/
theorem norm_schrodingerPropagatorL1_apply_le (t : ℝ) (f : Lp F 1 (volume : Measure E)) :
    ‖schrodingerPropagatorL1 F t f‖ ≤ (4 * π * |t|) ^ (-(Module.finrank ℝ E : ℝ) / 2) * ‖f‖ :=
  (schrodingerPropagatorL1 F t).le_of_opNorm_le (norm_schrodingerPropagatorL1_le t) f

end NormedSpace

/-! ### Agreement with the propagator on $`L^2` and on tempered distributions -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *Agreement with the $`L^2` propagator.* For $`t \ne 0`, on a function lying both in $`L^1` and
in $`L^2`, the propagator from $`L^1` to $`L^{\infty}` agrees almost everywhere with the unitary
propagator {name}`TauCeti.schrodingerPropagator` on $`L^2`. -/
theorem schrodingerPropagatorL1_ae_eq_schrodingerPropagator {t : ℝ} (ht : t ≠ 0)
    {f : Lp F 1 (volume : Measure E)} {g : Lp F 2 (volume : Measure E)} (hfg : f =ᵐ[volume] g) :
    schrodingerPropagatorL1 F t f =ᵐ[volume] schrodingerPropagator F t g := by
  have hg : Integrable g := (L1.integrable_coeFn f).congr hfg
  filter_upwards [schrodingerPropagatorL1_ae_eq_integral t f,
    schrodingerPropagator_ae_eq_integral ht g hg] with x h₁ h₂
  rw [h₁, h₂]
  exact integral_congr_ae (hfg.mono fun y hy ↦ by simp only [hy])

end InnerProductSpace

end TauCeti

namespace TemperedDistribution

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *The Schrödinger propagator of an integrable function.* For $`t \ne 0` and $`f \in L^1(E, F)`,
the tempered distribution $`S(t) f` is the essentially bounded function
{lean}`TauCeti.schrodingerPropagatorL1 F t f`, the convolution of {lean}`f` with the Schrödinger
kernel. -/
theorem schrodingerPropagator_toTemperedDistribution_eq_schrodingerPropagatorL1 {t : ℝ}
    (ht : t ≠ 0) (f : Lp F 1 (volume : Measure E)) :
    schrodingerPropagator E F t (f : 𝓢'(E, F)) =
      (TauCeti.schrodingerPropagatorL1 F t f : 𝓢'(E, F)) := by
  -- Both sides are continuous linear in `f ∈ L¹`, and Schwartz functions are dense in `L¹`.
  refine DFunLike.congr_fun (ContinuousLinearMap.ext_schwartzMap_toLp ENNReal.one_ne_top
    (A := (schrodingerPropagator E F t).comp (Lp.toTemperedDistributionCLM F volume 1))
    (B := (Lp.toTemperedDistributionCLM F volume ∞).comp (schrodingerPropagatorL1 F t))
    fun φ ↦ ?_) f
  -- On a Schwartz function `φ`, both sides are the `L²` propagator of `φ`.
  have h₁₂ : (φ.toLp 1 : E → F) =ᵐ[volume] φ.toLp 2 :=
    (φ.coeFn_toLp one_ne_zero volume).trans (φ.coeFn_toLp two_ne_zero volume).symm
  simp only [ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply]
  rw [Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 h₁₂,
    schrodingerPropagator_toTemperedDistribution,
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff]
  exact (schrodingerPropagatorL1_ae_eq_schrodingerPropagator ht h₁₂).symm

end TemperedDistribution
