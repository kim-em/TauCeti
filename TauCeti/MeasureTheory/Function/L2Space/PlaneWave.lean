/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Fourier
import scripts.DocRoles

set_option doc.verso true

/-!
# Plane waves in $`L^2` of a finite measure

For a finite measure $`F` on a real inner product space $`E` and $`t : E`, the plane wave
$`\omega \mapsto \exp(i\langle \omega, t\rangle)` has modulus one, so it lies in every $`L^p(F)`, in
particular in $`L^2(F)`; {forward}`MeasureTheory.Measure.expLp` applied to $`F` and $`t` is this
element. The inner products of plane waves are values of the characteristic function,
$`\langle \operatorname{expLp}(F, s), \operatorname{expLp}(F, t)\rangle = \operatorname{charFun}(F, t - s)`
({forward}`MeasureTheory.Measure.inner_expLp_expLp`). For $`E` complete and second countable the
plane waves span a dense subspace of $`L^2(F)`
({forward}`MeasureTheory.Measure.span_expLp_closure_eq_top`): a function orthogonal to every plane
wave has vanishing Fourier integrals against $`F`, hence is zero by
{name}`MeasureTheory.Integrable.ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I`.

These are the ingredients of the spectral representation of a stationary random field
(M. L. Stein, _Interpolation of Spatial Data_, Springer, 1999, §2.5–2.6, pp. 23–26).

Adapted from {forward (full := MeasureTheory.Measure.expLp)}`expLp`,
{forward (full := MeasureTheory.Measure.inner_expLp_expLp)}`inner_expLp_expLp` and the source's
density lemma for the span of plane waves in B. Braams,
[lean-MSSS](https://github.com/bjbraams/lean-MSSS) ({url}`https://github.com/bjbraams/lean-MSSS`),
file MSSS/RandomFields/Spectral.lean.

## Main definitions

* {forward}`MeasureTheory.Measure.expLp` applied to $`F` and $`t`: the plane wave
  $`\omega \mapsto \exp(i\langle \omega, t\rangle)` as an element of $`L^2(F)`.

## Main results

* {forward}`MeasureTheory.Measure.coeFn_expLp`: $`\operatorname{expLp}(F, t)` is almost everywhere
  the plane wave.
* {forward}`MeasureTheory.Measure.inner_expLp_expLp`:
  $`\langle \operatorname{expLp}(F, s), \operatorname{expLp}(F, t)\rangle = \operatorname{charFun}(F, t - s)`.
* {forward}`MeasureTheory.Measure.span_expLp_closure_eq_top`: the plane waves span a dense subspace
  of $`L^2(F)`.
-/

public section

noncomputable section

open MeasureTheory Complex
open scoped ComplexConjugate ENNReal RealInnerProductSpace InnerProductSpace

namespace MeasureTheory.Measure

section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- The plane wave $`\omega \mapsto \exp(i\langle \omega, t\rangle)` lies in every $`L^p` of a
finite measure: it has modulus $`1`. -/
theorem memLp_exp_inner_mul_I {p : ℝ≥0∞} (F : Measure E) [IsFiniteMeasure F] (t : E) :
    MemLp (fun ω : E ↦ exp ((⟪ω, t⟫ : ℂ) * I)) p F := by
  refine MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ ?_)
  rw [norm_exp_ofReal_mul_I]

/-- The plane wave $`\omega \mapsto \exp(i\langle \omega, t\rangle)` as an element of $`L^2(F)`. -/
def expLp (F : Measure E) [IsFiniteMeasure F] (t : E) : Lp ℂ 2 F :=
  (memLp_exp_inner_mul_I F t).toLp _

/-- {lean}`expLp F t` is the $`L^2(F)` class of the plane wave
$`\omega \mapsto \exp(i\langle \omega, t\rangle)`. -/
theorem expLp_def (F : Measure E) [IsFiniteMeasure F] (t : E) :
    expLp F t = (memLp_exp_inner_mul_I F t).toLp _ := by
  rw [expLp]

/-- {lean}`expLp F t` is almost everywhere the plane wave
$`\omega \mapsto \exp(i\langle \omega, t\rangle)`. -/
theorem coeFn_expLp (F : Measure E) [IsFiniteMeasure F] (t : E) :
    expLp F t =ᵐ[F] fun ω ↦ exp ((⟪ω, t⟫ : ℂ) * I) := by
  rw [expLp_def]
  exact MemLp.coeFn_toLp _

/-- The $`L^2(F)` inner product of two plane waves is the characteristic function of {lean}`F` at
the difference of their frequencies. -/
@[simp] theorem inner_expLp_expLp (F : Measure E) [IsFiniteMeasure F] (s t : E) :
    ⟪expLp F s, expLp F t⟫_ℂ = charFun F (t - s) := by
  rw [L2.inner_def, charFun_apply]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expLp F s, coeFn_expLp F t] with ω hs ht
  rw [hs, ht, RCLike.inner_apply, ← TauCeti.exp_mul_conj_exp_inner, mul_comm]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- For {lean}`E` complete and second countable, the plane waves span a dense subspace of $`L^2(F)`.
-/
theorem span_expLp_closure_eq_top [CompleteSpace E] [SecondCountableTopology E]
    (F : Measure E) [IsFiniteMeasure F] :
    (Submodule.span ℂ (Set.range (expLp F))).topologicalClosure = ⊤ := by
  refine Submodule.topologicalClosure_eq_top_iff.mpr (eq_bot_iff.mpr fun g hg ↦ ?_)
  -- `g` is orthogonal to `expLp F (-t)`, so its Fourier integral at `t` vanishes.
  have h (t : E) : ∫ ω, g ω * exp ((⟪ω, t⟫ : ℂ) * I) ∂F = 0 := by
    rw [← (Submodule.mem_orthogonal _ g).mp hg _ (Submodule.subset_span ⟨-t, rfl⟩),
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expLp F (-t)] with ω hω
    rw [RCLike.inner_apply, hω, TauCeti.conj_exp_inner_mul_I, neg_neg]
  refine (Submodule.mem_bot ℂ).mpr (Lp.ext ?_)
  exact (Integrable.ae_eq_zero_of_forall_integral_mul_exp_inner_mul_I
    ((Lp.memLp g).integrable one_le_two) h).trans (Lp.coeFn_zero ℂ 2 F).symm

end MeasureTheory.Measure
