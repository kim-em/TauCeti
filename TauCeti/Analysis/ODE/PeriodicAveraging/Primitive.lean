/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Mean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# The primitive of a mean-subtracted function

{forward (full := TauCeti.PeriodicAveraging.primitive)}`PeriodicAveraging.primitive` is the
zero-based primitive of the mean-subtracted function used to solve the homological equation in
periodic averaging.
{forward (full := TauCeti.PeriodicAveraging.primitive_zero)}`PeriodicAveraging.primitive_zero`
states that it vanishes at zero, and
{forward (full := TauCeti.PeriodicAveraging.hasDerivAt_primitive)}`PeriodicAveraging.hasDerivAt_primitive`
gives the derivative $`f(t) - \operatorname{mean}(P, f)` for continuous $`f` with values in a
complete real normed space.

For a $`P`-periodic $`f` that is integrable over one period, the primitive is $`P`-periodic
({forward (full := TauCeti.PeriodicAveraging.primitive_periodic)}`PeriodicAveraging.primitive_periodic`).
When $`0 < P` and $`\|f\| \le M`, it is bounded by $`2 \cdot P \cdot M`
({forward (full := TauCeti.PeriodicAveraging.norm_primitive_le)}`PeriodicAveraging.norm_primitive_le`),
and by $`P \cdot M` when $`f` has mean zero
({forward (full := TauCeti.PeriodicAveraging.norm_primitive_le_of_mean_eq_zero)}`PeriodicAveraging.norm_primitive_le_of_mean_eq_zero`).
A continuous periodic function has a periodic primitive if and only if its mean vanishes
({forward (full := TauCeti.PeriodicAveraging.exists_periodic_hasDerivAt_iff_mean_eq_zero)}`PeriodicAveraging.exists_periodic_hasDerivAt_iff_mean_eq_zero`),
and primitives of $`f - \operatorname{mean}(P, f)` differ from
{forward (full := TauCeti.PeriodicAveraging.primitive)}`PeriodicAveraging.primitive` by a constant
({forward (full := TauCeti.PeriodicAveraging.eq_primitive_add_of_hasDerivAt)}`PeriodicAveraging.eq_primitive_add_of_hasDerivAt`).

{forward (full := TauCeti.PeriodicAveraging.centeredPrimitive)}`PeriodicAveraging.centeredPrimitive`
subtracts from the primitive its own period mean. It has the same derivative, is periodic, has mean
zero, and is the unique primitive of $`f - \operatorname{mean}(P, f)` with mean zero over a nonzero
period
({forward (full := TauCeti.PeriodicAveraging.eq_centeredPrimitive_of_hasDerivAt)}`PeriodicAveraging.eq_centeredPrimitive_of_hasDerivAt`).

## References

* J. A. Sanders, F. Verhulst and J. Murdock, _Averaging Methods in Nonlinear Dynamical Systems_,
  second edition, Springer, 2007, §2.8.
-/

public section

open MeasureTheory

namespace TauCeti.PeriodicAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The oriented integral from $`0` to {lean}`t` of {lean}`f` with its period mean over {lean}`P`
subtracted. Neither periodicity of {lean}`f` nor positivity of {lean}`P` is required. -/
noncomputable def primitive (P : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  ∫ s in 0..t, f s - mean P f

/-- The mean-subtracted primitive at {lean}`t` is the oriented integral from $`0` to {lean}`t`
of $`f(s) - \operatorname{mean}(P, f)`. -/
theorem primitive_def (P : ℝ) (f : ℝ → E) (t : ℝ) :
    primitive P f t = ∫ s in 0..t, f s - mean P f := by
  rfl

/-- The mean-subtracted primitive vanishes at $`0`. -/
@[simp] theorem primitive_zero (P : ℝ) (f : ℝ → E) : primitive P f 0 = 0 := by
  rw [primitive_def, intervalIntegral.integral_same]

/-- For continuous {lean}`f` with values in a complete real normed space, the derivative of
{lean}`primitive P f` at {lean}`t` is {lean}`f t - mean P f`. -/
theorem hasDerivAt_primitive [CompleteSpace E] (P : ℝ) {f : ℝ → E}
    (hf : Continuous f) (t : ℝ) : HasDerivAt (primitive P f) (f t - mean P f) t := by
  have hcont : Continuous (fun s => f s - mean P f) := hf.sub continuous_const
  have h := (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  convert h using 1
  funext x
  exact primitive_def P f x

/-- The mean-subtracted primitive vanishes after one period when {lean}`f` is integrable over it:
the integral of $`f - \operatorname{mean}(P, f)` from $`0` to {lean}`P` is zero. -/
theorem primitive_period {P : ℝ} {f : ℝ → E} (hf : IntervalIntegrable f volume 0 P) :
    primitive P f P = 0 := by
  rcases eq_or_ne P 0 with rfl | hP
  · exact primitive_zero 0 f
  by_cases hE : CompleteSpace E
  swap
  · rw [primitive_def, intervalIntegral.intervalIntegral_eq_integral_uIoc,
      integral_of_not_completeSpace hE, smul_zero]
  rw [primitive_def, intervalIntegral.integral_sub hf intervalIntegrable_const,
    integral_eq_smul_mean hP, intervalIntegral.integral_const, sub_zero, sub_self]

/-- The mean-subtracted primitive of an integrable {lean}`P`-periodic function is
{lean}`P`-periodic. -/
theorem primitive_periodic {P : ℝ} {f : ℝ → E} (hp : Function.Periodic f P)
    (hf : IntervalIntegrable f volume 0 P) : Function.Periodic (primitive P f) P := by
  rcases eq_or_ne P 0 with rfl | hP
  · intro t
    rw [add_zero]
  have hg : Function.Periodic (fun s => f s - mean P f) P := fun s => by
    simp only [hp s]
  have hint : ∀ a b, IntervalIntegrable (fun s => f s - mean P f) volume a b :=
    hg.intervalIntegrable₀ hP (hf.sub intervalIntegrable_const)
  intro t
  rw [primitive_def, hg.intervalIntegral_add_eq_add 0 t hint, zero_add, ← primitive_def,
    ← primitive_def, primitive_period hf, add_zero]

/-- If {lean}`f` is {lean}`P`-periodic and integrable over a positive period, and
$`f - \operatorname{mean}(P, f)` is bounded by {lean}`C`, then the mean-subtracted primitive is
bounded by $`P \cdot C`. -/
theorem norm_primitive_le_of_norm_sub_mean_le {P C : ℝ} (hP : 0 < P) {f : ℝ → E}
    (hp : Function.Periodic f P) (hf : IntervalIntegrable f volume 0 P)
    (hC : ∀ s, ‖f s - mean P f‖ ≤ C) (t : ℝ) : ‖primitive P f t‖ ≤ P * C := by
  obtain ⟨y, hy, hty⟩ := (primitive_periodic hp hf).exists_mem_Ico₀ hP t
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  rw [hty, primitive_def]
  calc ‖∫ s in 0..y, f s - mean P f‖ ≤ C * |y - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => hC s
    _ ≤ P * C := by
      rw [sub_zero, abs_of_nonneg hy.1, mul_comm]
      exact mul_le_mul_of_nonneg_right hy.2.le hC₀

/-- If {lean}`f` is {lean}`P`-periodic, integrable over a positive period, and bounded by {lean}`M`,
then the mean-subtracted primitive is bounded by $`2 \cdot P \cdot M`. -/
theorem norm_primitive_le {P M : ℝ} (hP : 0 < P) {f : ℝ → E} (hp : Function.Periodic f P)
    (hf : IntervalIntegrable f volume 0 P) (hM : ∀ s, ‖f s‖ ≤ M) (t : ℝ) :
    ‖primitive P f t‖ ≤ 2 * P * M := by
  have hC : ∀ s, ‖f s - mean P f‖ ≤ 2 * M := fun s =>
    (norm_sub_le _ _).trans <| by
      linarith [hM s, norm_mean_le_of_forall_norm_le (P := P) hM]
  rw [mul_assoc, mul_left_comm]
  exact norm_primitive_le_of_norm_sub_mean_le hP hp hf hC t

/-- If {lean}`f` is {lean}`P`-periodic, integrable over a positive period, bounded by {lean}`M`, and
has mean zero, then the mean-subtracted primitive is bounded by $`P \cdot M`. -/
theorem norm_primitive_le_of_mean_eq_zero {P M : ℝ} (hP : 0 < P) {f : ℝ → E}
    (hp : Function.Periodic f P) (hf : IntervalIntegrable f volume 0 P) (h₀ : mean P f = 0)
    (hM : ∀ s, ‖f s‖ ≤ M) (t : ℝ) : ‖primitive P f t‖ ≤ P * M :=
  norm_primitive_le_of_norm_sub_mean_le hP hp hf (fun s => by simpa [h₀] using hM s) t

/-- A function whose derivative is {lean}`f t - mean P f` everywhere is, at each {lean}`t` such that
{lean}`f` is integrable from $`0` to {lean}`t`, the mean-subtracted primitive plus its value at
$`0`. -/
theorem eq_primitive_add_of_hasDerivAt [CompleteSpace E] {P t : ℝ} {f F : ℝ → E}
    (hf : IntervalIntegrable f volume 0 t) (hF : ∀ t, HasDerivAt F (f t - mean P f) t) :
    F t = primitive P f t + F 0 := by
  rw [primitive_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
    (hf.sub intervalIntegrable_const), sub_add_cancel]

/-- A continuous {lean}`P`-periodic function has a {lean}`P`-periodic primitive if and only if its
mean over {lean}`P` vanishes. -/
theorem exists_periodic_hasDerivAt_iff_mean_eq_zero [CompleteSpace E] {P : ℝ} {f : ℝ → E}
    (hf : Continuous f) (hp : Function.Periodic f P) :
    (∃ F : ℝ → E, (∀ t, HasDerivAt F (f t) t) ∧ Function.Periodic F P) ↔ mean P f = 0 := by
  constructor
  · rintro ⟨F, hF, hFp⟩
    rw [mean_eq_smul_integral, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      (hf.intervalIntegrable 0 P), hFp.eq, sub_self, smul_zero]
  · intro h₀
    refine ⟨primitive P f, fun t => ?_, primitive_periodic hp (hf.intervalIntegrable 0 P)⟩
    simpa [h₀] using hasDerivAt_primitive P hf t

/-- The mean-subtracted primitive of a function integrable over the period interval is
integrable over that interval. -/
theorem intervalIntegrable_primitive {P : ℝ} {f : ℝ → E} (hf : IntervalIntegrable f volume 0 P) :
    IntervalIntegrable (primitive P f) volume 0 P := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (hf.sub (intervalIntegrable_const (c := mean P f))) Set.left_mem_uIcc
  exact ContinuousOn.intervalIntegrable (by simpa only [← primitive_def] using h)

/-- The centered primitive: the mean-subtracted primitive with its own period mean subtracted.
Neither periodicity of {lean}`f` nor positivity of {lean}`P` is required. -/
noncomputable def centeredPrimitive (P : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  primitive P f t - mean P (primitive P f)

/-- The centered primitive at {lean}`t` is {lean}`primitive P f t - mean P (primitive P f)`. -/
theorem centeredPrimitive_def (P : ℝ) (f : ℝ → E) (t : ℝ) :
    centeredPrimitive P f t = primitive P f t - mean P (primitive P f) := by
  rfl

/-- For continuous {lean}`f` with values in a complete real normed space, the derivative of
{lean}`centeredPrimitive P f` at {lean}`t` is {lean}`f t - mean P f`. -/
theorem hasDerivAt_centeredPrimitive [CompleteSpace E] (P : ℝ) {f : ℝ → E}
    (hf : Continuous f) (t : ℝ) : HasDerivAt (centeredPrimitive P f) (f t - mean P f) t :=
  (hasDerivAt_primitive P hf t).sub_const _

/-- The centered primitive of an integrable {lean}`P`-periodic function is {lean}`P`-periodic. -/
theorem centeredPrimitive_periodic {P : ℝ} {f : ℝ → E} (hp : Function.Periodic f P)
    (hf : IntervalIntegrable f volume 0 P) : Function.Periodic (centeredPrimitive P f) P :=
  fun t => by rw [centeredPrimitive_def, centeredPrimitive_def, primitive_periodic hp hf t]

/-- The centered primitive of a function integrable over the period interval has mean zero. -/
theorem mean_centeredPrimitive {P : ℝ} {f : ℝ → E}
    (hf : IntervalIntegrable f volume 0 P) : mean P (centeredPrimitive P f) = 0 := by
  rcases eq_or_ne P 0 with rfl | hP
  · exact mean_period_zero _
  by_cases hE : CompleteSpace E
  swap
  · exact mean_of_not_completeSpace hE _ _
  have h : centeredPrimitive P f = primitive P f - fun _ => mean P (primitive P f) := by
    funext t
    rw [centeredPrimitive_def, Pi.sub_apply]
  rw [h, mean_sub (intervalIntegrable_primitive hf) intervalIntegrable_const, mean_const hP,
    sub_self]

/-- Over a nonzero period, for {lean}`f` integrable on every bounded interval, the centered
primitive is the unique function with derivative $`f(t) - \operatorname{mean}(P, f)` everywhere and
with mean zero. -/
theorem eq_centeredPrimitive_of_hasDerivAt [CompleteSpace E] {P : ℝ} (hP : P ≠ 0)
    {f F : ℝ → E} (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hF : ∀ t, HasDerivAt F (f t - mean P f) t)
    (hF₀ : mean P F = 0) : F = centeredPrimitive P f := by
  have hFQ : F = primitive P f + fun _ => F 0 :=
    funext fun t => eq_primitive_add_of_hasDerivAt (hf 0 t) hF
  have hmean : mean P (primitive P f) + F 0 = 0 := by
    rw [← mean_const hP (F 0), ← mean_add (intervalIntegrable_primitive (hf 0 P))
      intervalIntegrable_const, ← hFQ, hF₀]
  funext t
  rw [centeredPrimitive_def, eq_primitive_add_of_hasDerivAt (hf 0 t) hF,
    eq_neg_of_add_eq_zero_right hmean, sub_eq_add_neg]

end TauCeti.PeriodicAveraging
