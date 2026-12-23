/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Two
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Interpolation
import scripts.DocRoles

set_option doc.verso true

/-!
# Interpolation and absorption in order-two parabolic Hölder spaces

For $`u` in the bounded order-two parabolic Hölder space {name}`TauCeti.ParabolicC2HolderSpace` with
parameters α, E, F and hab on the slab $`E \times [a, b]`, this file proves the supremum-norm
interpolation inequalities

* $`\|D_x u\|_{\infty} \le 2 \varepsilon^{-1} \|u\|_{\infty} + \varepsilon \|D_x^2 u\|_{\infty}` for
  every $`\varepsilon > 0`;
* $`\|D_x^2 u\|_{\infty} \le 32 \varepsilon^{-2} \|u\|_{\infty} + 2 \varepsilon^{\alpha} [D_x^2 u]_{\alpha,\mathrm{par}}`
  for every $`\varepsilon > 0`;
* $`\|\partial_t u\|_{\infty} \le 2 \varepsilon^{-2} \|u\|_{\infty} + \varepsilon^{\alpha} [\partial_t u]_{\alpha,\mathrm{par}}`
  for every $`\varepsilon > 0` with $`2 \varepsilon^2 \le b - a`.

The first two are the whole-space spatial interpolation inequalities applied to each time slice,
using that at a common time the parabolic distance is the spatial distance. The third is the
interpolation inequality on the interval $`[a, b]` applied to each spatial position, with the
temporal step $`\varepsilon^2`, using that at a common position the parabolic $`\alpha`-seminorm
controls the temporal $`\alpha / 2`-seminorm. A bounded time derivative also bounds every temporal
seminorm of exponent $`\gamma \le 1`:
$`[u]_{t,\gamma} \le \|\partial_t u\|_{\infty} + 2 \|u\|_{\infty}`.

For $`\alpha \le 1`, the value $`u` and the spatial gradient $`D_x u` are parabolically
$`\alpha`-Hölder, so they define bounded linear maps
{forward (full := TauCeti.ParabolicC2HolderSpace.valueHolderL)}`valueHolderL` and
{forward (full := TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL)}`spatialFDerivHolderL` into
the bounded parabolic Hölder space $`C_b^{\alpha,\alpha/2}`. Their norms satisfy the absorption
inequality

$`\|u\|_{\alpha,\mathrm{par}} + \|D_x u\|_{\alpha,\mathrm{par}} \le 7 \varepsilon^{1 - \alpha} \|u\| + 17 \varepsilon^{-(1 + \alpha)} \|u\|_{\infty}`

for $`0 < \varepsilon \le 1`, where $`\|u\|` is the order-two norm. For $`\alpha < 1` this gives,
for every $`\eta > 0`,
$`\|u\|_{\alpha,\mathrm{par}} + \|D_x u\|_{\alpha,\mathrm{par}} \le \eta \|u\| + C \|u\|_{\infty}`
with $`C` depending only on $`\alpha` and $`\eta`. All constants are independent of the spaces $`E`,
$`F` and of the slab. These are the estimates used to absorb lower-order terms in parabolic Schauder
estimates.

## Main declarations

* {forward}`TauCeti.ParabolicC2HolderSpace.norm_spatialFDerivL_le`,
  {forward}`TauCeti.ParabolicC2HolderSpace.norm_toBoundedContinuousFunction_spatialSecondFDerivL_le`
  and {forward}`TauCeti.ParabolicC2HolderSpace.norm_toBoundedContinuousFunction_timeDerivL_le`: the
  three interpolation inequalities.
* {forward}`TauCeti.ParabolicC2HolderSpace.timeEHolderNorm_le`: for $`\gamma \le 1`, the temporal
  $`\gamma`-seminorm is at most $`\|\partial_t u\|_{\infty} + 2 \|u\|_{\infty}`.
* {forward}`TauCeti.ParabolicC2HolderSpace.valueHolderL` and
  {forward}`TauCeti.ParabolicC2HolderSpace.spatialFDerivHolderL`: the value and the spatial gradient
  as continuous linear maps into the bounded parabolic Hölder space.
* {forward}`TauCeti.ParabolicC2HolderSpace.norm_valueHolderL_add_norm_spatialFDerivHolderL_le`,
  {forward}`TauCeti.ParabolicC2HolderSpace.norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul`
  and
  {forward}`TauCeti.ParabolicC2HolderSpace.exists_norm_valueHolderL_add_norm_spatialFDerivHolderL_le`:
  the absorption of the lower-order parabolic Hölder norms, with the separate bounds
  {forward}`TauCeti.ParabolicC2HolderSpace.norm_valueHolderL_le_mul` and
  {forward}`TauCeti.ParabolicC2HolderSpace.norm_spatialFDerivHolderL_le_mul`.
* {forward}`TauCeti.ParabolicC2HolderSpace.norm_valueHolderL_le_add_sq_mul`: the scale-explicit
  bound
  $`\|u\|_{\alpha,\mathrm{par}} \le (1 + 40 \rho^{-\alpha}) \|u\|_{\infty} + 2 \rho^2 ([D_x^2 u]_{\alpha,\mathrm{par}} + [\partial_t u]_{\alpha,\mathrm{par}})`,
  whose two sides scale in the same way under parabolic dilations.
* {forward}`TauCeti.ParabolicC2HolderSpace.norm_valueHolderL_le`: the interpolation inequality
  $`\|u\|_{\alpha,\mathrm{par}} \le 2 \tau \|u\| + (1 + 40 \tau^{-\alpha/2}) \|u\|_{\infty}` at a
  time step $`\tau`, which keeps track of the parabolic scale, as a consequence.

## References

* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 3.
* N. V. Krylov, _Lectures on elliptic and parabolic equations in Hölder spaces_, AMS, 1996.
-/

public section
noncomputable section

namespace TauCeti

open Set ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction

namespace ParabolicC2HolderSpace

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {hab : a < b}

/-! ### Supremum-norm interpolation -/

/-- *Interpolation inequality for the spatial gradient.* For every $`\varepsilon > 0`,
$`\|D_x u\|_{\infty} \le 2 \|u\|_{\infty} / \varepsilon + \|D_x^2 u\|_{\infty} \varepsilon`. -/
theorem norm_spatialFDerivL_le (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ} (hε : 0 < ε) :
    ‖spatialFDerivL f‖ ≤
      2 * ‖valueL f‖ / ε + ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ * ε := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  -- Each gradient slice is Lipschitz, with the supremum of the Hessian as constant.
  have hlip : HolderWith ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖₊ 1
      fun y ↦ spatialFDerivL f (slabMk y t) :=
    holderWith_one.2 (f.lipschitzWith_spatialFDerivL_slabMk t)
  simpa using hlip.norm_le_of_hasFDerivAt (f.hasSpatialFDerivAt t)
    (fun y ↦ (valueL f).norm_coe_le_norm (slabMk y t)) hε x

/-- *Interpolation inequality for the spatial Hessian.* For every $`\varepsilon > 0`,
$`\|D_x^2 u\|_{\infty} \le 32 \|u\|_{\infty} / \varepsilon^2 + 2 [D_x^2 u]_{\alpha,\mathrm{par}} \varepsilon^{\alpha}`.
-/
theorem norm_toBoundedContinuousFunction_spatialSecondFDerivL_le
    (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ} (hε : 0 < ε) :
    ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ ≤ 32 * ‖valueL f‖ / ε ^ 2 +
      2 * nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _) *
        ε ^ (α : ℝ) := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  -- Each time slice is `C²`, with the gradient and Hessian fields as derivatives.
  have hf : ContDiff ℝ 2 fun y ↦ f (slabMk y t) := by
    refine (contDiff_succ_iff_hasFDerivAt (n := 1)).2
      ⟨fun y ↦ spatialFDerivL f (slabMk y t), ?_, f.hasSpatialFDerivAt t⟩
    refine (contDiff_succ_iff_hasFDerivAt (n := 0)).2
      ⟨fun y ↦ spatialSecondFDerivL f (slabMk y t), ?_, f.hasSpatialSecondFDerivAt t⟩
    exact contDiff_zero.2 ((spatialSecondFDerivL f).continuous.comp (by fun_prop))
  -- At a common time the parabolic distance is the spatial one, so the second iterated
  -- derivative of each slice is `α`-Hölder with the parabolic seminorm as constant.
  have hH : HolderWith (nnHolderNorm α
      ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _)) α
      (iteratedFDeriv ℝ 2 fun y ↦ f (slabMk y t)) := by
    let e := (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm.trans
      (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm
    have he : (iteratedFDeriv ℝ 2 fun y ↦ f (slabMk y t)) =
        fun y ↦ e (spatialSecondFDerivL f (slabMk y t)) := by
      funext y
      ext m
      simp [e, f.iteratedFDeriv_two_apply, Fin.init]
    rw [he]
    intro y z
    simpa [edist_slabMk] using
      (spatialSecondFDerivL f).memHolder.holderWith (slabMk y t) (slabMk z t)
  -- The absorbed whole-space interpolation inequality for the slice.
  have h := hH.norm_iteratedFDeriv_add_two_le_of_norm_le (k := 0) hf
    (fun y ↦ by simpa using (valueL f).norm_coe_le_norm (slabMk y t))
    hε x
  -- As above, normalize `0 + 2` to `2` so that `norm_iteratedFDeriv_two` rewrites the
  -- slice Hessian to the spatial second derivative.
  change ‖iteratedFDeriv ℝ 2 _ x‖ ≤ _ at h
  rwa [f.norm_iteratedFDeriv_two, ← HolderSpace.toBoundedContinuousFunction_apply] at h

/-- *Interpolation inequality for the time derivative.* For every $`\varepsilon > 0` with
$`2 \varepsilon^2 \le b - a`, that is {lean}`ε ≤ √((b - a) / 2)`,
$`\|\partial_t u\|_{\infty} \le 2 \|u\|_{\infty} / \varepsilon^2 + [\partial_t u]_{\alpha,\mathrm{par}} \varepsilon^{\alpha}`.
-/
theorem norm_toBoundedContinuousFunction_timeDerivL_le (f : ParabolicC2HolderSpace α E F hab)
    {ε : ℝ} (hε : 0 < ε) (hεab : 2 * ε ^ 2 ≤ b - a) :
    ‖(timeDerivL f).toBoundedContinuousFunction‖ ≤ 2 * ‖valueL f‖ / ε ^ 2 +
      nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _) * ε ^ (α : ℝ) := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  -- At a common position the parabolic `α`-seminorm controls the temporal `α / 2`-seminorm.
  have hH : HolderOnWith (nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _))
      (α / 2) (timeExtension hab.le (timeDerivL f) x) (Icc a b) := fun s hs s' hs' ↦ by
    have h := (timeDerivL f).memHolder.holderWith (slabMk x ⟨s, hs⟩) (slabMk x ⟨s', hs'⟩)
    rw [edist_slabMk_same_space_rpow] at h
    simpa [timeExtension_def, projIcc_of_mem hab.le hs, projIcc_of_mem hab.le hs'] using h
  have hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt (timeExtension hab.le f x)
      (timeExtension hab.le (timeDerivL f) x s) (Icc a b) s := fun s hs ↦
    hasDerivWithinAt_timeExtension f x hs
  have hM : ∀ s ∈ Icc a b, ‖timeExtension hab.le f x s‖ ≤ ‖valueL f‖ := fun s _ ↦ by
    rw [timeExtension_def]
    exact (valueL f).norm_coe_le_norm _
  -- Interpolate in time with the step `ε²`.
  have h := hH.norm_le_of_hasDerivWithinAt_Icc hderiv hM (by positivity) hεab t.property
  have hpow : (ε ^ 2) ^ ((α / 2 : ℝ≥0) : ℝ) = ε ^ (α : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    congr 1
    push_cast
    ring
  rwa [hpow, timeExtension_of_mem, ← HolderSpace.toBoundedContinuousFunction_apply] at h

/-- A bounded time derivative makes the time slices Lipschitz:
$`[u]_{t,1} \le \|\partial_t u\|_{\infty}`. -/
private theorem timeEHolderNorm_one_le (f : ParabolicC2HolderSpace α E F hab) :
    timeEHolderNorm 1 (f : slab (E := E) a b → F) ≤
      ‖(timeDerivL f).toBoundedContinuousFunction‖₊ := by
  have h := timeEHolderNorm_one_le_of_hasDerivWithinAt
    (C := ‖(timeDerivL f).toBoundedContinuousFunction‖₊)
    (fun x s hs ↦ hasDerivWithinAt_timeExtension f x hs) fun x s _ ↦ by
      simpa only [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply, coe_nnNorm]
        using (timeDerivL f).toBoundedContinuousFunction.norm_coe_le_norm _
  rwa [timeExtension_space_slabTime] at h

/-- For $`\gamma \le 1`, the temporal {lean}`γ`-seminorm of an order-two map is at most
$`\|\partial_t u\|_{\infty} + 2 \|u\|_{\infty}`. -/
theorem timeEHolderNorm_le {γ : ℝ≥0} (hγ : γ ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    timeEHolderNorm γ (f : slab (E := E) a b → F) ≤
      ↑(‖(timeDerivL f).toBoundedContinuousFunction‖₊ + 2 * ‖valueL f‖₊) := by
  -- A bounded time derivative makes the time slices Lipschitz; at time differences larger than
  -- one, the oscillation bound wins.
  simpa only [NNReal.one_rpow, mul_one] using
    timeEHolderNorm_le_of_timeEHolderNorm_le (D := 2 * ‖valueL f‖₊) (timeEHolderNorm_one_le f)
      (fun p q ↦ by simpa using (valueL f).dist_le_two_norm p q) hγ one_pos

/-! ### Lower-order parabolic Hölder norms -/

/-- The parabolic seminorms of the value and of the spatial gradient, bounded by the existing
absorption estimate on slabs. -/
private theorem eHolderNorm_valueL_add_eHolderNorm_spatialFDerivL_le (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ≥0} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    eHolderNorm α (valueL f : slab (E := E) a b → F) +
        eHolderNorm α (spatialFDerivL f : slab (E := E) a b → E →L[ℝ] F) ≤
      ↑(6 * ε ^ (1 - (α : ℝ)) *
          (‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖₊ +
            ‖(timeDerivL f).toBoundedContinuousFunction‖₊ +
            nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _) +
            nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _)) +
        14 * ε ^ (-(1 + (α : ℝ))) * ‖valueL f‖₊) := by
  have h := ParabolicSpaceTime.eHolderNorm_add_eHolderNorm_le hα hε hε₁
    (fun t ht y ↦ f.hasFDerivAt_timeExtension ht y)
    (fun t ht y ↦ f.hasFDerivAt_timeExtension_spatialFDerivL ht y)
    (fun y t ht ↦ f.hasDerivWithinAt_timeExtension y ht)
    (M₀ := ‖valueL f‖₊) (M₂ := ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖₊)
    (Mₜ := ‖(timeDerivL f).toBoundedContinuousFunction‖₊)
    (H₂ := nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _))
    (Hₜ := nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _))
    (fun y t _ ↦ by
      rw [timeExtension_def, coe_nnNorm]
      exact (valueL f).norm_coe_le_norm _)
    (fun y t _ ↦ by
      simpa only [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply, coe_nnNorm]
        using (spatialSecondFDerivL f).toBoundedContinuousFunction.norm_coe_le_norm _)
    (fun y t _ ↦ by
      simpa only [timeExtension_def, HolderSpace.toBoundedContinuousFunction_apply, coe_nnNorm]
        using (timeDerivL f).toBoundedContinuousFunction.norm_coe_le_norm _)
    (by
      rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
        (spatialSecondFDerivL f).memHolder.coe_nnHolderNorm_eq_eHolderNorm])
    (by
      rw [timeExtension_space_slabTime, ← HolderSpace.coe_toBoundedContinuousFunction,
        (timeDerivL f).memHolder.coe_nnHolderNorm_eq_eHolderNorm])
  rwa [timeExtension_space_slabTime, timeExtension_space_slabTime] at h

/-- For $`\alpha \le 1`, the value of a bounded order-two parabolic Hölder map is parabolically
{lean}`α`-Hölder. -/
theorem memHolder_valueL (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    MemHolder α (valueL f : slab (E := E) a b → F) := by
  have h := eHolderNorm_valueL_add_eHolderNorm_spatialFDerivL_le hα f one_pos le_rfl
  exact eHolderNorm_lt_top.1 ((le_self_add.trans h).trans_lt ENNReal.coe_lt_top)

/-- For $`\alpha \le 1`, the spatial gradient of a bounded order-two parabolic Hölder map is
parabolically {lean}`α`-Hölder. -/
theorem memHolder_spatialFDerivL (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    MemHolder α (spatialFDerivL f : slab (E := E) a b → E →L[ℝ] F) := by
  have h := eHolderNorm_valueL_add_eHolderNorm_spatialFDerivL_le hα f one_pos le_rfl
  exact eHolderNorm_lt_top.1 ((le_add_self.trans h).trans_lt ENNReal.coe_lt_top)

/-- The absorption estimate written with the explicit lower-order norms
$`\|u\|_{\infty} + [u]_{\alpha,\mathrm{par}} + \|D_x u\|_{\infty} + [D_x u]_{\alpha,\mathrm{par}}`.
-/
private theorem norm_valueL_add_nnHolderNorm_add_le (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖valueL f‖ + nnHolderNorm α (valueL f : slab (E := E) a b → F) +
        (‖spatialFDerivL f‖ +
          nnHolderNorm α (spatialFDerivL f : slab (E := E) a b → E →L[ℝ] F)) ≤
      7 * ε ^ (1 - (α : ℝ)) * ‖f‖ + 17 * ε ^ (-(1 + (α : ℝ))) * ‖valueL f‖ := by
  lift ε to ℝ≥0 using hε.le
  have hε' : 0 < ε := NNReal.coe_pos.1 hε
  have h := eHolderNorm_valueL_add_eHolderNorm_spatialFDerivL_le hα f hε' hε₁
  rw [← (memHolder_valueL hα f).coe_nnHolderNorm_eq_eHolderNorm,
    ← (memHolder_spatialFDerivL hα f).coe_nnHolderNorm_eq_eHolderNorm, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at h
  push_cast at h
  -- The top-order quantities and the Hessian supremum are bounded by the order-two norm.
  have hN : ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ +
      ‖(timeDerivL f).toBoundedContinuousFunction‖ +
      nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _) +
      nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _) ≤ ‖f‖ := by
    rw [norm_def]
    linarith [norm_nonneg (valueL f), norm_nonneg (spatialFDerivL f)]
  have hM₂ : ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ ≤ ‖f‖ :=
    le_trans (by linarith [NNReal.coe_nonneg (nnHolderNorm α
      ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _)),
      NNReal.coe_nonneg (nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _)),
      norm_nonneg (timeDerivL f).toBoundedContinuousFunction]) hN
  have hD := f.norm_spatialFDerivL_le hε
  -- Compare the powers of `ε ≤ 1`.
  have hε₁' : (ε : ℝ) ≤ 1 := hε₁
  have hpow₁ : (ε : ℝ) ≤ ε ^ (1 - (α : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε hε₁' (by linarith [α.coe_nonneg] :
      1 - (α : ℝ) ≤ 1)
  have hpow₂ : (ε : ℝ)⁻¹ ≤ ε ^ (-(1 + (α : ℝ))) := by
    simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_ge hε hε₁'
      (by linarith [α.coe_nonneg] : -(1 + (α : ℝ)) ≤ -1)
  have hpow₃ : (1 : ℝ) ≤ ε ^ (-(1 + (α : ℝ))) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁' (by linarith [α.coe_nonneg])
  have hM₀ := norm_nonneg (valueL f)
  have hf := norm_nonneg f
  have hP : (0 : ℝ) ≤ ε ^ (1 - (α : ℝ)) := by positivity
  have hdiv : 2 * ‖valueL f‖ / ε = 2 * (ε : ℝ)⁻¹ * ‖valueL f‖ := by ring
  rw [hdiv] at hD
  nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 6 * ε ^ (1 - (α : ℝ))),
    mul_le_mul_of_nonneg_right hpow₂ hM₀, mul_le_mul_of_nonneg_right hpow₃ hM₀,
    mul_le_mul hpow₁ hM₂ (norm_nonneg _) hP]

/-- For $`\alpha \le 1`, the inclusion of the value into the bounded parabolic Hölder space
$`C_b^{\alpha,\alpha/2}` on the slab, as a continuous linear map. -/
def valueHolderL (hα : α ≤ 1) :
    ParabolicC2HolderSpace α E F hab →L[ℝ] HolderSpace α (slab (E := E) a b) F :=
  LinearMap.mkContinuous
    { toFun f := HolderSpace.ofBoundedContinuousFunction (valueL f) (memHolder_valueL hα f)
      map_add' f g := HolderSpace.ext fun p ↦ by simp [HolderSpace.add_apply]
      map_smul' c f := HolderSpace.ext fun p ↦ by simp [HolderSpace.smul_apply] }
    24 fun f ↦ by
      have h := norm_valueL_add_nnHolderNorm_add_le hα f one_pos le_rfl
      have hD := add_nonneg (norm_nonneg (spatialFDerivL f)) (NNReal.coe_nonneg
        (nnHolderNorm α (spatialFDerivL f : slab (E := E) a b → E →L[ℝ] F)))
      have hv := norm_valueL_le f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, HolderSpace.norm_def,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
      simp only [Real.one_rpow] at h
      linarith

/-- For $`\alpha \le 1`, the inclusion of the spatial gradient into the bounded parabolic Hölder
space $`C_b^{\alpha,\alpha/2}` on the slab, as a continuous linear map. -/
def spatialFDerivHolderL (hα : α ≤ 1) :
    ParabolicC2HolderSpace α E F hab →L[ℝ] HolderSpace α (slab (E := E) a b) (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun f := HolderSpace.ofBoundedContinuousFunction (spatialFDerivL f)
        (memHolder_spatialFDerivL hα f)
      map_add' f g := HolderSpace.ext fun p ↦ by simp [HolderSpace.add_apply]
      map_smul' c f := HolderSpace.ext fun p ↦ by simp [HolderSpace.smul_apply] }
    24 fun f ↦ by
      have h := norm_valueL_add_nnHolderNorm_add_le hα f one_pos le_rfl
      have hV := add_nonneg (norm_nonneg (valueL f)) (NNReal.coe_nonneg
        (nnHolderNorm α (valueL f : slab (E := E) a b → F)))
      have hv := norm_valueL_le f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, HolderSpace.norm_def,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
      simp only [Real.one_rpow] at h
      linarith

@[simp]
theorem toBoundedContinuousFunction_valueHolderL (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) :
    (valueHolderL hα f).toBoundedContinuousFunction = valueL f := by
  simp [valueHolderL]

@[simp]
theorem valueHolderL_apply (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) : valueHolderL hα f p = f p := by
  rw [← HolderSpace.toBoundedContinuousFunction_apply, toBoundedContinuousFunction_valueHolderL,
    valueL_apply]

@[simp]
theorem toBoundedContinuousFunction_spatialFDerivHolderL (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) :
    (spatialFDerivHolderL hα f).toBoundedContinuousFunction = spatialFDerivL f := by
  simp [spatialFDerivHolderL]

@[simp]
theorem spatialFDerivHolderL_apply (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a b) : spatialFDerivHolderL hα f p = spatialFDerivL f p := by
  rw [← HolderSpace.toBoundedContinuousFunction_apply,
    toBoundedContinuousFunction_spatialFDerivHolderL]

/-- *Absorption of the lower-order parabolic Hölder norms.* For $`\alpha \le 1` and
$`0 < \varepsilon \le 1`,

$`\|u\|_{\alpha,\mathrm{par}} + \|D_x u\|_{\alpha,\mathrm{par}} \le 7 \varepsilon^{1 - \alpha} \|u\| + 17 \varepsilon^{-(1 + \alpha)} \|u\|_{\infty}`,

where the left side uses the supremum-plus-Hölder norms of $`C_b^{\alpha,\alpha/2}` and $`\|u\|` is
the order-two norm. The constants depend neither on the spaces nor on the slab. -/
theorem norm_valueHolderL_add_norm_spatialFDerivHolderL_le (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖valueHolderL hα f‖ + ‖spatialFDerivHolderL hα f‖ ≤
      7 * ε ^ (1 - (α : ℝ)) * ‖f‖ + 17 * ε ^ (-(1 + (α : ℝ))) * ‖valueL f‖ := by
  rw [HolderSpace.norm_def, HolderSpace.norm_def, toBoundedContinuousFunction_valueHolderL,
    toBoundedContinuousFunction_spatialFDerivHolderL, add_assoc]
  exact (add_assoc _ _ _).symm.trans_le (norm_valueL_add_nnHolderNorm_add_le hα f hε hε₁)

/-- *Absorption into the order-two norm.* For $`\alpha \le 1`, the lower-order parabolic Hölder
norms satisfy $`\|u\|_{\alpha,\mathrm{par}} + \|D_x u\|_{\alpha,\mathrm{par}} \le 24 \|u\|`,
uniformly over the spaces and the slab. -/
theorem norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul (hα : α ≤ 1)
    (f : ParabolicC2HolderSpace α E F hab) :
    ‖valueHolderL hα f‖ + ‖spatialFDerivHolderL hα f‖ ≤ 24 * ‖f‖ := by
  have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le hα f one_pos le_rfl
  simp only [Real.one_rpow, mul_one] at h
  linarith [norm_valueL_le f]

/-- The parabolic Hölder norm of the value is at most $`24 \|u\|`. -/
theorem norm_valueHolderL_le_mul (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    ‖valueHolderL hα f‖ ≤ 24 * ‖f‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans
    (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα f)

/-- The parabolic Hölder norm of the spatial gradient is at most $`24 \|u\|`. -/
theorem norm_spatialFDerivHolderL_le_mul (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) :
    ‖spatialFDerivHolderL hα f‖ ≤ 24 * ‖f‖ :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans
    (norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα f)

/-- *Absorption with a prescribed small constant.* For $`\alpha < 1` and every $`\eta > 0` there is
a constant $`C`, depending only on {lean}`α` and {lean}`η`, such that on every slab
$`\|u\|_{\alpha,\mathrm{par}} + \|D_x u\|_{\alpha,\mathrm{par}} \le \eta \|u\| + C \|u\|_{\infty}`.
-/
theorem exists_norm_valueHolderL_add_norm_spatialFDerivHolderL_le (hα : α < 1) {η : ℝ}
    (hη : 0 < η) : ∃ C : ℝ, ∀ {a b : ℝ} {hab : a < b} (f : ParabolicC2HolderSpace α E F hab),
      ‖valueHolderL hα.le f‖ + ‖spatialFDerivHolderL hα.le f‖ ≤ η * ‖f‖ + C * ‖valueL f‖ := by
  have hα' : 0 < 1 - (α : ℝ) := sub_pos.2 (by exact_mod_cast hα)
  -- Choose `ε ≤ 1` with `7 ε^(1 - α) ≤ η`.
  set ε := min 1 ((η / 7) ^ (1 - (α : ℝ))⁻¹)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hpow : 7 * ε ^ (1 - (α : ℝ)) ≤ η := by
    have h := Real.rpow_le_rpow hε.le (min_le_right _ _) hα'.le
    rw [Real.rpow_inv_rpow (by positivity) hα'.ne'] at h
    linarith
  refine ⟨17 * ε ^ (-(1 + (α : ℝ))), fun f ↦ ?_⟩
  refine (norm_valueHolderL_add_norm_spatialFDerivHolderL_le hα.le f hε
    (min_le_left _ _)).trans ?_
  gcongr

/-! ### Scale-explicit interpolation -/

/-- The parabolic seminorm of the value at the spatial scale {lean}`ρ` and the temporal scale
$`\rho^2`, in terms of the suprema of $`u`, $`D_x u` and $`\partial_t u`. -/
private theorem nnHolderNorm_valueL_le (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) {ρ : ℝ}
    (hρ : 0 < ρ) :
    (nnHolderNorm α (valueL f : slab (E := E) a b → F) : ℝ) ≤
      ‖spatialFDerivL f‖ * ρ ^ (1 - (α : ℝ)) + 2 * ‖valueL f‖ * ρ ^ (-(α : ℝ)) +
        (‖(timeDerivL f).toBoundedContinuousFunction‖ * (ρ ^ 2) ^ (1 - (α : ℝ) / 2) +
          2 * ‖valueL f‖ * (ρ ^ 2) ^ (-((α : ℝ) / 2))) := by
  -- Spatial and temporal Lipschitz bounds of `u`, from `D_x u` and `∂ₜ u`.
  have h₁ := spaceEHolderNorm_one_le_of_hasFDerivAt (C := ‖spatialFDerivL f‖₊)
    (fun t ht y ↦ hasFDerivAt_timeExtension f ht y) fun y t _ ↦ by
      simpa only [timeExtension_def, coe_nnNorm] using (spatialFDerivL f).norm_coe_le_norm _
  rw [timeExtension_space_slabTime] at h₁
  have h₂ := timeEHolderNorm_one_le f
  -- The parabolic seminorm at the spatial scale `ρ` and the temporal scale `ρ²`.
  lift ρ to ℝ≥0 using hρ.le
  have hρ' : 0 < ρ := by exact_mod_cast hρ
  have h := eHolderNorm_le_of_spaceEHolderNorm_le_of_timeEHolderNorm_le h₁ h₂
    (D := 2 * ‖valueL f‖₊) (fun p q ↦ by simpa using (valueL f).dist_le_two_norm p q) hα
    (by rw [div_le_iff₀ two_pos]; exact hα.trans (by norm_num)) hρ' (pow_pos hρ' 2)
  rw [← (memHolder_valueL hα f).coe_nnHolderNorm_eq_eHolderNorm, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at h
  push_cast at h
  exact h

/-- *Scale-explicit interpolation for the value.* For $`\alpha \le 1` and every spatial scale
$`\rho > 0` with $`2 \rho^2 \le b - a`, the parabolic Hölder norm of the value of
$`u \in C_b^{2+\alpha,1+\alpha/2}` satisfies

$`\|u\|_{\alpha,\mathrm{par}} \le (1 + 40 \rho^{-\alpha}) \|u\|_{\infty} + 2 \rho^2 ([D_x^2 u]_{\alpha,\mathrm{par}} + [\partial_t u]_{\alpha,\mathrm{par}})`.

Under the parabolic dilation $`(x, t) \mapsto (\rho x, \rho^2 t)` the two sides scale in the same
way, so {lean}`ρ` may be taken comparable to the square root of a time scale, as in estimates
weighted by the distance to the initial time. -/
theorem norm_valueHolderL_le_add_sq_mul (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab)
    {ρ : ℝ} (hρ : 0 < ρ) (hρab : 2 * ρ ^ 2 ≤ b - a) :
    ‖valueHolderL hα f‖ ≤ (1 + 40 * ρ ^ (-(α : ℝ))) * ‖valueL f‖ +
      2 * ρ ^ 2 * (nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _) +
        nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _)) := by
  have h := nnHolderNorm_valueL_le hα f hρ
  -- Powers of `ρ`, with `r = ρ^(-α)`.
  set r : ℝ := ρ ^ (-(α : ℝ)) with hr
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hr0 : 0 ≤ r := by positivity
  have hρ₁ : ρ ^ (1 - (α : ℝ)) = ρ * r := by
    rw [sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one]
  have hsq (x : ℝ) : (ρ ^ 2) ^ x = ρ ^ (2 * x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  have hρ₂ : (ρ ^ 2) ^ (1 - (α : ℝ) / 2) = ρ ^ 2 * r := by
    rw [hsq, show 2 * (1 - (α : ℝ) / 2) = 2 + -α by ring, Real.rpow_add hρ, Real.rpow_two]
  have hρ₃ : (ρ ^ 2) ^ (-((α : ℝ) / 2)) = r := by
    rw [hsq, hr]
    ring_nf
  have hαr : ρ ^ (α : ℝ) * r = 1 := by
    rw [hr, ← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
  rw [hρ₁, hρ₂, hρ₃] at h
  -- Interpolate the suprema of `D_x u`, `D_x² u` and `∂ₜ u` at the same scales.
  have hD := (mul_le_mul_of_nonneg_right (f.norm_spatialFDerivL_le hρ)
    (by positivity : (0 : ℝ) ≤ ρ * r)).trans_eq
    (show _ = 2 * ‖valueL f‖ * r + ‖(spatialSecondFDerivL f).toBoundedContinuousFunction‖ *
      (ρ ^ 2 * r) by field_simp)
  have h₂ := (mul_le_mul_of_nonneg_right
    (f.norm_toBoundedContinuousFunction_spatialSecondFDerivL_le hρ)
    (by positivity : (0 : ℝ) ≤ ρ ^ 2 * r)).trans_eq
    (show _ = 32 * ‖valueL f‖ * r + 2 * nnHolderNorm α
      ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _) * ρ ^ 2 *
        (ρ ^ (α : ℝ) * r) by field_simp)
  have hₜ := (mul_le_mul_of_nonneg_right
    (f.norm_toBoundedContinuousFunction_timeDerivL_le hρ hρab)
    (by positivity : (0 : ℝ) ≤ ρ ^ 2 * r)).trans_eq
    (show _ = 2 * ‖valueL f‖ * r + nnHolderNorm α
      ((timeDerivL f).toBoundedContinuousFunction : _ → _) * ρ ^ 2 *
        (ρ ^ (α : ℝ) * r) by field_simp)
  rw [hαr] at h₂ hₜ
  rw [HolderSpace.norm_def, toBoundedContinuousFunction_valueHolderL]
  have := NNReal.coe_nonneg (nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _))
  nlinarith

/-- *Interpolation at a time scale.* For $`\alpha \le 1` and a time step $`\tau > 0` with
$`2 \tau \le b - a`, the parabolic Hölder norm of the value of an order-two map satisfies

$`\|u\|_{\alpha,\mathrm{par}} \le 2 \tau \|u\| + (1 + 40 \tau^{-\alpha/2}) \|u\|_{\infty}`.

Both coefficients are explicit in the time step {lean}`τ`, so this form keeps track of the scale,
unlike {name}`norm_valueHolderL_add_norm_spatialFDerivHolderL_le`. It is
{name}`norm_valueHolderL_le_add_sq_mul` at the spatial scale $`\sqrt{\tau}`, with the top-order
seminorms bounded by the full norm. -/
theorem norm_valueHolderL_le (hα : α ≤ 1) (f : ParabolicC2HolderSpace α E F hab) {τ : ℝ}
    (hτ : 0 < τ) (hτab : 2 * τ ≤ b - a) :
    ‖valueHolderL hα f‖ ≤ 2 * τ * ‖f‖ + (1 + 40 * τ ^ (-((α : ℝ) / 2))) * ‖valueL f‖ := by
  obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = τ :=
    ⟨√τ, Real.sqrt_pos.2 hτ, Real.sq_sqrt hτ.le⟩
  have e : (ρ ^ 2) ^ (-((α : ℝ) / 2)) = ρ ^ (-(α : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    congr 1
    push_cast
    ring
  have hN : (nnHolderNorm α ((spatialSecondFDerivL f).toBoundedContinuousFunction : _ → _) : ℝ) +
      nnHolderNorm α ((timeDerivL f).toBoundedContinuousFunction : _ → _) ≤ ‖f‖ := by
    rw [norm_def]
    linarith [norm_nonneg (valueL f), norm_nonneg (spatialFDerivL f),
      norm_nonneg (spatialSecondFDerivL f).toBoundedContinuousFunction,
      norm_nonneg (timeDerivL f).toBoundedContinuousFunction]
  rw [e]
  have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 2 * ρ ^ 2)
  linarith [norm_valueHolderL_le_add_sq_mul hα f hρ hτab]

end ParabolicC2HolderSpace

end TauCeti
