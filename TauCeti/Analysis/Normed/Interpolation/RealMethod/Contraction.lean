/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Couples whose second space embeds contractively in the first

Let $`(X_0, X_1)` be a compatible couple, and suppose that $`X_1` embeds in $`X_0` without
increasing norms: there is a map $`\iota : X_1 \to X_0` with
$`\operatorname{embed}_0(\iota(x)) = \operatorname{embed}_1(x)` and $`\|\iota x\| \le \|x\|`.
Examples are the Bessel-potential couples $`(H^{s_0,p}, H^{s_1,p})` with $`s_0 \le s_1`, or the
couple $`(X, X)`.

Then the sum $`X_0 + X_1` is $`X_0` with its own norm
({forward (full := TauCeti.CompatibleCouple.norm_fstToSum_of_norm_le)}`CompatibleCouple.norm_fstToSum_of_norm_le`):
in a decomposition $`x = y_0 + y_1`, the vector $`x = y_0 + \iota y_1` has norm at most
$`\|y_0\| + \|y_1\|`. For an element $`x \in X_1` whose two norms agree, $`\|\iota x\| = \|x\|`,
Peetre's $`K`-functional is the same as for the couple $`(X, X)`,

$`K(t, x) = \min(1, t) \cdot \|x\|`
({forward (full := TauCeti.CompatibleCouple.kFunctional_sndToSum_of_norm_le)}`CompatibleCouple.kFunctional_sndToSum_of_norm_le`),

since $`x = x + 0 = 0 + x` gives the upper bound and the sum norm the lower bound. So its real
interpolation norm is $`c_{\theta,q} \|x\|`, where $`c_{\theta,q}` is
{name (full := TauCeti.CompatibleCouple.kMethodConst)}`CompatibleCouple.kMethodConst`
({forward (full := TauCeti.CompatibleCouple.kMethodENorm_sndToSum_of_norm_le)}`CompatibleCouple.kMethodENorm_sndToSum_of_norm_le`):
$`1` for $`q = \infty` and $`0 \le \theta \le 1`
({name (full := TauCeti.CompatibleCouple.kMethodConst_top)}`CompatibleCouple.kMethodConst_top`), and
$`\sqrt{2}` for $`\theta = 1 / 2`, $`q = 2`
({name (full := TauCeti.CompatibleCouple.kMethodConst_half_two)}`CompatibleCouple.kMethodConst_half_two`).
The interpolation norm need not agree with the norms of $`x` in $`X_0` and $`X_1`, even when these
agree with each other, and it depends on $`q`.

## Main declarations

* {forward}`TauCeti.CompatibleCouple.norm_fstToSum_of_norm_le`: the sum norm on $`X_0` is the norm
  of $`X_0`.
* {forward}`TauCeti.CompatibleCouple.kFunctional_fstToSum_eq_iInf`: for $`x \in X_0`,
  $`K(t, x) = \inf_y (\|x - \iota y\| + t \|y\|)`.
* {forward}`TauCeti.CompatibleCouple.kFunctional_sndToSum_of_norm_le`:
  $`K(t, x) = \min(1, t) \cdot \|x\|` when the two norms of $`x` agree.
* {forward}`TauCeti.CompatibleCouple.kMethodENorm_sndToSum_of_norm_le`: then
  $`\|x\|_{\theta,q} = c_{\theta,q} \|x\|`.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223,
  Springer, 1976, §3.1.
-/

public noncomputable section

open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {ι : X₁ → X₀}

/-- A map $`\iota : X_1 \to X_0` compatible with the embeddings identifies {lean}`X₁` inside the sum
space: {lean}`ι x` and {lean}`x` are the same element of $`X_0 + X_1`. -/
theorem fstToSum_eq_sndToSum (hι : ∀ x, C.embed₀ (ι x) = C.embed₁ x) (x : X₁) :
    C.fstToSum (ι x) = C.sndToSum x :=
  C.sumSpace_ext (by rw [sumSpaceEmbed_fstToSum, sumSpaceEmbed_sndToSum, hι])

/-- *The sum norm on {lean}`X₀`.* If {lean}`X₁` embeds in {lean}`X₀` without increasing norms, the
norm of $`x \in X_0` in the sum space $`X_0 + X_1` is its norm in {lean}`X₀`. -/
theorem norm_fstToSum_of_norm_le (hι : ∀ x, C.embed₀ (ι x) = C.embed₁ x)
    (hιn : ∀ x, ‖ι x‖ ≤ ‖x‖) (x : X₀) : ‖C.fstToSum x‖ = ‖x‖ := by
  refine le_antisymm (C.norm_fstToSum_le x) ((C.le_norm_sumSpace_iff).2 fun y₀ y₁ hy ↦ ?_)
  -- Pushing `y₁` into `X₀`, the decomposition reads `x = y₀ + ι y₁` in `X₀`.
  have hx : x = y₀ + ι y₁ := C.fstToSum_injective <| by
    rw [map_add, fstToSum_eq_sndToSum hι, hy]
  rw [hx]
  exact (norm_add_le _ _).trans (by gcongr; exact hιn y₁)

/-- *The $`K`-functional on {lean}`X₀`.* If $`\iota : X_1 \to X_0` is compatible with the
embeddings, then a decomposition of $`x \in X_0` in the sum space is determined by its
{lean}`X₁`-part $`y`, and for $`t \ge 0` $`K(t, x) = \inf_y (\|x - \iota y\| + t \|y\|)`. -/
theorem kFunctional_fstToSum_eq_iInf (hι : ∀ x, C.embed₀ (ι x) = C.embed₁ x) {t : ℝ} (ht : 0 ≤ t)
    (x : X₀) : C.kFunctional t (C.fstToSum x) = ⨅ y : X₁, ‖x - ι y‖ + t * ‖y‖ := by
  refine le_antisymm (le_ciInf fun y ↦ C.kFunctional_le ht ?_) ((le_kFunctional_iff ht).2 ?_)
  · rw [map_sub, fstToSum_eq_sndToSum hι, sub_add_cancel]
  · intro y₀ y hy
    have hx : x - ι y = y₀ := C.fstToSum_injective <| by
      rw [map_sub, fstToSum_eq_sndToSum hι, ← hy, add_sub_cancel_right]
    rw [← hx]
    exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; positivity⟩ y

/-- *The $`K`-functional of an element with equal norms.* If {lean}`X₁` embeds in {lean}`X₀` without
increasing norms and $`x \in X_1` has the same norm in {lean}`X₀`, then
$`K(t, x) = \min(1, t) \cdot \|x\|`, as for the couple $`(X, X)`
({name}`TauCeti.CompatibleCouple.kFunctional_refl`). -/
theorem kFunctional_sndToSum_of_norm_le (hι : ∀ x, C.embed₀ (ι x) = C.embed₁ x)
    (hιn : ∀ x, ‖ι x‖ ≤ ‖x‖) {x : X₁} (hx : ‖ι x‖ = ‖x‖) {t : ℝ} (ht : 0 ≤ t) :
    C.kFunctional t (C.sndToSum x) = min 1 t * ‖x‖ := by
  refine le_antisymm ?_ ?_
  · rw [min_mul_of_nonneg _ _ (norm_nonneg x), one_mul]
    refine le_min ?_ (C.kFunctional_sndToSum_le ht x)
    rw [← fstToSum_eq_sndToSum hι, ← hx]
    exact C.kFunctional_fstToSum_le ht (ι x)
  · have hnorm : ‖C.sndToSum x‖ = ‖x‖ := by
      rw [← fstToSum_eq_sndToSum hι, norm_fstToSum_of_norm_le hι hιn, hx]
    simpa only [hnorm] using min_one_mul_norm_le_kFunctional ht (C.sndToSum x)

/-- *The real interpolation norm of an element with equal norms.* If {lean}`X₁` embeds in {lean}`X₀`
without increasing norms and $`x \in X_1` has the same norm in {lean}`X₀`, then
$`\|x\|_{\theta,q} = c_{\theta,q} \|x\|`, where $`c_{\theta,q}` is
{name}`TauCeti.CompatibleCouple.kMethodConst`. -/
theorem kMethodENorm_sndToSum_of_norm_le (hι : ∀ x, C.embed₀ (ι x) = C.embed₁ x)
    (hιn : ∀ x, ‖ι x‖ ≤ ‖x‖) {x : X₁} (hx : ‖ι x‖ = ‖x‖) (θ : ℝ) (q : ℝ≥0∞) :
    C.kMethodENorm θ q (C.sndToSum x) = kMethodConst θ q * ‖x‖ₑ := by
  rw [kMethodENorm_eq_of_kFunctional_eq fun t ht ↦ kFunctional_sndToSum_of_norm_le hι hιn hx ht.le,
    eNorm_norm]

end TauCeti.CompatibleCouple
