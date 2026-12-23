/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Cerf
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Analysis.Matrix.Hermitian.Signature.Crossing
-- Private: used only inside proofs.
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Morse indices near a birth–death point

Let $`f t : E \to \mathbb{R}` be a one-parameter family of functions on a finite-dimensional real
normed space, jointly $`C^3`, and let $`x_0` be a degenerate critical point of $`f t_0` at which the
family is transverse: the derivative of the parametrized differential $`(t, x) \mapsto d(f t)_x` is
onto. The Hessian of $`f t_0` at $`x_0` then has a one-dimensional kernel, spanned by some
$`v \ne 0` ({name}`TauCeti.ker_fderiv_fderiv_eq_span_singleton`). Write $`k` for the Morse index of
$`f t_0` at $`x_0`, the number of negative directions of its Hessian, and

$`\kappa = D^3(f t_0)_{x_0} (v, v, v)`

for the third derivative along the kernel; $`\kappa \ne 0` is the cubic condition of a birth–death
point.

Along a curve $`c = (\tau, \xi)` through $`(t_0, x_0)` with velocity $`(0, v)`, such as the curve of
critical points through a birth–death point
({name (scope := "TauCeti.Analysis.Calculus.Morse.Cerf.Fold")}`TauCeti.exists_curve_fderiv_eq_zero`),
this file computes the Morse index of $`f \tau(\sigma)` at $`\xi(\sigma)` for small $`\sigma \ne 0`:

* for $`\sigma > 0` it is $`k + 1` if $`\kappa < 0` and $`k` if $`\kappa > 0`
  ({forward}`TauCeti.eventually_nhdsGT_morseIndex_eq`);
* for $`\sigma < 0` it is $`k + 1` if $`\kappa > 0` and $`k` if $`\kappa < 0`
  ({forward}`TauCeti.eventually_nhdsLT_morseIndex_eq`).

So the critical points on the two sides of a birth–death point have Morse indices $`k` and $`k + 1`,
as in Cerf's normal form
$`x_1^3 / 3 - s x_1 - x_2^2 / 2 - \cdots - x_{k+1}^2 / 2 + x_{k+2}^2 / 2 + \cdots`, whose pair of
critical points for $`s > 0` has indices $`k + 1` and $`k`
({name}`TauCeti.morseIndex_separatedSum_birthDeathPotential_neg_sqrt`,
{name}`TauCeti.morseIndex_separatedSum_birthDeathPotential_sqrt`). Nothing about the curve beyond
its velocity at $`0` enters: the statement concerns the Hessians along it, whose Morse indices are
defined whether or not the points are critical. Nor is transversality needed beyond its consequence
that the kernel of the Hessian is the line $`\mathbb{R} v`, which the theorems assume instead.

The proof views $`\sigma \mapsto \operatorname{Hess}(f \tau(\sigma))_{\xi(\sigma)}` as a path of
symmetric bilinear forms through the Hessian at $`(t_0, x_0)`, with derivative
$`(u, w) \mapsto D^3(f t_0)_{x_0} (v, u, w)` at $`0`, since the velocity of $`c` has no parameter
component. Its crossing form at $`0`, the restriction of that derivative to the kernel
$`\mathbb{R} v` of the Hessian, is $`a v \mapsto a^2 \kappa`: nondegenerate, with negative index
$`1` exactly when $`\kappa < 0` and positive index $`1` exactly when $`\kappa > 0`. So the negative
index of the path is that at $`0` plus one just after $`0` if $`\kappa < 0` and just before $`0` if
$`\kappa > 0` ({name}`ContinuousLinearMap.eventually_sigNeg_eq_of_ker_eq_span`).

## Main results

* {forward}`TauCeti.exists_hasDerivAt_fderiv_fderiv_comp`: the Hessians along a curve with velocity
  $`(0, v)` are differentiable at $`0`, with derivative taking the value $`\kappa` at $`(v, v)`.
* {forward}`TauCeti.eventually_nhdsGT_morseIndex_eq` and
  {forward}`TauCeti.eventually_nhdsLT_morseIndex_eq`: the Morse indices along a curve with velocity
  $`(0, v)` on the two sides of $`0`.

## References

* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS *39* (1970), 5–173, Chapter III.
* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827–844,
  Section 2 (crossing forms).
-/

public section

open Function Module Set Filter
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E → ℝ} {t : ℝ} {x : E}

/-! ### Morse indices along a curve through a birth–death point -/

section Curve

omit [FiniteDimensional ℝ E] in
/-- *The derivative of the Hessians along a curve.* Along a curve through $`(t, x)` with velocity
$`(0, v)`, for a family jointly $`C^3` at $`(t, x)`, the Hessians
$`\operatorname{Hess}(f \tau(\sigma))_{\xi(\sigma)}` form a path of forms through
$`\operatorname{Hess}(f t)_x`, differentiable at $`0`, whose derivative there takes the value
$`D^3(f t)_x (v, v, v)` at $`(v, v)`. -/
theorem exists_hasDerivAt_fderiv_fderiv_comp (hf : ContDiffAt ℝ 3 (uncurry f) (t, x))
    {v : E} {c : ℝ → ℝ × E} (hc0 : c 0 = (t, x)) (hc' : HasDerivAt c (0, v) 0) :
    ∃ B' : E →L[ℝ] E →L[ℝ] ℝ, HasDerivAt (fun σ ↦ fderiv ℝ (fderiv ℝ (f (c σ).1)) (c σ).2) B' 0 ∧
      B' v v = fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v := by
  set H : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun w ↦ fderiv ℝ (fderiv ℝ (f w.1)) w.2
  have hG : ContDiffAt ℝ 2 (fun w : ℝ × E ↦ fderiv ℝ (f w.1) w.2) (t, x) :=
    hf.fderiv_slice (m := 2) le_rfl
  have hH : ContDiffAt ℝ 1 H (t, x) := hG.fderiv_slice (m := 1) le_rfl
  have hH' : HasFDerivAt H (fderiv ℝ H (t, x)) (c 0) := by
    rw [hc0]
    exact (hH.differentiableAt one_ne_zero).hasFDerivAt
  have hHc : HasDerivAt (H ∘ c) (fderiv ℝ H (t, x) (0, v)) 0 := by
    simpa using (hH'.comp 0 hc'.hasFDerivAt).hasDerivAt
  refine ⟨fderiv ℝ H (t, x) (0, v), hHc, ?_⟩
  rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right (hH.differentiableAt one_ne_zero)]
  simp [H]

variable (hf : ContDiffAt ℝ 3 (uncurry f) (t, x)) {v : E}
  (hker : (fderiv ℝ (fderiv ℝ (f t)) x).ker = ℝ ∙ v)
  (hκ : fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v ≠ 0) {c : ℝ → ℝ × E}
  (hc0 : c 0 = (t, x)) (hc' : HasDerivAt c (0, v) 0)
include hf hker hκ hc0 hc'

/-- Along a curve through $`(t, x)` with velocity $`(0, v)`, the path of Hessians crosses its kernel
$`\mathbb{R} \cdot v` at $`0` with crossing form $`\kappa`, so its negative index is that at $`0`
plus one just after $`0` if $`\kappa < 0`, and just before $`0` if $`0 < \kappa`. -/
private theorem eventually_morseIndex_eq :
    (∀ᶠ σ in 𝓝[>] 0, morseIndex (f (c σ).1) (c σ).2 =
      morseIndex (f t) x + if fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v < 0 then 1 else 0) ∧
    ∀ᶠ σ in 𝓝[<] 0, morseIndex (f (c σ).1) (c σ).2 =
      morseIndex (f t) x + if fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v < 0 then 0 else 1 := by
  obtain ⟨B', hB', hB'v⟩ := exists_hasDerivAt_fderiv_fderiv_comp hf hc0 hc'
  have hf2 : ContDiffAt ℝ 2 (uncurry f) (t, x) := hf.of_le (by norm_num)
  have hsymm : (fderiv ℝ (fderiv ℝ (f (c 0).1)) (c 0).2).toBilinForm.IsSymm := by
    rw [hc0]
    exact ⟨fun u w ↦ fderiv_fderiv_apply_comm_of_uncurry hf2 u w⟩
  have hker' : (fderiv ℝ (fderiv ℝ (f (c 0).1)) (c 0).2).ker = ℝ ∙ v := by rwa [hc0]
  obtain ⟨hR, hL⟩ := ContinuousLinearMap.eventually_sigNeg_eq_of_ker_eq_span hsymm hB' hker'
    (by rwa [hB'v])
  rw [hB'v] at hR hL
  refine ⟨hR.mono fun σ hσ ↦ ?_, hL.mono fun σ hσ ↦ ?_⟩ <;>
  rw [morseIndex_def, morseIndex_def, hessianQuadraticForm_def, hessianQuadraticForm_def, hσ,
    hc0]

/-- *The Morse index just after a birth–death point.* Let the family be jointly $`C^3` at $`(t, x)`,
let the kernel of the Hessian of {lean}`f t` at {lean}`x` be the line spanned by {lean}`v`, as it is
at a transverse point ({name}`TauCeti.ker_fderiv_fderiv_eq_span_singleton`), and let
$`\kappa = D^3(f t)_x (v, v, v) \ne 0`. Along a curve {lean}`c` through $`(t, x)` with velocity
$`(0, v)`, the Morse index of $`f(c(\sigma)_1)` at $`c(\sigma)_2` for $`\sigma > 0` close to $`0` is
the Morse index of {lean}`f t` at {lean}`x`, plus one if $`\kappa < 0`. Neither {lean}`x` nor the
points of the curve need to be critical, and the family need not be transverse. -/
theorem eventually_nhdsGT_morseIndex_eq :
    ∀ᶠ σ in 𝓝[>] 0, morseIndex (f (c σ).1) (c σ).2 =
      morseIndex (f t) x + if fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v < 0 then 1 else 0 :=
  (eventually_morseIndex_eq hf hker hκ hc0 hc').1

/-- *The Morse index just before a birth–death point.* Let the family be jointly $`C^3` at
$`(t, x)`, let the kernel of the Hessian of {lean}`f t` at {lean}`x` be the line spanned by
{lean}`v`, as it is at a transverse point ({name}`TauCeti.ker_fderiv_fderiv_eq_span_singleton`), and
let $`\kappa = D^3(f t)_x (v, v, v) \ne 0`. Along a curve {lean}`c` through $`(t, x)` with velocity
$`(0, v)`, the Morse index of $`f(c(\sigma)_1)` at $`c(\sigma)_2` for $`\sigma < 0` close to $`0` is
the Morse index of {lean}`f t` at {lean}`x`, plus one if $`0 < \kappa`. Neither {lean}`x` nor the
points of the curve need to be critical, and the family need not be transverse. -/
theorem eventually_nhdsLT_morseIndex_eq :
    ∀ᶠ σ in 𝓝[<] 0, morseIndex (f (c σ).1) (c σ).2 =
      morseIndex (f t) x + if 0 < fderiv ℝ (fderiv ℝ (fderiv ℝ (f t))) x v v v then 1 else 0 := by
  filter_upwards [(eventually_morseIndex_eq hf hker hκ hc0 hc').2] with σ hσ
  rw [hσ]
  rcases hκ.lt_or_gt with h | h <;> simp [h, h.not_gt]

end Curve

end TauCeti
