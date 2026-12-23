/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.EnergySpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Semibounded shifts of Hermitian forms

Let $`a`, a continuous conjugate-linear map from $`V` to the continuous $`\mathbb{k}`-linear maps
from $`V` to $`\mathbb{k}`, be a bounded sesquilinear form on a normed space $`V` over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` and $`j \colon V \to H` a continuous
$`\mathbb{k}`-linear map to an inner product space $`H`. Its shift by a real number $`\alpha` is
the form $`a_{\alpha}(u, v) = a(u, v) + \alpha \langle j(u), j(v) \rangle`
($`\operatorname{shiftedForm}(j, a, \alpha)`). The added term is the inner product of $`H`, not that
of $`V`, so the weak equations $`a_{\alpha}(u, \cdot) = \mathcal{l}` and
$`a(u, \cdot) = \ell - \alpha \langle j(u), j(\cdot) \rangle` agree
({name}`ContinuousLinearMap.shiftedForm_apply`). Since shifts compose additively
({name}`ContinuousLinearMap.shiftedForm_shiftedForm`), $`a` is recovered from $`a_{\alpha}` as its
shift by $`-\alpha` (with {name}`ContinuousLinearMap.shiftedForm_zero`), and two shifts differ by
$`(\alpha - \beta) \langle j(\cdot), j(\cdot) \rangle`
({name}`ContinuousLinearMap.shiftedForm_sub_shiftedForm`).

Suppose that $`a` is Hermitian and *semibounded* relative to $`j`, with the quantitative lower bound
$`c \|u\|^2 \le \operatorname{re} a(u, u) + \omega \|j(u)\|^2` for some $`c > 0` and real $`\omega`.
Then for every $`\alpha \ge \omega` the shifted form $`a_{\alpha}` is coercive with the same
constant $`c` ({name}`ContinuousLinearMap.mul_norm_sq_le_re_shiftedForm_self`), so it is a
{name}`TauCeti.CoerciveHermitianForm` ({forward}`TauCeti.CoerciveHermitianForm.ofSemibounded`). Its
energy norm satisfies $`\sqrt{c} \|u\| \le \|u\|_{\alpha} \le \sqrt{\|}a_{\alpha}\| \|u\|`, with a
lower constant independent of $`\alpha`
({name}`TauCeti.CoerciveHermitianForm.sqrt_mul_norm_le_norm_toEnergySpace` and
{name}`TauCeti.CoerciveHermitianForm.norm_toEnergySpace_le`). So the energy norms for all
$`\alpha \ge \omega` are equivalent to the norm of $`V`, and to each other
({name}`TauCeti.CoerciveHermitianForm.sqrt_mul_norm_toEnergySpace_le`); the examples below spell
these bounds out for {forward (full := TauCeti.CoerciveHermitianForm.ofSemibounded)}`ofSemibounded`.

## Examples

On $`V = H = \mathbb{R}` with $`j = \operatorname{id}` and $`a(u, v) = -u v`, the bound holds with
$`c = 1`, $`\omega = 2`, and the shift by $`2` is the coercive form $`u v`. The shift by $`1`
vanishes on the diagonal and is not coercive, so the hypothesis $`\omega \le \alpha` cannot be
dropped. Negative $`\omega` is allowed: $`a(u, v) = 2 u v` satisfies the bound with $`c = 1`,
$`\omega = -1`.

## References

* J. K. Hunter, _Notes on Partial Differential Equations_, Chapter 4, Theorems 4.21 and 4.22
  (the Dirichlet form with a Gårding constant).
-/

public section

noncomputable section

open RCLike ContinuousLinearMap
open scoped InnerProductSpace

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  (a : V →L⋆[𝕜] V →L[𝕜] 𝕜) (j : V →L[𝕜] H)

namespace TauCeti

/-- The shift $`a_{\alpha}`, for $`\alpha \ge \omega`, of a Hermitian form {lean}`a` with
$`c \|u\|^2 \le \operatorname{re} a(u, u) + \omega \|j(u)\|^2` and $`c > 0`, as a coercive Hermitian
form; its coercivity constant is {lean}`c`, whatever $`\alpha \ge \omega`. -/
def CoerciveHermitianForm.ofSemibounded (ha : ∀ u v, a u v = star (a v u)) {c ω : ℝ} (hc : 0 < c)
    (hb : ∀ u, c * ‖u‖ ^ 2 ≤ re (a u u) + ω * ‖j u‖ ^ 2) (α : ℝ) (hα : ω ≤ α) :
    CoerciveHermitianForm 𝕜 V where
  form := shiftedForm j a α
  form_apply_eq_star := shiftedForm_eq_star j ha α
  exists_coercive := ⟨c, hc, mul_norm_sq_le_re_shiftedForm_self j hα hb⟩

@[simp]
theorem CoerciveHermitianForm.ofSemibounded_form (ha : ∀ u v, a u v = star (a v u)) {c ω : ℝ}
    (hc : 0 < c) (hb : ∀ u, c * ‖u‖ ^ 2 ≤ re (a u u) + ω * ‖j u‖ ^ 2) (α : ℝ) (hα : ω ≤ α) :
    (CoerciveHermitianForm.ofSemibounded a j ha hc hb α hα).form = shiftedForm j a α :=
  (rfl)

/-- The energy norm of every shift `a_α` with `α ≥ ω` is at least `√c` times the norm of `V`,
with `c` the constant of the semibounded bound, independent of `α`. -/
example (ha : ∀ u v, a u v = star (a v u)) {c ω : ℝ} (hc : 0 < c)
    (hb : ∀ u, c * ‖u‖ ^ 2 ≤ re (a u u) + ω * ‖j u‖ ^ 2) (α : ℝ) (hα : ω ≤ α) (u : V) :
    √c * ‖u‖ ≤ ‖(CoerciveHermitianForm.ofSemibounded a j ha hc hb α hα).toEnergySpace u‖ :=
  (CoerciveHermitianForm.ofSemibounded a j ha hc hb α hα).sqrt_mul_norm_le_norm_toEnergySpace u
    (mul_norm_sq_le_re_shiftedForm_self j hα hb u)

/-- For shifts `α, β ≥ ω`, the energy norm of `a_β` is bounded by that of `a_α`:
`√c ‖u‖_β ≤ √‖a_β‖ ‖u‖_α`. -/
example (ha : ∀ u v, a u v = star (a v u)) {c ω : ℝ} (hc : 0 < c)
    (hb : ∀ u, c * ‖u‖ ^ 2 ≤ re (a u u) + ω * ‖j u‖ ^ 2) {α β : ℝ} (hα : ω ≤ α) (hβ : ω ≤ β)
    (u : V) :
    √c * ‖(CoerciveHermitianForm.ofSemibounded a j ha hc hb β hβ).toEnergySpace u‖ ≤
      √‖shiftedForm j a β‖ *
        ‖(CoerciveHermitianForm.ofSemibounded a j ha hc hb α hα).toEnergySpace u‖ := by
  simpa using (CoerciveHermitianForm.ofSemibounded a j ha hc hb α hα).sqrt_mul_norm_toEnergySpace_le
    (CoerciveHermitianForm.ofSemibounded a j ha hc hb β hβ) u
    (mul_norm_sq_le_re_shiftedForm_self j hα hb u)

/-! ### Examples on $`\mathbb{R}` -/

/-- The form `a(u, v) = -u v` on `ℝ` satisfies the semibounded bound with `c = 1` and `ω = 2`,
for `j = id`. -/
example (u : ℝ) :
    1 * ‖u‖ ^ 2 ≤ re ((-innerSL ℝ : ℝ →L⋆[ℝ] ℝ →L[ℝ] ℝ) u u) +
      2 * ‖ContinuousLinearMap.id ℝ ℝ u‖ ^ 2 := by
  simp
  linarith

/-- The shift by `2` of `a(u, v) = -u v` on `ℝ` is the coercive form `u v`. -/
example :
    shiftedForm (ContinuousLinearMap.id ℝ ℝ) (-innerSL ℝ : ℝ →L⋆[ℝ] ℝ →L[ℝ] ℝ) 2 = innerSL ℝ := by
  ext u
  simp only [shiftedForm_apply, neg_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply]
  push_cast
  ring

/-- The shift by `1` of `a(u, v) = -u v` on `ℝ` vanishes on the diagonal, so it is not coercive.
Since `1 < ω = 2`, this shows that the hypothesis `ω ≤ α` cannot be dropped. (Any shift `α > 1`
of this form is coercive; `α ≥ 2` is what keeps the constant `c = 1`.) -/
example :
    ¬ ∃ c > 0, ∀ u : ℝ, c * ‖u‖ ^ 2 ≤
      re (shiftedForm (ContinuousLinearMap.id ℝ ℝ) (-innerSL ℝ : ℝ →L⋆[ℝ] ℝ →L[ℝ] ℝ) 1 u u) := by
  rintro ⟨c, hc, h⟩
  have := h 1
  simp at this
  linarith

/-- Negative `ω` is allowed: `a(u, v) = 2 u v` on `ℝ` satisfies the semibounded bound with `c = 1`
and `ω = -1`, for `j = id`. -/
example (u : ℝ) :
    1 * ‖u‖ ^ 2 ≤ re ((2 : ℝ) • (innerSL ℝ : ℝ →L⋆[ℝ] ℝ →L[ℝ] ℝ) u u) +
      (-1) * ‖ContinuousLinearMap.id ℝ ℝ u‖ ^ 2 := by
  simp
  nlinarith [sq_nonneg u]

end TauCeti
