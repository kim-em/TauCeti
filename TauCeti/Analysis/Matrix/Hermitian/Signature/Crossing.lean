/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Topology.Algebra.Module.BilinearForm
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Algebra.BigOperators.Finprod
import TauCeti.Analysis.Matrix.Hermitian.Signature.Continuity
import TauCeti.LinearAlgebra.BilinearForm.Basic
import Mathlib.Topology.Order.IntermediateValue
import scripts.DocRoles

set_option doc.verso true

/-!
# The negative index of a path of symmetric forms at its regular crossings

Let $`t \mapsto V t` be a path of continuous bilinear forms on a finite-dimensional real normed
space, symmetric at $`t_0` and differentiable there with derivative $`V'`. A _crossing_ is a
parameter $`t_0` at which $`V t_0` is degenerate. The _crossing form_
({forward}`ContinuousLinearMap.crossingForm`) is the quadratic form $`v \mapsto V' v v` restricted
to the kernel of $`V t_0`, and the crossing is _regular_ when the crossing form is nondegenerate.

At a regular crossing the negative index of $`V t` jumps by an amount read off from the crossing
form alone: just after the crossing it is the negative index of $`V t_0` plus the negative index of
the crossing form, and just before it is the negative index of $`V t_0` plus the positive index of
the crossing form. The negative index therefore drops across the crossing by the signature of the
crossing form. If moreover $`V t` is symmetric for all $`t` near $`t_0`, then $`V t` is
nondegenerate on both sides, so regular crossings are isolated. This is the local computation behind
the formula of Robbin and Salamon expressing the spectral flow of a path of symmetric operators as
the sum of the signatures of its crossing forms, which in turn computes the Fredholm index of
$`\frac{d}{ds} + A(s)` and of linear Cauchy--Riemann operators with Lagrangian boundary conditions
as a Maslov index. These local jumps are summed over the finitely many regular crossings of a path
on a compact interval in
{module -checked}`TauCeti.Analysis.Matrix.Hermitian.Signature.RegularCrossings`, as
{forward}`ContinuousLinearMap.sigNeg_sub_sigNeg_eq_sum_crossingForm_of_finset`.

The proof compares indices by dimension counting. A subspace on which $`V t_0` is negative definite,
plus a subspace of the kernel on which the crossing form is negative definite, is a subspace on
which $`V t` is negative definite for $`t > t_0` close to $`t_0`; the same holds for positive
definite subspaces. These two lower bounds already add up to the dimension of the space, so both are
equalities and the quadratic form of $`V t` has trivial radical. One-sided derivatives suffice for
the one-sided statements.

Summing the local jumps gives the formula itself. On a compact interval $`[a, b]` with nondegenerate
endpoints, a continuous path of symmetric forms whose crossings are all regular has finitely many
crossings, and the negative index of $`V a` exceeds that of $`V b` by the sum of the signatures of
the crossing forms. In finite dimensions this difference of negative indices is the spectral flow of
the path. The sum is assembled by induction on the crossings from the last one: between consecutive
crossings the path is nondegenerate, so its negative index is constant there by
{name}`ContinuousLinearMap.sigNeg_toBilinForm_eq_of_isPreconnected`.

## Main definitions

* {forward}`ContinuousLinearMap.crossingForm`: the crossing form of a bilinear form $`B` and a
  derivative $`V'`, the quadratic form of $`V'` on the kernel of $`B`.

## Main results

* {forward}`ContinuousLinearMap.sigPos_sub_sigNeg_crossingForm_eq_zero_of_ker_eq_bot` and
  {forward}`ContinuousLinearMap.sigPos_sub_sigNeg_crossingForm_eq_zero`: the crossing form at a form
  with trivial kernel, in particular at a nondegenerate form, has signature zero.
* {forward}`ContinuousLinearMap.sigPos_add_sigNeg_add_finrank_ker`: the two indices of a symmetric
  form and the dimension of its kernel add up to the dimension of the space.
* {forward}`ContinuousLinearMap.eventually_sigNeg_eq_add_sigNeg_crossingForm`: just after a regular
  crossing, the negative index of $`V t` is that of $`V t_0` plus that of the crossing form.
* {forward}`ContinuousLinearMap.eventually_sigNeg_eq_add_sigPos_crossingForm`: just before a regular
  crossing, the negative index of $`V t` is that of $`V t_0` plus the positive index of the crossing
  form.
* {forward}`ContinuousLinearMap.eventually_sigPos_sub_sigNeg_eq_add_crossingForm` and
  {forward}`ContinuousLinearMap.eventually_sigPos_sub_sigNeg_eq_sub_crossingForm`: just after a
  regular crossing the signature of $`V t` is that of $`V t_0` plus that of the crossing form, and
  just before it is that of $`V t_0` minus that of the crossing form.
* {forward}`ContinuousLinearMap.eventually_nondegenerate_of_crossingForm_nondegenerate`: a path of
  forms symmetric near a regular crossing is nondegenerate near it, except at the crossing itself;
  {forward}`ContinuousLinearMap.eventually_nhdsGT_nondegenerate_of_crossingForm_nondegenerate` and
  {forward}`ContinuousLinearMap.eventually_nhdsLT_nondegenerate_of_crossingForm_nondegenerate` are
  the one-sided versions, from one-sided derivatives, and
  {forward}`ContinuousLinearMap.eventually_nhdsWithin_Icc_diff_nondegenerate_of_crossingForm_nondegenerate`
  is the version within an interval $`[a, b]`, from the derivative within $`[a, b]`.
* {forward}`ContinuousLinearMap.eventually_sigNeg_sub_sigNeg_eq_sigPos_sub_sigNeg_crossingForm`:
  across a regular crossing the negative index drops by the signature of the crossing form.
* {forward}`ContinuousLinearMap.nondegenerate_crossingForm_iff_of_ker_eq_span`: a crossing whose
  kernel is the line spanned by $`v` is regular exactly when $`V' v v \ne 0`; its crossing form then
  has negative index $`1` and positive index $`0` if $`V' v v < 0`, and the reverse if $`V' v v > 0`
  ({forward}`ContinuousLinearMap.sigNeg_crossingForm_of_ker_eq_span_of_neg` and its three
  companions).
* {forward}`ContinuousLinearMap.eventually_sigNeg_eq_of_ker_eq_span`: across such a crossing the
  negative index of $`V t` exceeds that of $`V t_0` by one on one side, the side after $`t_0` when
  $`V' v v < 0`, and equals it on the other. This is the Hessian computation at a birth or death of
  two critical points in a one-parameter family of functions.
* {forward}`ContinuousLinearMap.finite_setOfPred_not_nondegenerate`: a path on a compact interval
  with nondegenerate endpoints and regular crossings has finitely many crossings.
* {forward}`ContinuousLinearMap.sigNeg_sub_sigNeg_eq_sum_crossingForm_of_finset`: the
  regular-crossing formula, the negative index drops along such a path by the sum of the signatures
  of its crossing forms.

## References

* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827--844,
  Section 2 (crossing forms and regular crossings).
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1--33, Section 4 (the crossing operator and the spectral flow of a path of
  symmetric operators).
-/

public section

open Filter Set Topology

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The _crossing form_ of a bilinear form {lean}`B` and a bilinear form {lean}`V'`: the quadratic
form $`v \mapsto V' v v` restricted to the kernel of {lean}`B`. For a path $`V` of symmetric forms
with derivative {lean}`V'` at $`t_0`, the crossing form of $`V t_0` and {lean}`V'` governs how the
negative index of $`V t` changes as $`t` passes $`t_0`. -/
noncomputable def crossingForm (B V' : E →L[ℝ] E →L[ℝ] ℝ) :
    QuadraticForm ℝ B.ker :=
  V'.toBilinForm.toQuadraticMap.restrict B.ker

/-- The crossing form evaluates {lean}`V'` on the diagonal of the kernel. -/
@[simp]
theorem crossingForm_apply (B V' : E →L[ℝ] E →L[ℝ] ℝ) (v : B.ker) :
    crossingForm B V' v = V' v v := by
  simp [crossingForm]

/-- Negating the derivative negates the crossing form. -/
@[simp]
theorem crossingForm_neg (B V' : E →L[ℝ] E →L[ℝ] ℝ) :
    crossingForm B (-V') = -crossingForm B V' := by
  ext v
  simp

/-- At $`B = 0` the crossing form of {lean}`B` and {lean}`V'` is the quadratic form of {lean}`V'` on
the whole space. -/
theorem crossingForm_equivalent_of_eq_zero {B V' : E →L[ℝ] E →L[ℝ] ℝ} (hB : B = 0) :
    (crossingForm B V').Equivalent V'.toBilinForm.toQuadraticMap := by
  subst hB
  refine ⟨{ toLinearEquiv := LinearEquiv.ofTop _ (by simp), map_app' := fun v ↦ ?_ }⟩
  simpa using (crossingForm_apply (0 : E →L[ℝ] E →L[ℝ] ℝ) V' v).symm

/-- A subspace of the kernel of {lean}`B` on which the crossing form of {lean}`B` and {lean}`D` is
negative definite gives a subspace of {lean}`E` of the same dimension, inside the kernel, on which
{lean}`D` is negative definite. -/
private theorem exists_le_ker_of_posDef_neg_crossingForm (B D : E →L[ℝ] E →L[ℝ] ℝ)
    {M' : Submodule ℝ B.ker} (hM' : ((-crossingForm B D).restrict M').PosDef) :
    ∃ M : Submodule ℝ E, Module.finrank ℝ M = Module.finrank ℝ M' ∧ M ≤ B.ker ∧
      ∀ x ∈ M, x ≠ 0 → D x x < 0 := by
  refine ⟨M'.map B.ker.subtype, Submodule.finrank_map_subtype_eq _ _, ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact y.property
  · rintro _ ⟨y, hy, rfl⟩ hy0
    have hy0' : (⟨y, hy⟩ : M') ≠ 0 := by
      intro h
      exact hy0 (by simpa using congrArg (fun z : M' ↦ ((z : B.ker) : E)) h)
    simpa using hM' ⟨y, hy⟩ hy0'

/-- The crossing form of a form with trivial kernel lives on the zero space, so its signature
vanishes. -/
theorem sigPos_sub_sigNeg_crossingForm_eq_zero_of_ker_eq_bot {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : B.ker = ⊥) (V' : E →L[ℝ] E →L[ℝ] ℝ) :
    (sigPos (crossingForm B V') : ℤ) - sigNeg (crossingForm B V') = 0 := by
  have h₀ : Module.finrank ℝ B.ker = 0 := by rw [hB, finrank_bot]
  simp [QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ h₀,
    QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ h₀]

/-- The crossing form of a nondegenerate form lives on the zero space, so its signature
vanishes. -/
theorem sigPos_sub_sigNeg_crossingForm_eq_zero {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : B.toBilinForm.Nondegenerate) (V' : E →L[ℝ] E →L[ℝ] ℝ) :
    (sigPos (crossingForm B V') : ℤ) - sigNeg (crossingForm B V') = 0 := by
  refine sigPos_sub_sigNeg_crossingForm_eq_zero_of_ker_eq_bot ?_ V'
  rw [← ker_toBilinForm]
  exact LinearMap.separatingLeft_iff_ker_eq_bot.1 hB.1

/-! ### Crossings with a one-dimensional kernel -/

section SimpleCrossing

variable {B V' : E →L[ℝ] E →L[ℝ] ℝ} {v : E}

/-- On a kernel spanned by {lean}`v`, each vector is $`c \cdot v`, at which the crossing form takes
the value $`c \cdot c \cdot V'(v, v)`. -/
private theorem exists_crossingForm_apply_eq_mul_self (hker : B.ker = ℝ ∙ v) (w : B.ker) :
    ∃ c : ℝ, (w : E) = c • v ∧ crossingForm B V' w = c * c * V' v v := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hker ▸ w.property : (w : E) ∈ ℝ ∙ v)
  refine ⟨c, hc.symm, ?_⟩
  rw [crossingForm_apply, ← hc]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- *A crossing with a one-dimensional kernel is regular exactly when {lean}`V' v v ≠ 0`.* If the
kernel of {lean}`B` is the line spanned by $`v \ne 0`, the crossing form of {lean}`B` and {lean}`V'`
is nondegenerate exactly when {lean}`V' v v ≠ 0`. -/
theorem nondegenerate_crossingForm_iff_of_ker_eq_span (hker : B.ker = ℝ ∙ v) (hv : v ≠ 0) :
    (crossingForm B V').Nondegenerate ↔ V' v v ≠ 0 := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot]
  have hvker : v ∈ B.ker := hker ▸ Submodule.mem_span_singleton_self v
  refine ⟨fun h hvv ↦ hv ?_, fun hvv ↦ (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_⟩
  · -- If `V' v v = 0` the crossing form vanishes, so `v` lies in its radical.
    have h0 : ∀ w, crossingForm B V' w = 0 := fun w ↦ by
      obtain ⟨c, -, hQ⟩ := exists_crossingForm_apply_eq_mul_self (V' := V') hker w
      rw [hQ, hvv, mul_zero]
    have hrad : (⟨v, hvker⟩ : B.ker) ∈ (crossingForm B V').radical :=
      QuadraticMap.mem_radical_iff'.2 ⟨h0 _, fun w ↦ by rw [h0, h0]⟩
    simpa using congrArg Subtype.val ((Submodule.eq_bot_iff _).1 h _ hrad)
  · obtain ⟨c, hc, hQ⟩ := exists_crossingForm_apply_eq_mul_self (V' := V') hker w
    have hc0 : c = 0 := by
      have h := (QuadraticMap.mem_radical_iff'.1 hw).1
      rw [hQ] at h
      simpa [hvv] using h
    ext
    simp [hc, hc0]

/-- At a crossing whose kernel is the line spanned by {lean}`v`, with {lean}`V' v v < 0`, the
crossing form has negative index one. -/
theorem sigNeg_crossingForm_of_ker_eq_span_of_neg (hker : B.ker = ℝ ∙ v) (hvv : V' v v < 0) :
    sigNeg (crossingForm B V') = 1 := by
  have hv : v ≠ 0 := by rintro rfl; simp at hvv
  have : FiniteDimensional ℝ B.ker := by rw [hker]; infer_instance
  have hpos : sigPos (crossingForm B V') = 0 :=
    (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).1 fun w ↦ by
      obtain ⟨c, -, hQ⟩ := exists_crossingForm_apply_eq_mul_self (V' := V') hker w
      rw [hQ]
      nlinarith [mul_self_nonneg c]
  have h := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    ((nondegenerate_crossingForm_iff_of_ker_eq_span hker hv).2 hvv.ne)
  have hk : Module.finrank ℝ B.ker = 1 := by rw [hker, finrank_span_singleton hv]
  omega

/-- At a crossing whose kernel is the line spanned by {lean}`v`, with {lean}`0 < V' v v`, the
crossing form has negative index zero. -/
theorem sigNeg_crossingForm_of_ker_eq_span_of_pos (hker : B.ker = ℝ ∙ v) (hvv : 0 < V' v v) :
    sigNeg (crossingForm B V') = 0 := by
  have : FiniteDimensional ℝ B.ker := by rw [hker]; infer_instance
  refine (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).1 fun w ↦ ?_
  obtain ⟨c, -, hQ⟩ := exists_crossingForm_apply_eq_mul_self (V' := V') hker w
  rw [hQ]
  exact mul_nonneg (mul_self_nonneg c) hvv.le

/-- At a crossing whose kernel is the line spanned by {lean}`v`, with {lean}`0 < V' v v`, the
crossing form has positive index one. -/
theorem sigPos_crossingForm_of_ker_eq_span_of_pos (hker : B.ker = ℝ ∙ v) (hvv : 0 < V' v v) :
    sigPos (crossingForm B V') = 1 := by
  rw [← sigNeg_neg, ← crossingForm_neg]
  exact sigNeg_crossingForm_of_ker_eq_span_of_neg hker (by simpa using hvv)

/-- At a crossing whose kernel is the line spanned by {lean}`v`, with {lean}`V' v v < 0`, the
crossing form has positive index zero. -/
theorem sigPos_crossingForm_of_ker_eq_span_of_neg (hker : B.ker = ℝ ∙ v) (hvv : V' v v < 0) :
    sigPos (crossingForm B V') = 0 := by
  rw [← sigNeg_neg, ← crossingForm_neg]
  exact sigNeg_crossingForm_of_ker_eq_span_of_pos hker (by simpa using hvv)

end SimpleCrossing

variable [FiniteDimensional ℝ E] {V : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {t₀ : ℝ}

/-- The scalar inequality behind the key estimate: a term bounded by $`-c_1 a^2`, plus {lean}`h`
times a term bounded by $`C a^2 + 2 C a b - c_2 b^2`, plus an error bounded by
$`c_2 h (2 a^2 + 2 b^2) / 8`, is negative once $`0 < h < c_1 / (2 (K_0 + 1))` for
$`K_0 = C + 2 C^2 / c_2 + c_2 / 4`, provided {lean}`a` or {lean}`b` is positive. -/
private theorem add_mul_add_lt_zero {a b c₁ c₂ C h q d r : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hC : 0 ≤ C) (hh : 0 < h)
    (hsmall : h < c₁ / (2 * (C + 2 * C ^ 2 / c₂ + c₂ / 4 + 1))) (hab : 0 < a ∨ 0 < b)
    (hq : q ≤ -(c₁ * a ^ 2)) (hd : d ≤ C * a ^ 2 + 2 * C * a * b - c₂ * b ^ 2)
    (hr : r ≤ c₂ / 8 * h * (2 * a ^ 2 + 2 * b ^ 2)) :
    q + h * d + r < 0 := by
  set K₀ := C + 2 * C ^ 2 / c₂ + c₂ / 4
  have _ : 0 ≤ K₀ := by positivity
  -- Absorb the cross term `2 C a b` into the two squares.
  have hcross : 2 * C * a * b ≤ c₂ / 2 * b ^ 2 + 2 * C ^ 2 / c₂ * a ^ 2 := by
    have h := two_mul_le_add_mul_sq (a := b) (b := C * a) (half_pos hc₂)
    rw [inv_div] at h
    calc 2 * C * a * b = 2 * b * (C * a) := by ring
      _ ≤ c₂ / 2 * b ^ 2 + 2 / c₂ * (C * a) ^ 2 := h
      _ = c₂ / 2 * b ^ 2 + 2 * C ^ 2 / c₂ * a ^ 2 := by ring
  -- The coefficient of `a²` stays below `-c₁ / 2`, that of `b²` is `-c₂ h / 4`.
  have hK : h * K₀ * a ^ 2 ≤ c₁ / 2 * a ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg a)
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K₀ + 1))).1 hsmall
    nlinarith
  have hsum : q + h * d + r ≤ -(c₁ / 2 * a ^ 2) - c₂ / 4 * h * b ^ 2 := by
    simp only [K₀] at hK
    nlinarith [mul_le_mul_of_nonneg_left hd hh.le, mul_le_mul_of_nonneg_left hcross hh.le]
  have ha2 : 0 ≤ c₁ / 2 * a ^ 2 := by positivity
  have hb2 : 0 ≤ c₂ / 4 * h * b ^ 2 := by positivity
  rcases hab with ha' | hb'
  · have : 0 < c₁ / 2 * a ^ 2 := by positivity
    linarith
  · have : 0 < c₂ / 4 * h * b ^ 2 := by positivity
    linarith

/-- The key estimate. Let $`V t = V t_0 + h t \cdot D + o(h t)` with $`h t \to 0^+` along {lean}`l`.
If {lean}`V t₀` is negative definite on {lean}`N` and {lean}`D` is negative definite on a subspace
{lean}`M` of the kernel of {lean}`V t₀`, then eventually along {lean}`l` the form $`V t` is negative
definite on $`N \sqcup M`. -/
private theorem eventually_forall_lt_zero {l : Filter ℝ} {h : ℝ → ℝ} {D : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ t in l, 0 < h t)
    (hrem : (fun t ↦ V t - V t₀ - h t • D) =o[l] h) {N M : Submodule ℝ E}
    (hN : ∀ x ∈ N, x ≠ 0 → V t₀ x x < 0) (hMK : M ≤ (V t₀).ker)
    (hM : ∀ x ∈ M, x ≠ 0 → D x x < 0) :
    ∀ᶠ t in l, ∀ x ∈ N ⊔ M, x ≠ 0 → V t x x < 0 := by
  obtain ⟨c₁, hc₁, hN'⟩ := exists_pos_forall_le_neg_mul_sq (V t₀) N hN
  obtain ⟨c₂, hc₂, hM'⟩ := exists_pos_forall_le_neg_mul_sq D M hM
  set C := ‖D‖
  have hsmall : ∀ᶠ t in l, h t < c₁ / (2 * (C + 2 * C ^ 2 / c₂ + c₂ / 4 + 1)) :=
    hh.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hpos, hsmall, hrem.bound (by positivity : 0 < c₂ / 8)]
    with t ht0 htδ hR x hx hx0
  obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 hx
  set R := V t - V t₀ - h t • D
  have hVt : V t (n + m) (n + m) =
      V t₀ (n + m) (n + m) + h t * D (n + m) (n + m) + R (n + m) (n + m) := by
    simp only [R, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hm0 : V t₀ m = 0 := hMK hm
  have hnm : V t₀ n m = 0 := by
    rw [← ContinuousLinearMap.toBilinForm_apply, hsymm.eq]
    simp [hm0]
  -- Bound the three terms of `V t (n + m) (n + m)` in terms of `‖n‖` and `‖m‖`.
  have h₀ : V t₀ (n + m) (n + m) ≤ -(c₁ * ‖n‖ ^ 2) := by
    simpa [hm0, hnm] using hN' n hn
  have hD : D (n + m) (n + m) ≤ C * ‖n‖ ^ 2 + 2 * C * ‖n‖ * ‖m‖ - c₂ * ‖m‖ ^ 2 := by
    have h₁ : |D n n| ≤ C * ‖n‖ * ‖n‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm₂ n n
    have h₂ : |D n m| ≤ C * ‖n‖ * ‖m‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm₂ n m
    have h₃ : |D m n| ≤ C * ‖m‖ * ‖n‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm₂ m n
    have h₄ := hM' m hm
    simp only [map_add, add_apply]
    nlinarith [abs_le.1 h₁, abs_le.1 h₂, abs_le.1 h₃]
  have hRx : R (n + m) (n + m) ≤ c₂ / 8 * h t * (2 * ‖n‖ ^ 2 + 2 * ‖m‖ ^ 2) := by
    have h₁ : |R (n + m) (n + m)| ≤ ‖R‖ * ‖n + m‖ * ‖n + m‖ := by
      simpa [Real.norm_eq_abs] using R.le_opNorm₂ (n + m) (n + m)
    have hR' : ‖R‖ ≤ c₂ / 8 * h t := by
      simpa [Real.norm_eq_abs, abs_of_pos ht0] using hR
    have h₂ : ‖R‖ * ‖n + m‖ * ‖n + m‖ ≤ c₂ / 8 * h t * (‖n‖ + ‖m‖) ^ 2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul hR' (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le n m) 2)
        (by positivity) (by positivity)
    have h₃ : c₂ / 8 * h t * (‖n‖ + ‖m‖) ^ 2 ≤ c₂ / 8 * h t * (2 * ‖n‖ ^ 2 + 2 * ‖m‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖n‖ - ‖m‖)])
        (mul_nonneg (by positivity) ht0.le)
    linarith [le_abs_self (R (n + m) (n + m))]
  have hab : 0 < ‖n‖ ∨ 0 < ‖m‖ := by
    by_contra! hab
    simp [norm_le_zero_iff.1 hab.1, norm_le_zero_iff.1 hab.2] at hx0
  rw [hVt]
  exact add_mul_add_lt_zero hc₁ hc₂ (norm_nonneg D) ht0 htδ hab h₀ hD hRx

/-- Lower bound for the negative index: eventually along {lean}`l`, the negative index of $`V t` is
at least that of {lean}`V t₀` plus that of the crossing form of {lean}`V t₀` and {lean}`D`. -/
private theorem eventually_add_sigNeg_le {l : Filter ℝ} {h : ℝ → ℝ} {D : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ t in l, 0 < h t)
    (hrem : (fun t ↦ V t - V t₀ - h t • D) =o[l] h) :
    ∀ᶠ t in l, sigNeg (V t₀).toBilinForm.toQuadraticMap + sigNeg (crossingForm (V t₀) D) ≤
      sigNeg (V t).toBilinForm.toQuadraticMap := by
  obtain ⟨N, hNr, hN⟩ := exists_finrank_eq_sigNeg_and_negDef (V t₀).toBilinForm.toQuadraticMap
  obtain ⟨M', hM'r, hM'⟩ := exists_finrank_eq_sigNeg_and_negDef (crossingForm (V t₀) D)
  obtain ⟨M, hMr, hMK, hM⟩ := exists_le_ker_of_posDef_neg_crossingForm (V t₀) D hM'
  have hN' : ∀ x ∈ N, x ≠ 0 → V t₀ x x < 0 := fun x hx hx0 ↦ by
    simpa using hN ⟨x, hx⟩ (by simpa using hx0)
  filter_upwards [eventually_forall_lt_zero hsymm hh hpos hrem hN' hMK hM] with t ht
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq N M
  rw [LinearMap.BilinForm.inf_eq_bot_of_forall_apply_self_eq_zero (B := (V t₀).toBilinForm)
    (fun x hx hx0 ↦ (hN' x hx hx0).ne)
    (fun x hx ↦ by
      have h := LinearMap.mem_ker.1 (hMK hx)
      rw [ContinuousLinearMap.coe_coe] at h
      simp [h]), finrank_bot, add_zero] at hdim
  rw [← hNr, ← hM'r, ← hMr, ← hdim]
  exact le_sigNeg_of_negDef _ fun x hx0 ↦ by simpa using ht x x.property (by simpa using hx0)

/-- Lower bound for the positive index: eventually along {lean}`l`, the positive index of $`V t` is
at least that of {lean}`V t₀` plus that of the crossing form of {lean}`V t₀` and {lean}`D`. This is
the negative-index bound applied to the path $`-V`. -/
private theorem eventually_add_sigPos_le {l : Filter ℝ} {h : ℝ → ℝ} {D : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ t in l, 0 < h t)
    (hrem : (fun t ↦ V t - V t₀ - h t • D) =o[l] h) :
    ∀ᶠ t in l, sigPos (V t₀).toBilinForm.toQuadraticMap + sigPos (crossingForm (V t₀) D) ≤
      sigPos (V t).toBilinForm.toQuadraticMap := by
  have hsymm' : (-V t₀).toBilinForm.IsSymm := ⟨fun x y ↦ by simpa using hsymm.eq x y⟩
  have hrem' : (fun t ↦ -V t - -V t₀ - h t • -D) =o[l] h := by
    have hneg := (Asymptotics.isLittleO_neg_left (f' := fun t ↦ V t - V t₀ - h t • D) (g := h)
      (l := l)).2 hrem
    exact hneg.congr_left fun t ↦ by module
  -- The kernels of `-V t₀` and `V t₀` agree, so the two crossing forms are equivalent.
  have hK : (-V t₀).ker = (V t₀).ker := by
    ext x
    simp
  have hΓ : sigPos (crossingForm (-V t₀) D) = sigPos (crossingForm (V t₀) D) :=
    QuadraticMap.Equivalent.sigPos_eq ⟨⟨LinearEquiv.ofEq _ _ hK, fun v ↦ by simp [crossingForm]⟩⟩
  have hQ (L : E →L[ℝ] E →L[ℝ] ℝ) :
      (-L).toBilinForm.toQuadraticMap = -L.toBilinForm.toQuadraticMap := by
    ext x
    simp
  filter_upwards [eventually_add_sigNeg_le (V := fun t ↦ -V t) hsymm' hh hpos hrem'] with t ht
  simpa [hQ, hΓ] using ht

/-- The positive and negative indices of a symmetric form and the dimension of its kernel add up
to the dimension of the space. -/
theorem sigPos_add_sigNeg_add_finrank_ker {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : B.toBilinForm.IsSymm) :
    sigPos B.toBilinForm.toQuadraticMap + sigNeg B.toBilinForm.toQuadraticMap +
      Module.finrank ℝ B.ker = Module.finrank ℝ E := by
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toBilinForm.toQuadraticMap)
  rwa [LinearMap.BilinForm.radical_toQuadraticMap _ hB, ker_toBilinForm] at h

/-- At a regular crossing, eventually along {lean}`l` the negative index of $`V t` is that of
{lean}`V t₀` plus that of the crossing form, and $`V t` has trivial radical: the two lower bounds
add up to the dimension of the space. -/
private theorem eventually_sigNeg_eq_and_radical_eq_bot {l : Filter ℝ} {h : ℝ → ℝ}
    {D : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : (V t₀).toBilinForm.IsSymm) (hh : Tendsto h l (𝓝 0))
    (hpos : ∀ᶠ t in l, 0 < h t) (hrem : (fun t ↦ V t - V t₀ - h t • D) =o[l] h)
    (hreg : (crossingForm (V t₀) D).Nondegenerate) :
    ∀ᶠ t in l, sigNeg (V t).toBilinForm.toQuadraticMap =
      sigNeg (V t₀).toBilinForm.toQuadraticMap + sigNeg (crossingForm (V t₀) D) ∧
        (V t).toBilinForm.toQuadraticMap.radical = ⊥ := by
  filter_upwards [eventually_add_sigNeg_le hsymm hh hpos hrem,
    eventually_add_sigPos_le hsymm hh hpos hrem] with t hneg hpos
  have h₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (V t).toBilinForm.toQuadraticMap)
  have h₀ := sigPos_add_sigNeg_add_finrank_ker hsymm
  have hΓ := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hreg
  have hrad : Module.finrank ℝ (V t).toBilinForm.toQuadraticMap.radical = 0 := by omega
  exact ⟨by omega, Submodule.finrank_eq_zero.1 hrad⟩

/-- The conclusion of {name}`eventually_sigNeg_eq_and_radical_eq_bot` just after a regular crossing,
from a right derivative, with $`h t = t - t_0`. -/
private theorem eventually_nhdsGT_sigNeg_eq_and_radical_eq_bot {V' : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hV : HasDerivWithinAt V V' (Ici t₀) t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[>] t₀, sigNeg (V t).toBilinForm.toQuadraticMap =
      sigNeg (V t₀).toBilinForm.toQuadraticMap + sigNeg (crossingForm (V t₀) V') ∧
        (V t).toBilinForm.toQuadraticMap.radical = ⊥ := by
  refine eventually_sigNeg_eq_and_radical_eq_bot hsymm
    (((continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.2 ht) ?_ hreg
  exact ((hasDerivWithinAt_iff_isLittleO (f := V) (f' := V') (s := Ici t₀) (x := t₀)).1
    hV).mono (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- The conclusion of {name}`eventually_sigNeg_eq_and_radical_eq_bot` just before a regular
crossing, from a left derivative {lean}`V'`, with $`h t = t_0 - t` and $`D = -V'`. -/
private theorem eventually_nhdsLT_sigNeg_eq_and_radical_eq_bot {V' : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hV : HasDerivWithinAt V V' (Iic t₀) t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[<] t₀, sigNeg (V t).toBilinForm.toQuadraticMap =
      sigNeg (V t₀).toBilinForm.toQuadraticMap + sigPos (crossingForm (V t₀) V') ∧
        (V t).toBilinForm.toQuadraticMap.radical = ⊥ := by
  have hreg' : (crossingForm (V t₀) (-V')).Nondegenerate := by
    rwa [crossingForm_neg, QuadraticMap.nondegenerate_neg]
  have hrem : (fun t ↦ V t - V t₀ - (t₀ - t) • -V') =o[𝓝[<] t₀] fun t ↦ t₀ - t := by
    have hrem := ((hasDerivWithinAt_iff_isLittleO (f := V) (f' := V') (s := Iic t₀)
      (x := t₀)).1 hV).mono (nhdsWithin_mono _ Iio_subset_Iic_self)
    refine hrem.neg_right.congr (fun t ↦ ?_) fun t ↦ ?_
    · module
    · rw [neg_sub]
  filter_upwards [eventually_sigNeg_eq_and_radical_eq_bot hsymm
    (((continuous_sub_left t₀).tendsto' t₀ 0 (sub_self t₀)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.2 ht) hrem hreg'] with t ht
  rwa [crossingForm_neg, sigNeg_neg] at ht

/-- *The negative index just after a regular crossing.* Let {lean}`V` be a path of continuous
bilinear forms, symmetric at {lean}`t₀` and with right derivative {lean}`V'` there, whose crossing
form at {lean}`t₀` is nondegenerate. For $`t > t_0` close to {lean}`t₀`, the negative index of
$`V t` is the negative index of {lean}`V t₀` plus the negative index of the crossing form. -/
theorem eventually_sigNeg_eq_add_sigNeg_crossingForm {V' : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hV : HasDerivWithinAt V V' (Ici t₀) t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[>] t₀, sigNeg (V t).toBilinForm.toQuadraticMap =
      sigNeg (V t₀).toBilinForm.toQuadraticMap + sigNeg (crossingForm (V t₀) V') :=
  (eventually_nhdsGT_sigNeg_eq_and_radical_eq_bot hsymm hV hreg).mono fun _ ht ↦ ht.1

/-- *The negative index just before a regular crossing.* Let {lean}`V` be a path of continuous
bilinear forms, symmetric at {lean}`t₀` and with left derivative {lean}`V'` there, whose crossing
form at {lean}`t₀` is nondegenerate. For $`t < t_0` close to {lean}`t₀`, the negative index of
$`V t` is the negative index of {lean}`V t₀` plus the positive index of the crossing form. -/
theorem eventually_sigNeg_eq_add_sigPos_crossingForm {V' : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hV : HasDerivWithinAt V V' (Iic t₀) t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[<] t₀, sigNeg (V t).toBilinForm.toQuadraticMap =
      sigNeg (V t₀).toBilinForm.toQuadraticMap + sigPos (crossingForm (V t₀) V') :=
  (eventually_nhdsLT_sigNeg_eq_and_radical_eq_bot hsymm hV hreg).mono fun _ ht ↦ ht.1

/-- *The signature just after a regular crossing.* Let {lean}`V` be a path of continuous bilinear
forms, symmetric at {lean}`t₀` and with right derivative {lean}`V'` there, whose crossing form at
{lean}`t₀` is nondegenerate. For $`t > t_0` close to {lean}`t₀`, the signature of $`V t` is the
signature of {lean}`V t₀` plus the signature of the crossing form. -/
theorem eventually_sigPos_sub_sigNeg_eq_add_crossingForm {V' : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hV : HasDerivWithinAt V V' (Ici t₀) t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[>] t₀, (sigPos (V t).toBilinForm.toQuadraticMap : ℤ) -
        sigNeg (V t).toBilinForm.toQuadraticMap =
      (sigPos (V t₀).toBilinForm.toQuadraticMap : ℤ) - sigNeg (V t₀).toBilinForm.toQuadraticMap +
        ((sigPos (crossingForm (V t₀) V') : ℤ) - sigNeg (crossingForm (V t₀) V')) := by
  filter_upwards [eventually_nhdsGT_sigNeg_eq_and_radical_eq_bot hsymm hV hreg] with t ht
  have h₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (V t).toBilinForm.toQuadraticMap)
  rw [ht.2, finrank_bot] at h₁
  have h₀ := sigPos_add_sigNeg_add_finrank_ker hsymm
  have hΓ := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hreg
  omega

/-- *The signature just before a regular crossing.* Let {lean}`V` be a path of continuous bilinear
forms, symmetric at {lean}`t₀` and with left derivative {lean}`V'` there, whose crossing form at
{lean}`t₀` is nondegenerate. For $`t < t_0` close to {lean}`t₀`, the signature of $`V t` is the
signature of {lean}`V t₀` minus the signature of the crossing form. -/
theorem eventually_sigPos_sub_sigNeg_eq_sub_crossingForm {V' : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hV : HasDerivWithinAt V V' (Iic t₀) t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[<] t₀, (sigPos (V t).toBilinForm.toQuadraticMap : ℤ) -
        sigNeg (V t).toBilinForm.toQuadraticMap =
      (sigPos (V t₀).toBilinForm.toQuadraticMap : ℤ) - sigNeg (V t₀).toBilinForm.toQuadraticMap -
        ((sigPos (crossingForm (V t₀) V') : ℤ) - sigNeg (crossingForm (V t₀) V')) := by
  filter_upwards [eventually_nhdsLT_sigNeg_eq_and_radical_eq_bot hsymm hV hreg] with t ht
  have h₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (V t).toBilinForm.toQuadraticMap)
  rw [ht.2, finrank_bot] at h₁
  have h₀ := sigPos_add_sigNeg_add_finrank_ker hsymm
  have hΓ := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hreg
  omega

/-- *Regular crossings are isolated on the right.* A path of continuous bilinear forms, symmetric
just after {lean}`t₀` and at {lean}`t₀`, with right derivative at {lean}`t₀` and nondegenerate
crossing form there, is nondegenerate at every $`t > t_0` close to {lean}`t₀`. -/
theorem eventually_nhdsGT_nondegenerate_of_crossingForm_nondegenerate
    {V' : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : ∀ᶠ t in 𝓝[>] t₀, (V t).toBilinForm.IsSymm)
    (hsymm₀ : (V t₀).toBilinForm.IsSymm) (hV : HasDerivWithinAt V V' (Ici t₀) t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[>] t₀, (V t).toBilinForm.Nondegenerate := by
  filter_upwards [eventually_nhdsGT_sigNeg_eq_and_radical_eq_bot hsymm₀ hV hreg, hsymm]
    with t ht hts
  exact (LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff hts).1
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.2 ht.2)

/-- *Regular crossings are isolated on the left.* A path of continuous bilinear forms, symmetric
just before {lean}`t₀` and at {lean}`t₀`, with left derivative at {lean}`t₀` and nondegenerate
crossing form there, is nondegenerate at every $`t < t_0` close to {lean}`t₀`. -/
theorem eventually_nhdsLT_nondegenerate_of_crossingForm_nondegenerate
    {V' : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : ∀ᶠ t in 𝓝[<] t₀, (V t).toBilinForm.IsSymm)
    (hsymm₀ : (V t₀).toBilinForm.IsSymm) (hV : HasDerivWithinAt V V' (Iic t₀) t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[<] t₀, (V t).toBilinForm.Nondegenerate := by
  filter_upwards [eventually_nhdsLT_sigNeg_eq_and_radical_eq_bot hsymm₀ hV hreg, hsymm]
    with t ht hts
  exact (LinearMap.BilinForm.nondegenerate_toQuadraticMap_iff hts).1
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.2 ht.2)

/-- *Regular crossings are isolated.* A path of symmetric continuous bilinear forms, differentiable
at {lean}`t₀` with nondegenerate crossing form there, is nondegenerate at every $`t \ne t_0` close
to {lean}`t₀`. -/
theorem eventually_nondegenerate_of_crossingForm_nondegenerate {V' : E →L[ℝ] E →L[ℝ] ℝ}
    (hsymm : ∀ᶠ t in 𝓝 t₀, (V t).toBilinForm.IsSymm) (hV : HasDerivAt V V' t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[≠] t₀, (V t).toBilinForm.Nondegenerate := by
  have hsymm₀ := hsymm.self_of_nhds
  have hl := HasDerivAt.hasDerivWithinAt (f := V) (f' := V') (x := t₀) (s := Iic t₀) hV
  have hr := HasDerivAt.hasDerivWithinAt (f := V) (f' := V') (x := t₀) (s := Ici t₀) hV
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  exact ⟨eventually_nhdsLT_nondegenerate_of_crossingForm_nondegenerate
      (nhdsWithin_le_nhds hsymm) hsymm₀ hl hreg,
    eventually_nhdsGT_nondegenerate_of_crossingForm_nondegenerate
      (nhdsWithin_le_nhds hsymm) hsymm₀ hr hreg⟩

/-- *Regular crossings are isolated in an interval.* A path of continuous bilinear forms, symmetric
on $`[a, b]`, with derivative within $`[a, b]` at $`t_0 \in [a, b]` and nondegenerate crossing form
there, is nondegenerate at every $`t \ne t_0` of $`[a, b]` close to {lean}`t₀`. At an endpoint of
$`[a, b]` only the one-sided derivative into $`[a, b]` is used. -/
theorem eventually_nhdsWithin_Icc_diff_nondegenerate_of_crossingForm_nondegenerate {a b : ℝ}
    {V' : E →L[ℝ] E →L[ℝ] ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hsymm : ∀ t ∈ Icc a b, (V t).toBilinForm.IsSymm) (hV : HasDerivWithinAt V V' (Icc a b) t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t in 𝓝[Icc a b \ {t₀}] t₀, (V t).toBilinForm.Nondegenerate := by
  rw [← Ico_union_Ioc_eq_Icc_sdiff_singleton ht₀.1 ht₀.2, nhdsWithin_union, eventually_sup]
  constructor
  · rcases ht₀.1.eq_or_lt with rfl | hat
    · simp
    · exact (eventually_nhdsLT_nondegenerate_of_crossingForm_nondegenerate
        (mem_of_superset (Icc_mem_nhdsLT_of_mem ⟨hat, ht₀.2⟩) hsymm) (hsymm t₀ ht₀)
        (HasDerivWithinAt.mono_of_mem_nhdsWithin (f := V)
          (f' := V') hV (Icc_mem_nhdsLE_of_mem ⟨hat, ht₀.2⟩)) hreg).filter_mono
        (nhdsWithin_mono _ Ico_subset_Iio_self)
  · rcases ht₀.2.eq_or_lt with rfl | htb
    · simp
    · exact (eventually_nhdsGT_nondegenerate_of_crossingForm_nondegenerate
        (mem_of_superset (Icc_mem_nhdsGT_of_mem ⟨ht₀.1, htb⟩) hsymm) (hsymm t₀ ht₀)
        (HasDerivWithinAt.mono_of_mem_nhdsWithin (f := V)
          (f' := V') hV (Icc_mem_nhdsGE_of_mem ⟨ht₀.1, htb⟩)) hreg).filter_mono
        (nhdsWithin_mono _ Ioc_subset_Ioi_self)

/-- *The jump of the negative index across a regular crossing.* For a path of continuous bilinear
forms, symmetric at {lean}`t₀` and differentiable there with nondegenerate crossing form, the
negative index of $`V t_1` for $`t_1 < t_0` exceeds that of $`V t_2` for $`t_2 > t_0`, both close to
{lean}`t₀`, by the signature of the crossing form. -/
theorem eventually_sigNeg_sub_sigNeg_eq_sigPos_sub_sigNeg_crossingForm
    {V' : E →L[ℝ] E →L[ℝ] ℝ} (hsymm : (V t₀).toBilinForm.IsSymm) (hV : HasDerivAt V V' t₀)
    (hreg : (crossingForm (V t₀) V').Nondegenerate) :
    ∀ᶠ t₁ in 𝓝[<] t₀, ∀ᶠ t₂ in 𝓝[>] t₀,
      (sigNeg (V t₁).toBilinForm.toQuadraticMap : ℤ) - sigNeg (V t₂).toBilinForm.toQuadraticMap =
        sigPos (crossingForm (V t₀) V') - sigNeg (crossingForm (V t₀) V') := by
  have hl := HasDerivAt.hasDerivWithinAt (f := V) (f' := V') (x := t₀) (s := Iic t₀) hV
  have hr := HasDerivAt.hasDerivWithinAt (f := V) (f' := V') (x := t₀) (s := Ici t₀) hV
  filter_upwards [eventually_sigNeg_eq_add_sigPos_crossingForm hsymm hl hreg] with t₁ ht₁
  filter_upwards [eventually_sigNeg_eq_add_sigNeg_crossingForm hsymm hr hreg] with t₂ ht₂
  rw [ht₁, ht₂]
  push_cast
  ring

/-- *The negative index across a crossing with a one-dimensional kernel.* Let {lean}`V` be a path of
continuous bilinear forms, symmetric at {lean}`t₀` and differentiable there with derivative
{lean}`V'`, such that the kernel of {lean}`V t₀` is the line spanned by {lean}`v` and
{lean}`V' v v ≠ 0`. Then the negative index of $`V t` exceeds that of {lean}`V t₀` by one just after
{lean}`t₀` if {lean}`V' v v < 0`, and just before {lean}`t₀` if {lean}`V' v v > 0`; on the other
side it is that of {lean}`V t₀`. -/
theorem eventually_sigNeg_eq_of_ker_eq_span {V' : E →L[ℝ] E →L[ℝ] ℝ} {v : E}
    (hsymm : (V t₀).toBilinForm.IsSymm) (hV : HasDerivAt V V' t₀) (hker : (V t₀).ker = ℝ ∙ v)
    (hvv : V' v v ≠ 0) :
    (∀ᶠ t in 𝓝[>] t₀, sigNeg (V t).toBilinForm.toQuadraticMap =
      sigNeg (V t₀).toBilinForm.toQuadraticMap + if V' v v < 0 then 1 else 0) ∧
    ∀ᶠ t in 𝓝[<] t₀, sigNeg (V t).toBilinForm.toQuadraticMap =
      sigNeg (V t₀).toBilinForm.toQuadraticMap + if V' v v < 0 then 0 else 1 := by
  have hv : v ≠ 0 := by rintro rfl; simp at hvv
  have hreg := (nondegenerate_crossingForm_iff_of_ker_eq_span hker hv).2 hvv
  have hl := HasDerivAt.hasDerivWithinAt (f := V) (f' := V') (x := t₀) (s := Iic t₀) hV
  have hr := HasDerivAt.hasDerivWithinAt (f := V) (f' := V') (x := t₀) (s := Ici t₀) hV
  refine ⟨(eventually_sigNeg_eq_add_sigNeg_crossingForm hsymm hr hreg).mono fun t ht ↦ ?_,
    (eventually_sigNeg_eq_add_sigPos_crossingForm hsymm hl hreg).mono fun t ht ↦ ?_⟩ <;>
  rw [ht] <;> rcases lt_or_gt_of_ne hvv with hneg | hpos
  · simp [sigNeg_crossingForm_of_ker_eq_span_of_neg hker hneg, hneg]
  · simp [sigNeg_crossingForm_of_ker_eq_span_of_pos hker hpos, hpos.not_gt]
  · simp [sigPos_crossingForm_of_ker_eq_span_of_neg hker hneg, hneg]
  · simp [sigPos_crossingForm_of_ker_eq_span_of_pos hker hpos, hpos.not_gt]

/-! ### The crossings of a path on a compact interval -/

variable {V' : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {a b : ℝ}

omit [FiniteDimensional ℝ E] in
/-- A degenerate member of a path on $`[a, b]` with nondegenerate endpoints lies in the open
interval. -/
private theorem mem_Ioo_of_not_nondegenerate (ha : (V a).toBilinForm.Nondegenerate)
    (hb : (V b).toBilinForm.Nondegenerate) {t : ℝ} (ht : t ∈ Icc a b)
    (hnd : ¬ (V t).toBilinForm.Nondegenerate) : t ∈ Ioo a b :=
  ⟨ht.1.lt_of_ne (by rintro rfl; exact hnd ha), ht.2.lt_of_ne (by rintro rfl; exact hnd hb)⟩

/-- *A path with regular crossings has finitely many crossings.* Let {lean}`V` be a path of
symmetric continuous bilinear forms, continuous on $`[a, b]`, with nondegenerate endpoints, and with
a derivative $`V' t` and nondegenerate crossing form at each of its crossings $`t`. Then the
crossings, the parameters $`t \in [a, b]` at which $`V t` is degenerate, form a finite set. -/
theorem finite_setOfPred_not_nondegenerate (hc : ContinuousOn V (Icc a b))
    (hsymm : ∀ t ∈ Icc a b, (V t).toBilinForm.IsSymm)
    (ha : (V a).toBilinForm.Nondegenerate) (hb : (V b).toBilinForm.Nondegenerate)
    (hreg : ∀ t ∈ Icc a b, ¬ (V t).toBilinForm.Nondegenerate →
      HasDerivAt V (V' t) t ∧ (crossingForm (V t) (V' t)).Nondegenerate) :
    {t ∈ Icc a b | ¬ (V t).toBilinForm.Nondegenerate}.Finite := by
  -- The crossings form a closed, hence compact, subset of `[a, b]` without accumulation points.
  have hclosed : IsClosed {t ∈ Icc a b | ¬ (V t).toBilinForm.Nondegenerate} := by
    simpa only [Set.preimage_compl, Set.preimage_ofPred_eq, Set.compl_ofPred,
      Set.inter_ofPred_eq_sep] using hc.preimage_isClosed_of_isClosed isClosed_Icc
        ContinuousLinearMap.isOpen_setOf_nondegenerate_toBilinForm.isClosed_compl
  refine (isCompact_Icc.of_isClosed_subset hclosed fun t ht ↦ ht.1).finite
    (isDiscrete_iff_nhdsNE.2 fun t ht ↦ ?_)
  have ht' := mem_Ioo_of_not_nondegenerate ha hb ht.1 ht.2
  obtain ⟨hd, hΓ⟩ := hreg t ht.1 ht.2
  rw [inf_principal_eq_bot]
  filter_upwards [eventually_nondegenerate_of_crossingForm_nondegenerate
    (eventually_of_mem (Icc_mem_nhds ht'.1 ht'.2) hsymm) hd hΓ] with s hs hsS
  exact hsS.2 hs

/-- The crossing formula for a finite set {lean}`S` of regular crossings in $`(a, b)` outside which
the path is nondegenerate, by induction on {lean}`S` from its largest element. -/
private theorem sigNeg_sub_sigNeg_eq_sum_crossingForm_of_finset (S : Finset ℝ) :
    ∀ b, a ≤ b → ContinuousOn V (Icc a b) → (∀ t ∈ Icc a b, (V t).toBilinForm.IsSymm) →
      (∀ t ∈ Icc a b, t ∉ S → (V t).toBilinForm.Nondegenerate) →
      (∀ t ∈ S, t ∈ Ioo a b ∧ HasDerivAt V (V' t) t ∧
        (crossingForm (V t) (V' t)).Nondegenerate) →
      (sigNeg (V a).toBilinForm.toQuadraticMap : ℤ) - sigNeg (V b).toBilinForm.toQuadraticMap =
        ∑ t ∈ S, ((sigPos (crossingForm (V t) (V' t)) : ℤ) -
          sigNeg (crossingForm (V t) (V' t))) := by
  classical
  induction S using Finset.induction_on_max with
  | empty =>
    intro b hab hc hsymm hnd _
    rw [Finset.sum_empty, sub_eq_zero, Nat.cast_inj]
    exact sigNeg_toBilinForm_eq_of_isPreconnected isPreconnected_Icc hc hsymm
      (fun t ht ↦ hnd t ht (Finset.notMem_empty t)) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  | insert s S hlt ih =>
    intro b _ hc hsymm hnd hS
    obtain ⟨⟨has, hsb⟩, hd, hΓ⟩ := hS s (Finset.mem_insert_self s S)
    -- Choose `t₁ < s < t₂`, with `t₁` above every other crossing, across which the negative index
    -- jumps by the signature of the crossing form at `s`.
    have hleft : ∀ᶠ t in 𝓝[<] s, t ∈ Ioo a s ∧ ∀ x ∈ S, x < t :=
      (eventually_mem_set.2 (Ioo_mem_nhdsLT has)).and <| (eventually_all_finset S).2 fun x hx ↦
        (eventually_mem_set.2 (Ioo_mem_nhdsLT (hlt x hx))).mono fun t ht ↦ ht.1
    obtain ⟨t₁, ⟨⟨hat₁, ht₁s⟩, hSt₁⟩, hjump⟩ := (hleft.and
      (eventually_sigNeg_sub_sigNeg_eq_sigPos_sub_sigNeg_crossingForm
        (hsymm s ⟨has.le, hsb.le⟩) hd hΓ)).exists
    obtain ⟨t₂, ⟨hst₂, ht₂b⟩, hjump⟩ :=
      ((eventually_mem_set.2 (Ioo_mem_nhdsGT hsb)).and hjump).exists
    -- On `[t₂, b]` there is no crossing, so the negative index is constant there.
    have hright : (sigNeg (V t₂).toBilinForm.toQuadraticMap : ℤ) =
        sigNeg (V b).toBilinForm.toQuadraticMap := by
      have hsub : Icc t₂ b ⊆ Icc a b := Icc_subset_Icc (has.trans hst₂).le le_rfl
      refine congrArg _ (sigNeg_toBilinForm_eq_of_isPreconnected isPreconnected_Icc (hc.mono hsub)
        (fun t ht ↦ hsymm t (hsub ht)) (fun t ht ↦ hnd t (hsub ht) ?_)
        (left_mem_Icc.2 ht₂b.le) (right_mem_Icc.2 ht₂b.le))
      rw [Finset.mem_insert, not_or]
      exact ⟨(hst₂.trans_le ht.1).ne', fun htS ↦ (hlt t htS).not_gt (hst₂.trans_le ht.1)⟩
    -- On `[a, t₁]` the crossings are those of `S`, and the induction hypothesis applies.
    have hsub : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc le_rfl (ht₁s.trans hsb).le
    have hinit := ih t₁ hat₁.le (hc.mono hsub) (fun t ht ↦ hsymm t (hsub ht))
      (fun t ht htS ↦ hnd t (hsub ht) (by
        rw [Finset.mem_insert, not_or]
        exact ⟨(ht.2.trans_lt ht₁s).ne, htS⟩))
      (fun t htS ↦ ⟨⟨(hS t (Finset.mem_insert_of_mem htS)).1.1, hSt₁ t htS⟩,
        (hS t (Finset.mem_insert_of_mem htS)).2⟩)
    rw [Finset.sum_insert fun h ↦ (hlt s h).false]
    linarith

end ContinuousLinearMap
