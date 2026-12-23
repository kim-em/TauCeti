/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.QuadraticForm.OpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral bounds under self-adjoint perturbations

Let $`A` be a self-adjoint partial linear map on a complex Hilbert space and $`V` a bounded
self-adjoint operator, so that $`A + V` (written $`V \mathbin{+_{v}} A`) is self-adjoint on
$`\operatorname{dom}(A)` ({name}`LinearPMap.isSelfAdjoint_perturb_bounded`). By
{name}`IsSelfAdjoint.spectralPVM_proj_Iio_eq_zero_iff`, the vanishing of the spectral measure of
$`A` on $`(-\infty, \gamma)` is equivalent to the form bound
$`\gamma \|x\|^2 \le \operatorname{re} \langle A(x), x \rangle` on $`\operatorname{dom}(A)`, so it
says that the spectral support of $`A` lies in $`[\gamma, \infty)`. Form bounds add under the
perturbation, which moves the ends of the spectral support:

* if $`m \|x\|^2 \le \operatorname{re} \langle V(x), x \rangle` for every $`x`, the lower end of the
  spectral support of $`A + V` is at least that of $`A` plus $`m`;
* if $`\operatorname{re} \langle V(x), x \rangle \le M \|x\|^2` for every $`x`, the lower end of the
  spectral support of $`A + V` is at most that of $`A` plus $`M`;
* symmetrically, the upper end of the spectral support of $`A + V` is at most that of $`A` plus $`M`
  and at least that of $`A` plus $`m`.

With $`m = -\|V\|` and $`M = \|V\|`, the lower and upper ends of the spectral support move by at
most $`\|V\|`.

For an unbounded symmetric perturbation $`W` with $`\|W x\| \le a \|x\| + b \|A x\|`, $`0 \le a` and
$`0 \le b < 1`, the self-adjoint $`A + W` of the Kato–Rellich theorem is bounded below by
$`\gamma - \max (a / (1 - b)) (a + b |\gamma|)` when $`A` is bounded below by $`\gamma`: every real
number below this bound is a resolvent point of $`A + W`
({name}`IsSelfAdjoint.ofReal_mem_continuousResolventSet_add_of_isRelativelyBounded`), so the
spectral measure of $`A + W` vanishes there.

## Main results

* {forward}`IsSelfAdjoint.spectralPVM_proj_Iio_perturb_bounded_eq_zero`: lower bound on the bottom
  of the spectral support of $`A + V`.
* {forward}`IsSelfAdjoint.spectralPVM_proj_Iio_eq_zero_of_perturb_bounded`: upper bound on the
  bottom of the spectral support of $`A + V`.
* {forward}`IsSelfAdjoint.spectralPVM_proj_Ioi_perturb_bounded_eq_zero`: upper bound on the top of
  the spectral support of $`A + V`.
* {forward}`IsSelfAdjoint.spectralPVM_proj_Ioi_eq_zero_of_perturb_bounded`: lower bound on the top
  of the spectral support of $`A + V`.
* {forward}`IsSelfAdjoint.spectralPVM_proj_Iio_sub_norm_perturb_bounded_eq_zero`,
  {forward}`IsSelfAdjoint.spectralPVM_proj_Iio_sub_norm_eq_zero_of_perturb_bounded`,
  {forward}`IsSelfAdjoint.spectralPVM_proj_Ioi_add_norm_perturb_bounded_eq_zero`,
  {forward}`IsSelfAdjoint.spectralPVM_proj_Ioi_add_norm_eq_zero_of_perturb_bounded`: the bounds with
  $`\pm\|V\|`.
* {forward}`IsSelfAdjoint.mul_norm_sq_le_re_inner_add_of_isRelativelyBounded`: the Kato–Rellich
  lower bound.

## References

* T. Kato, _Perturbation Theory for Linear Operators_, 2nd ed., Springer (1976), §V.4.1.
* G. Teschl, _Mathematical Methods in Quantum Mechanics_, 2nd ed., AMS (2014), Theorem 6.4.
-/

public section

noncomputable section

open Complex TauCeti
open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H} {V : H →L[ℂ] H}

omit [CompleteSpace H] in
/-- The quadratic form of $`A + V` at a vector of
$`\operatorname{dom}(A + V) = \operatorname{dom}(A)` is the sum of the quadratic forms. -/
private theorem re_inner_perturb_bounded (x : A.domain) :
    re ⟪(V.toLinearMap +ᵥ A) x, (x : H)⟫_ℂ = re ⟪A x, (x : H)⟫_ℂ + re ⟪V x, (x : H)⟫_ℂ := by
  rw [LinearPMap.vadd_apply, ContinuousLinearMap.coe_coe, inner_add_left, add_re, add_comm]

/-- *Lower bound on the bottom of the spectral support under a bounded perturbation.* If the
spectral measure of a self-adjoint {lean}`A` vanishes on $`(-\infty, \gamma)` and
$`m \|x\|^2 \le \operatorname{re} \langle V(x), x \rangle` for a bounded self-adjoint {lean}`V`,
then the spectral measure of $`A + V` vanishes on $`(-\infty, \gamma + m)`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Iio_perturb_bounded_eq_zero (hA : IsSelfAdjoint A)
    (hV : IsSelfAdjoint V) {γ m : ℝ}
    (hAγ : (A.spectralPVM hA).proj (Set.Iio γ) measurableSet_Iio = 0)
    (hVm : ∀ x : H, m * ‖x‖ ^ 2 ≤ re ⟪V x, x⟫_ℂ) :
    ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Iio (γ + m)) measurableSet_Iio = 0 := by
  rw [IsSelfAdjoint.spectralPVM_proj_Iio_eq_zero_iff] at hAγ ⊢
  intro x
  rw [re_inner_perturb_bounded]
  have := hAγ x
  have := hVm x
  linarith

/-- *Upper bound on the bottom of the spectral support under a bounded perturbation.* If the
spectral measure of $`A + V` vanishes on $`(-\infty, \gamma)`, for a self-adjoint {lean}`A` and a
bounded self-adjoint {lean}`V` with $`\operatorname{re} \langle V(x), x \rangle \le M \|x\|^2`, then
the spectral measure of {lean}`A` vanishes on $`(-\infty, \gamma - M)`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Iio_eq_zero_of_perturb_bounded
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) {γ M : ℝ}
    (hAVγ : ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Iio γ) measurableSet_Iio = 0)
    (hVM : ∀ x : H, re ⟪V x, x⟫_ℂ ≤ M * ‖x‖ ^ 2) :
    (A.spectralPVM hA).proj (Set.Iio (γ - M)) measurableSet_Iio = 0 := by
  rw [IsSelfAdjoint.spectralPVM_proj_Iio_eq_zero_iff] at hAVγ ⊢
  intro x
  have h := hAVγ x
  rw [re_inner_perturb_bounded] at h
  have := hVM x
  linarith

/-- *Upper bound on the top of the spectral support under a bounded perturbation.* If the spectral
measure of a self-adjoint {lean}`A` vanishes on $`(\gamma, \infty)` and
$`\operatorname{re} \langle V(x), x \rangle \le M \|x\|^2` for a bounded self-adjoint {lean}`V`,
then the spectral measure of $`A + V` vanishes on $`(\gamma + M, \infty)`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Ioi_perturb_bounded_eq_zero (hA : IsSelfAdjoint A)
    (hV : IsSelfAdjoint V) {γ M : ℝ}
    (hAγ : (A.spectralPVM hA).proj (Set.Ioi γ) measurableSet_Ioi = 0)
    (hVM : ∀ x : H, re ⟪V x, x⟫_ℂ ≤ M * ‖x‖ ^ 2) :
    ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Ioi (γ + M)) measurableSet_Ioi = 0 := by
  rw [IsSelfAdjoint.spectralPVM_proj_Ioi_eq_zero_iff] at hAγ ⊢
  intro x
  rw [re_inner_perturb_bounded]
  have := hAγ x
  have := hVM x
  linarith

/-- *Lower bound on the top of the spectral support under a bounded perturbation.* If the spectral
measure of $`A + V` vanishes on $`(\gamma, \infty)`, for a self-adjoint {lean}`A` and a bounded
self-adjoint {lean}`V` with $`m \|x\|^2 \le \operatorname{re} \langle V(x), x \rangle`, then the
spectral measure of {lean}`A` vanishes on $`(\gamma - m, \infty)`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Ioi_eq_zero_of_perturb_bounded
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) {γ m : ℝ}
    (hAVγ : ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Ioi γ) measurableSet_Ioi = 0)
    (hVm : ∀ x : H, m * ‖x‖ ^ 2 ≤ re ⟪V x, x⟫_ℂ) :
    (A.spectralPVM hA).proj (Set.Ioi (γ - m)) measurableSet_Ioi = 0 := by
  rw [IsSelfAdjoint.spectralPVM_proj_Ioi_eq_zero_iff] at hAVγ ⊢
  intro x
  have h := hAVγ x
  rw [re_inner_perturb_bounded] at h
  have := hVm x
  linarith

/-- *Lower bound on the bottom of the spectral support up to $`\|V\|`.* If the spectral measure of a
self-adjoint {lean}`A` vanishes on $`(-\infty, \gamma)`, then that of $`A + V` vanishes on
$`(-\infty, \gamma - \|V\|)` for every bounded self-adjoint {lean}`V`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Iio_sub_norm_perturb_bounded_eq_zero
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) {γ : ℝ}
    (hAγ : (A.spectralPVM hA).proj (Set.Iio γ) measurableSet_Iio = 0) :
    ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Iio (γ - ‖V‖)) measurableSet_Iio = 0 := by
  simpa only [sub_eq_add_neg] using hA.spectralPVM_proj_Iio_perturb_bounded_eq_zero hV hAγ
    (m := -‖V‖) fun x ↦ by
      rw [neg_mul]
      exact neg_le_of_abs_le (V.abs_re_inner_map_self_le_opNorm x)

/-- *Upper bound on the bottom of the spectral support up to $`\|V\|`.* If the spectral measure of
$`A + V` vanishes on $`(-\infty, \gamma)`, for a self-adjoint {lean}`A` and a bounded self-adjoint
{lean}`V`, then that of {lean}`A` vanishes on $`(-\infty, \gamma - \|V\|)`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Iio_sub_norm_eq_zero_of_perturb_bounded
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) {γ : ℝ}
    (hAVγ : ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Iio γ) measurableSet_Iio = 0) :
    (A.spectralPVM hA).proj (Set.Iio (γ - ‖V‖)) measurableSet_Iio = 0 :=
  hA.spectralPVM_proj_Iio_eq_zero_of_perturb_bounded hV hAVγ
    fun x ↦ le_of_abs_le (V.abs_re_inner_map_self_le_opNorm x)

/-- *Upper bound on the top of the spectral support up to $`\|V\|`.* If the spectral measure of a
self-adjoint {lean}`A` vanishes on $`(\gamma, \infty)`, then that of $`A + V` vanishes on
$`(\gamma + \|V\|, \infty)` for every bounded self-adjoint {lean}`V`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Ioi_add_norm_perturb_bounded_eq_zero
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) {γ : ℝ}
    (hAγ : (A.spectralPVM hA).proj (Set.Ioi γ) measurableSet_Ioi = 0) :
    ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Ioi (γ + ‖V‖)) measurableSet_Ioi = 0 :=
  hA.spectralPVM_proj_Ioi_perturb_bounded_eq_zero hV hAγ
    fun x ↦ le_of_abs_le (V.abs_re_inner_map_self_le_opNorm x)

/-- *Lower bound on the top of the spectral support up to $`\|V\|`.* If the spectral measure of
$`A + V` vanishes on $`(\gamma, \infty)`, for a self-adjoint {lean}`A` and a bounded self-adjoint
{lean}`V`, then that of {lean}`A` vanishes on $`(\gamma + \|V\|, \infty)`. -/
theorem _root_.IsSelfAdjoint.spectralPVM_proj_Ioi_add_norm_eq_zero_of_perturb_bounded
    (hA : IsSelfAdjoint A) (hV : IsSelfAdjoint V) {γ : ℝ}
    (hAVγ : ((V.toLinearMap +ᵥ A).spectralPVM (isSelfAdjoint_perturb_bounded hA hV)).proj
      (Set.Ioi γ) measurableSet_Ioi = 0) :
    (A.spectralPVM hA).proj (Set.Ioi (γ + ‖V‖)) measurableSet_Ioi = 0 := by
  simpa only [sub_neg_eq_add] using hA.spectralPVM_proj_Ioi_eq_zero_of_perturb_bounded hV hAVγ
    (m := -‖V‖) fun x ↦ by
      rw [neg_mul]
      exact neg_le_of_abs_le (V.abs_re_inner_map_self_le_opNorm x)

section KatoRellich

variable {W : H →ₗ.[ℂ] H}

/-- *The Kato–Rellich lower bound.* Let {lean}`A` be self-adjoint with
$`\gamma \|x\|^2 \le \operatorname{re} \langle A(x), x \rangle` on $`\operatorname{dom}(A)`, and let
{lean}`W` be symmetric with $`\operatorname{dom}(A) \subseteq \operatorname{dom}(W)` and
$`\|W(x)\| \le a \|x\| + b \|A(x)\|` on $`\operatorname{dom}(A)`, where $`0 \le a` and
$`0 \le b < 1`. Then the self-adjoint operator $`A + W` is bounded below by
{lean}`γ - max (a / (1 - b)) (a + b * |γ|)`. -/
theorem _root_.IsSelfAdjoint.mul_norm_sq_le_re_inner_add_of_isRelativelyBounded
    (hA : IsSelfAdjoint A) (hW : W.IsFormalAdjoint W) {a b γ : ℝ}
    (hAW : W.IsRelativelyBounded A a b) (ha : 0 ≤ a) (hb₀ : 0 ≤ b) (hb : b < 1)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_ℂ) (x : (A + W).domain) :
    (γ - max (a / (1 - b)) (a + b * |γ|)) * ‖(x : H)‖ ^ 2 ≤ re ⟪(A + W) x, (x : H)⟫_ℂ := by
  have hAW' := hA.add_of_isRelativelyBounded hW hAW hb
  refine ((hAW'.spectralPVM_proj_Iio_eq_zero_iff _).1 ?_) x
  exact hAW'.spectralPVM_proj_eq_zero_of_forall_mem_continuousResolventSet measurableSet_Iio
    fun t ht ↦
      hA.ofReal_mem_continuousResolventSet_add_of_isRelativelyBounded hW hAW ha hb₀ hb hγ ht

end KatoRellich

end LinearPMap
