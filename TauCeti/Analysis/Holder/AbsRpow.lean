/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.CompLinear
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.SpecialFunctions.Pow.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The power $`|x|^{k + \beta}` in the bounded Hölder spaces

For $`k : \mathbb{N}` and $`0 < \beta \le 1`, the function $`|x|^{k + \beta}` on $`\mathbb{R}` is
$`C^k`, and its $`k`-th derivative is $`c \cdot \operatorname{sgn}(x)^k |x|^{\beta}` with
$`c = (k + \beta)(k + \beta - 1) \cdots (\beta + 1)`. This file shows that it sits exactly in the
bounded Hölder space $`C_b^{k,\beta}` near the origin and in no smaller one:

* *Membership* ({forward}`TauCeti.exists_ckHolderSpace_coe_eq_mul_abs_rpow`). For a compactly
  supported $`C^{k+1}` cutoff $`\chi`, the function $`\chi(x) |x|^{k + \beta}` lies in
  $`C_b^{k,\beta}(\mathbb{R})`, an instance of {name}`TauCeti.CkHolderSpace.exists_coe_eq_smul`.
  Taking for $`\chi` a bump equal to one on $`[-1, 1]` gives a compactly supported element of
  $`C_b^{k,\beta}(\mathbb{R})` equal to $`|x|^{k + \beta}` on $`(-1, 1)`
  ({forward}`TauCeti.exists_ckHolderSpace_eqOn_abs_rpow`). Likewise $`\chi(x) x |x|` lies in
  $`C_b^{1,1}(\mathbb{R})` ({forward}`TauCeti.exists_ckHolderSpace_coe_eq_mul_mul_abs`).
* *Sharpness* ({forward}`TauCeti.not_exists_ckHolderSpace_coe_eq_of_eventuallyEq_abs_rpow`). For
  $`\alpha > \beta` no element of $`C_b^{k,\alpha}(\mathbb{R})` agrees with $`|x|^{k + \beta}` near
  the origin: its $`k`-th derivative would be $`\alpha`-Hölder near $`0`, while that of
  $`|x|^{k + \beta}` is not ({name}`TauCeti.not_holderOnWith_iteratedFDeriv_abs_rpow`).

Both transfer along a nonzero continuous linear functional $`\mathcal{l}` on a normed space $`E`, by
precomposition ({name}`TauCeti.CkHolderSpace.compLinearL`): $`|\mathcal{l} x|^{k + \beta}` agrees
near the hyperplane $`\mathcal{l} = 0` with an element of $`C_b^{k,\beta}(E)`
({forward}`TauCeti.exists_ckHolderSpace_eq_abs_rpow_comp`) and with no element of
$`C_b^{k,\alpha}(E)` for $`\alpha > \beta`
({forward}`TauCeti.not_exists_ckHolderSpace_eq_abs_rpow_comp`). These are the data that show the
data spaces of the parabolic Cauchy problem to be sharp.

The $`k`-th derivative and its Hölder bound are {name}`TauCeti.iteratedDeriv_abs_rpow` and
{name}`TauCeti.holderWith_iteratedFDeriv_abs_rpow`, in
{module}`TauCeti.Analysis.SpecialFunctions.Pow.Regularity`.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti

/-! ## $`|x|^{k + \beta}` in $`C_b^{k,\beta}` and not in $`C_b^{k,\alpha}` -/

/-- *$`\chi |x|^{k + \beta}` lies in $`C_b^{k,\beta}`.* For $`0 < \beta \le 1` and a compactly
supported $`C^{k+1}` function {lean}`χ` on the line, the map $`x \mapsto \chi(x) |x|^{k + \beta}`
lies in $`C_b^{k,\beta}(\mathbb{R})`. -/
theorem exists_ckHolderSpace_coe_eq_mul_abs_rpow (k : ℕ) {β : ℝ≥0} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (k + 1) χ) (hχc : HasCompactSupport χ) :
    ∃ g : CkHolderSpace k β ℝ ℝ, ⇑g = fun x ↦ χ x * |x| ^ ((k : ℝ) + β) := by
  have hkp : (k : ℝ) < k + β := lt_add_of_pos_right _ hβ₀
  have hf : ContDiff ℝ k fun x : ℝ ↦ |x| ^ ((k : ℝ) + β) := contDiff_abs_rpow_of_lt hkp
  simpa only [smul_eq_mul] using CkHolderSpace.exists_coe_eq_smul k hβ₁ hf
    (holderWith_iteratedFDeriv_abs_rpow k hβ₀ hβ₁) hχ hχc

/-- *$`\chi x |x|` lies in $`C_b^{1,1}`.* For a compactly supported $`C^2` function {lean}`χ` on the
line, the map $`x \mapsto \chi(x) (x |x|)` lies in $`C_b^{1,1}(\mathbb{R})`. -/
theorem exists_ckHolderSpace_coe_eq_mul_mul_abs {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχc : HasCompactSupport χ) :
    ∃ g : CkHolderSpace 1 1 ℝ ℝ, ⇑g = fun x ↦ χ x * (x * |x|) := by
  simpa only [smul_eq_mul] using CkHolderSpace.exists_coe_eq_smul 1 le_rfl
    (by simpa using contDiff_mul_abs) holderWith_iteratedFDeriv_one_mul_abs
    (by simpa [one_add_one_eq_two] using hχ) hχc

/-- *$`|x|^{k + \beta}` is $`C^{k,\beta}` near the origin.* For $`0 < \beta \le 1`, some compactly
supported element of $`C_b^{k,\beta}(\mathbb{R})` equals $`|x|^{k + \beta}` on $`(-1, 1)`: the power
multiplied by a smooth bump equal to one there. -/
theorem exists_ckHolderSpace_eqOn_abs_rpow (k : ℕ) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ f : CkHolderSpace k β ℝ ℝ, HasCompactSupport f ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, f x = |x| ^ ((k : ℝ) + β) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  obtain ⟨f, hf⟩ := exists_ckHolderSpace_coe_eq_mul_abs_rpow k hβ0 hβ1 χ.contDiff
    χ.hasCompactSupport
  refine ⟨f, hf ▸ χ.hasCompactSupport.mul_right, fun x hx ↦ ?_⟩
  have hx1 : x ∈ closedBall (0 : ℝ) χ.rIn := by
    rw [mem_closedBall, Real.dist_0_eq_abs]
    exact (abs_lt.2 hx).le
  rw [congrFun hf x, χ.one_of_mem_closedBall hx1, one_mul]

/-- *$`|x|^{k + \beta}` is not $`C^{k,\alpha}` at $`0` for $`\alpha > \beta`.* For
$`0 < \beta < \alpha`, no element of $`C_b^{k,\alpha}(\mathbb{R})` agrees with $`|x|^{k + \beta}`
near $`0`: its {lean}`k`-th derivative would be {lean}`α`-Hölder near the origin, while the
{lean}`k`-th derivative of $`|x|^{k + \beta}` is a nonzero multiple of
$`\operatorname{sgn}(x)^k |x|^{\beta}`. -/
theorem not_exists_ckHolderSpace_coe_eq_of_eventuallyEq_abs_rpow (k : ℕ) {β α : ℝ≥0}
    (hβ : 0 < β) (hβα : β < α) {g : ℝ → ℝ} (hg : g =ᶠ[𝓝 0] fun x ↦ |x| ^ ((k : ℝ) + β)) :
    ¬ ∃ G : CkHolderSpace k α ℝ ℝ, ⇑G = g := by
  rintro ⟨G, rfl⟩
  obtain ⟨C, hC⟩ := G.memHolder_iteratedFDeriv
  have hkp : (k : ℝ) < k + β := lt_add_of_pos_right _ hβ
  refine not_holderOnWith_iteratedFDeriv_abs_rpow hkp (C := C)
    (γ := α) (by rw [add_sub_cancel_left]; exact_mod_cast hβα) (hg.iteratedFDeriv ℝ k)
    fun x hx y hy ↦ ?_
  rw [← (hx : _ = _), ← (hy : _ = _)]
  exact hC x y

/-! ### Along a linear functional -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For $`0 < \beta \le 1` and a continuous linear functional {lean}`ℓ`, some element of
$`C_b^{k,\beta}(E)` equals $`|\mathcal{l} x|^{k + \beta}` wherever $`|\mathcal{l} x| < 1`. -/
theorem exists_ckHolderSpace_eq_abs_rpow_comp (k : ℕ) {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (ℓ : E →L[ℝ] ℝ) :
    ∃ f : CkHolderSpace k β E ℝ, ∀ x, |ℓ x| < 1 → f x = |ℓ x| ^ ((k : ℝ) + β) := by
  obtain ⟨g, -, hg⟩ := exists_ckHolderSpace_eqOn_abs_rpow k hβ0 hβ1
  exact ⟨CkHolderSpace.compLinearL ℓ g, fun x hx ↦ by
    rw [CkHolderSpace.compLinearL_apply]
    exact hg _ (abs_lt.1 hx)⟩

/-- For $`0 < \beta \le 1` and $`\alpha \le 1`, some element of $`C_b^{k+1,\beta}(E)` equals
$`|\mathcal{l} x|^{k + 1 + \beta}` wherever $`|\mathcal{l} x| < 1` and, as a function, also lies in
$`C_b^{k,\alpha}(E)`, whatever the order of {lean}`α` and {lean}`β`: the element of
{name}`TauCeti.exists_ckHolderSpace_eq_abs_rpow_comp` has bounded {lean}`k`-th derivative with
bounded derivative, which is therefore {lean}`α`-Hölder. -/
theorem exists_ckHolderSpace_eq_abs_rpow_comp_succ (k : ℕ) {α β : ℝ≥0} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hα1 : α ≤ 1) (ℓ : E →L[ℝ] ℝ) :
    ∃ (f : CkHolderSpace (k + 1) β E ℝ) (g : CkHolderSpace k α E ℝ), ⇑g = ⇑f ∧
      ∀ x, |ℓ x| < 1 → f x = |ℓ x| ^ (((k + 1 : ℕ) : ℝ) + β) := by
  obtain ⟨f, hf⟩ := exists_ckHolderSpace_eq_abs_rpow_comp (k + 1) hβ0 hβ1 ℓ
  refine ⟨f, CkHolderSpace.ofContDiff f (f.contDiff.of_le (by exact_mod_cast k.le_succ))
    (fun i hi ↦ ⟨‖f‖, f.norm_iteratedFDeriv_apply_le (by omega)⟩) ?_,
    CkHolderSpace.coe_ofContDiff _ _ _ _, hf⟩
  exact ⟨_, f.contDiff.holderWith_iteratedFDeriv_of_le (N := ‖f‖₊) le_rfl hα1
    fun i hi x ↦ f.norm_iteratedFDeriv_apply_le hi x⟩

/-- For $`0 < \beta < \alpha` and a nonzero continuous linear functional {lean}`ℓ`, no element of
$`C_b^{k,\alpha}(E)` equals $`|\mathcal{l} x|^{k + \beta}` wherever $`|\mathcal{l} x| < 1`:
restricted to a line on which {lean}`ℓ` is a coordinate, it would give an element of
$`C_b^{k,\alpha}(\mathbb{R})` equal to $`|t|^{k + \beta}` on $`(-1, 1)`. -/
theorem not_exists_ckHolderSpace_eq_abs_rpow_comp (k : ℕ) {α β : ℝ≥0} (hβ0 : 0 < β)
    (hβα : β < α) {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ¬ ∃ f : CkHolderSpace k α E ℝ, ∀ x, |ℓ x| < 1 → f x = |ℓ x| ^ ((k : ℝ) + β) := by
  rintro ⟨f, hf⟩
  -- A continuous linear right inverse `e` of `ℓ`, which is onto `ℝ` since it is nonzero.
  obtain ⟨e, hcomp⟩ := ℓ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2
    (LinearMap.surjective_iff_ne_zero.2 fun h ↦ hℓ (ContinuousLinearMap.coe_injective h)))
  have he : ∀ t, ℓ (e t) = t := fun t ↦ congr($hcomp t)
  refine not_exists_ckHolderSpace_coe_eq_of_eventuallyEq_abs_rpow k hβ0 hβα
    (g := CkHolderSpace.compLinearL e f) ?_ ⟨_, rfl⟩
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 one_pos) one_pos] with t ht
  rw [CkHolderSpace.compLinearL_apply, hf _ (by rw [he]; exact abs_lt.2 ht), he]

end TauCeti
