/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm estimates for cutdowns and compressions in the functional calculus

For a function $`f` that is nonnegative on the quasispectrum of $`a` and $`\varepsilon \ge 0`,
truncating $`f` by $`\max (f \cdot - \varepsilon) 0` moves $`\operatorname{cfc}_n(f, a)` by at most
$`\varepsilon` ({forward}`TauCeti.norm_cfcₙ_sub_cfcₙ_max_sub_zero_le`). In particular, for a
positive element $`a` of a (possibly nonunital) C⋆-algebra, the cutdown
$`(a - \varepsilon)_+ = \operatorname{cfc}_n(t \mapsto \max(t - \varepsilon, 0), a)` lies within
$`\varepsilon` of $`a` ({forward}`TauCeti.norm_sub_cfcₙ_max_sub_zero_le`).

For a positive $`b` and a function $`\mu` with $`\mu 0 = 0`, $`0 \le \mu \le 1` on the quasispectrum
of $`b` and $`\mu = 1` on $`[\eta, \infty)`, the element $`m = \operatorname{cfc}_n(\mu, b)` acts as
a right unit on $`b` up to $`\eta`: $`\|b - b m\| \le \eta`
({forward}`TauCeti.norm_sub_mul_cfcₙ_le`).

For any nonunital continuous functional calculus, compressions are given by the functional calculus:
$`\operatorname{cfc}_n(t \mapsto g(t)\, t\, g(t), a) = \operatorname{cfc}_n(g, a)\, a\, \operatorname{cfc}_n(g, a)`
({forward}`TauCeti.cfcₙ_mul_id_mul`).

For a positive $`x`, $`\varepsilon \ge 0` and a cut-off $`k` with $`|k| \le 1` that vanishes on
$`(-\infty, \varepsilon]` and equals $`1` on $`[2\varepsilon, \infty)`, the element
$`w = c x c - \varepsilon c^2` with $`c = \operatorname{cfc}_n(k, x)` is positive and lies within
$`2\varepsilon` of $`x`, and $`\|c c\| \le 1` ({forward}`TauCeti.cfcₙ_mul_mul_sub_smul_mul_spec`).
-/

public section

namespace TauCeti

section Algebra

variable {R A : Type*} {p : A → Prop} [CommSemiring R] [Nontrivial R] [StarRing R]
  [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [NonUnitalRing A] [StarRing A]
  [TopologicalSpace A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalContinuousFunctionalCalculus R A p]

/-- The compression of {lean}`a` by {lean}`cfcₙ g a` is given by the functional calculus:
{lean}`cfcₙ (fun t ↦ g t * t * g t) a = cfcₙ g a * a * cfcₙ g a`. -/
theorem cfcₙ_mul_id_mul (g : R → R) (a : A)
    (hg : ContinuousOn g (quasispectrum R a) := by cfc_cont_tac)
    (hg0 : g 0 = 0 := by cfc_zero_tac) (ha : p a := by cfc_tac) :
    cfcₙ (fun t ↦ g t * t * g t) a = cfcₙ g a * a * cfcₙ g a := by
  rw [cfcₙ_mul (fun t ↦ g t * t) g a (hf0 := by simp [hg0]), cfcₙ_mul g (fun t ↦ t) a,
    cfcₙ_id' R a]

end Algebra

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Truncating a function $`f \ge 0` by {lean}`max (f · - ε) 0`, for $`\varepsilon \ge 0`, moves
{lean}`cfcₙ f a` by at most {lean}`ε`: {lean}`‖cfcₙ f a - cfcₙ (fun t ↦ max (f t - ε) 0) a‖ ≤ ε`. -/
theorem norm_cfcₙ_sub_cfcₙ_max_sub_zero_le {a : A} {f : ℝ → ℝ}
    (hfnn : ∀ t ∈ quasispectrum ℝ a, 0 ≤ f t) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ContinuousOn f (quasispectrum ℝ a) := by cfc_cont_tac)
    (hf0 : f 0 = 0 := by cfc_zero_tac) :
    ‖cfcₙ f a - cfcₙ (fun t ↦ max (f t - ε) 0) a‖ ≤ ε := by
  rw [← cfcₙ_sub f (fun t ↦ max (f t - ε) 0) a
    (hg0 := show max (f 0 - ε) 0 = 0 from max_eq_right (by linarith))]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have h1 := le_max_left (f t - ε) 0
  have h2 : max (f t - ε) 0 ≤ f t := max_le (by linarith) (hfnn t ht)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

variable [PartialOrder A] [StarOrderedRing A]

/-- For positive {lean}`a` and $`\varepsilon \ge 0`, the cutdown
$`(a - \varepsilon)_+ = \operatorname{cfc}_n(t \mapsto \max(t - \varepsilon, 0), a)` lies within
{lean}`ε` of {lean}`a`. -/
theorem norm_sub_cfcₙ_max_sub_zero_le {a : A} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖a - cfcₙ (fun t : ℝ ↦ max (t - ε) 0) a‖ ≤ ε := by
  simpa only [cfcₙ_id' ℝ a] using norm_cfcₙ_sub_cfcₙ_max_sub_zero_le (f := fun t ↦ t)
    (fun t ht ↦ NonnegSpectrumClass.nonneg_of_mem_quasispectrum ha ht) hε

/-- Let {lean}`b` be positive and let {lean}`μ` satisfy {lean}`μ 0 = 0`, be continuous with
$`0 \le \mu \le 1` on the quasispectrum of {lean}`b`, and equal $`1` on the part of the
quasispectrum in $`[\eta, \infty)`, where $`\eta \ge 0`. Then $`m = \operatorname{cfc}_n(\mu, b)` is
a right unit for {lean}`b` up to {lean}`η`: $`\|b - b m\| \le \eta`. -/
theorem norm_sub_mul_cfcₙ_le {b : A} (hb : 0 ≤ b) {μ : ℝ → ℝ}
    (hμc : ContinuousOn μ (quasispectrum ℝ b)) (hμ0 : μ 0 = 0)
    (hμnn : ∀ t ∈ quasispectrum ℝ b, 0 ≤ μ t) (hμ1 : ∀ t ∈ quasispectrum ℝ b, μ t ≤ 1) {η : ℝ}
    (hη : 0 ≤ η) (hμη : ∀ t ∈ quasispectrum ℝ b, η ≤ t → μ t = 1) :
    ‖b - b * cfcₙ μ b‖ ≤ η := by
  have he : b - b * cfcₙ μ b = cfcₙ (fun t ↦ t - t * μ t) b := by
    rw [cfcₙ_sub (fun t ↦ t) (fun t ↦ t * μ t) b, cfcₙ_mul (fun t ↦ t) μ b, cfcₙ_id' ℝ b]
  rw [he]
  refine norm_cfcₙ_le fun t ht ↦ ?_
  have ht0 := NonnegSpectrumClass.nonneg_of_mem_quasispectrum hb ht
  rw [show t - t * μ t = t * (1 - μ t) by ring,
    Real.norm_of_nonneg (mul_nonneg ht0 (sub_nonneg.mpr (hμ1 t ht)))]
  rcases le_or_gt η t with htη | htη
  · rw [hμη t ht htη, sub_self, mul_zero]
    exact hη
  · nlinarith [hμnn t ht]

/-- Pointwise estimates behind {forward}`TauCeti.cfcₙ_mul_mul_sub_smul_mul_spec`: for $`t \ge 0`,
$`\varepsilon \ge 0` and $`|K| \le 1` with $`K = 0` if $`t \le \varepsilon` and $`K = 1` if
$`2\varepsilon \le t`, the value $`K^2 (t - \varepsilon)` is nonnegative and lies between
$`t - 2\varepsilon` and {lean}`t`. -/
private theorem sq_mul_sub_bounds {t ε K : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) (hK : |K| ≤ 1)
    (hKε : t ≤ ε → K = 0) (hK2ε : 2 * ε ≤ t → K = 1) :
    0 ≤ K ^ 2 * (t - ε) ∧ t - 2 * ε ≤ K ^ 2 * (t - ε) ∧ K ^ 2 * (t - ε) ≤ t := by
  have hK2 : K ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one K).2 hK
  rcases le_total t ε with htε | htε
  · rw [hKε htε]
    refine ⟨by simp, by nlinarith, by simpa using ht⟩
  · refine ⟨mul_nonneg (sq_nonneg K) (sub_nonneg.2 htε), ?_,
      by nlinarith [mul_le_of_le_one_left (sub_nonneg.2 htε) hK2]⟩
    rcases le_total t (2 * ε) with ht2 | ht2
    · nlinarith [sq_nonneg K]
    · rw [hK2ε ht2]
      linarith

/-- Let {lean}`x` be positive and $`\varepsilon \ge 0`, and let {lean}`k` be continuous on the
quasispectrum of {lean}`x` with $`|k| \le 1` there, vanishing on its part in
$`(-\infty, \varepsilon]` and equal to $`1` on its part in $`[2\varepsilon, \infty)`. Then for
$`c = \operatorname{cfc}_n(k, x)`, the element $`c x c - \varepsilon c^2` is positive and lies
within $`2\varepsilon` of {lean}`x`, and $`\|c c\| \le 1`. -/
theorem cfcₙ_mul_mul_sub_smul_mul_spec {x : A} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 ≤ ε) {k : ℝ → ℝ}
    (hkc : ContinuousOn k (quasispectrum ℝ x)) (hk1 : ∀ t ∈ quasispectrum ℝ x, |k t| ≤ 1)
    (hkε : ∀ t ∈ quasispectrum ℝ x, t ≤ ε → k t = 0)
    (hk2ε : ∀ t ∈ quasispectrum ℝ x, 2 * ε ≤ t → k t = 1) :
    0 ≤ cfcₙ k x * x * cfcₙ k x - ε • (cfcₙ k x * cfcₙ k x) ∧
      ‖cfcₙ k x * x * cfcₙ k x - ε • (cfcₙ k x * cfcₙ k x) - x‖ ≤ 2 * ε ∧
      ‖cfcₙ k x * cfcₙ k x‖ ≤ 1 := by
  have hk0 : k 0 = 0 := hkε 0 (quasispectrum.zero_mem ℝ x) hε
  have hσ : ∀ t ∈ quasispectrum ℝ x, 0 ≤ t :=
    fun t ht ↦ NonnegSpectrumClass.nonneg_of_mem_quasispectrum hx ht
  have hb : ∀ t ∈ quasispectrum ℝ x, 0 ≤ k t ^ 2 * (t - ε) ∧ t - 2 * ε ≤ k t ^ 2 * (t - ε) ∧
      k t ^ 2 * (t - ε) ≤ t := fun t ht ↦
    sq_mul_sub_bounds (hσ t ht) hε (hk1 t ht) (hkε t ht) (hk2ε t ht)
  have hkk : cfcₙ (fun t ↦ k t * k t) x = cfcₙ k x * cfcₙ k x :=
    cfcₙ_mul k k x (hf0 := hk0) (hg0 := hk0)
  have hw : cfcₙ k x * x * cfcₙ k x - ε • (cfcₙ k x * cfcₙ k x) =
      cfcₙ (fun t ↦ k t ^ 2 * (t - ε)) x := by
    rw [← cfcₙ_mul_id_mul k x, ← hkk, ← cfcₙ_const_mul ε (fun t ↦ k t * k t) x,
      ← cfcₙ_sub (fun t ↦ k t * t * k t) (fun t ↦ ε * (k t * k t)) x]
    congr 1
    ext t
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hw]
    exact cfcₙ_nonneg fun t ht ↦ (hb t ht).1
  · have hsub : cfcₙ (fun t ↦ k t ^ 2 * (t - ε)) x - x =
        cfcₙ (fun t ↦ k t ^ 2 * (t - ε) - t) x := by
      rw [cfcₙ_sub _ (fun t ↦ t) x, cfcₙ_id' ℝ x]
    rw [hw, hsub]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    obtain ⟨-, h₁, h₂⟩ := hb t ht
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [← hkk]
    refine norm_cfcₙ_le fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (k t), hk1 t ht]

end TauCeti
