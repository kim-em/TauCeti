/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sectorial asymptotic expansions and flat exponentials

Sectors at $`z = 0` are written in the logarithmic coordinate $`\zeta` with $`z = \exp \zeta`, so
that $`z \to 0` is $`re \zeta \to -\infty`, directions are real numbers, and $`z^n` is
$`\exp(n(\zeta))`. The germ at $`0` of the closed sector $`a \le \arg z \le b` is the filter
{forward_lean (ns := TauCeti.HasSectorialExpansion)}`logSubsectorFilter a b` of
$`re \zeta \to -\infty` with $`a \le im \zeta \le b`; it is {lean}`(⊥ : Filter ℂ)` exactly when
$`b < a`.

A family $`f(\cdot, u)`, $`u \in U`, has the asymptotic expansion $`\sum c_n(u) z^n` on the open
sector $`a < \arg z < b`, uniformly in $`u \in U` ({forward}`TauCeti.HasSectorialExpansion`), when
on every closed proper subsector $`a < a' \le \arg z \le b' < b` the remainder after $`N` terms is
$`O(|z|^N)` with one constant for all $`u \in U` (Loday-Richaud, Definition 1.1.1).

## Main results

* {forward}`TauCeti.hasBasis_logSubsectorFilter`, {forward}`TauCeti.mem_logSubsectorFilter_iff`,
  {forward}`TauCeti.logSubsectorFilter_eq_bot_iff`, {forward}`TauCeti.logSubsectorFilter_neBot`,
  {forward}`TauCeti.logSubsectorFilter_mono`, {forward}`TauCeti.tendsto_re_logSubsectorFilter` and
  {forward}`TauCeti.tendsto_ofReal_add_mul_I_logSubsectorFilter`: the filter of a closed subsector;
* {forward}`TauCeti.HasSectorialExpansion.mono`: a sectorial expansion restricts to smaller sectors
  and parameter sets;
* {forward}`TauCeti.hasSectorialExpansion_singleton_iff`: at a single parameter $`u`, a sectorial
  expansion is {name}`Asymptotics.HasAsymptoticExpansion` in the scale $`\exp(n(\zeta))` along every
  closed proper subsector;
* {forward}`TauCeti.isFlat_cexp_iff`: for $`r > 0`, $`\exp (a z^{-r}) z^{\mu}` is $`O(|z|^N)` for
  every $`N` on the closed arc $`\varphi_1 \le \arg z \le \varphi_2` exactly when
  $`\operatorname{re}(a \exp(-i r \varphi)) < 0` for every $`\varphi` in the arc (for an empty arc,
  $`\varphi_2 < \varphi_1`, both sides hold).

## References

* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II: Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016. Definition 1.1.1, p. 2,
  and p. 103.
-/

public section

open Filter Set Complex Asymptotics
open scoped Topology

namespace TauCeti

/-- The germ at $`z = 0` of the closed sector $`a \le \arg z \le b`, in the logarithmic coordinate
$`z = \exp \zeta`: the filter of $`re \zeta \to -\infty` with $`a \le im \zeta \le b`. It is
{lean}`(⊥ : Filter ℂ)` when $`b < a`. -/
def logSubsectorFilter (a b : ℝ) : Filter ℂ :=
  comap re atBot ⊓ 𝓟 {ζ | ζ.im ∈ Icc a b}

/-- The defining formula of {name}`TauCeti.logSubsectorFilter`. -/
theorem logSubsectorFilter_def (a b : ℝ) :
    logSubsectorFilter a b = comap re atBot ⊓ 𝓟 {ζ | ζ.im ∈ Icc a b} := (rfl)

/-- The sets $`\{\zeta \mid \operatorname{re} \zeta \le X,\ a \le \operatorname{im} \zeta \le b\}`
form a basis of {lean}`logSubsectorFilter a b`. -/
theorem hasBasis_logSubsectorFilter (a b : ℝ) :
    (logSubsectorFilter a b).HasBasis (fun _ : ℝ ↦ True)
      fun X ↦ {ζ | ζ.re ≤ X ∧ ζ.im ∈ Icc a b} := by
  rw [logSubsectorFilter_def]
  convert (atBot_basis.comap re).inf_principal {ζ : ℂ | ζ.im ∈ Icc a b} using 1
  ext X ζ
  simp

/-- A set belongs to {lean}`logSubsectorFilter a b` exactly when it contains every $`\zeta` with
$`a \le im \zeta \le b` and $`re \zeta` small enough. -/
theorem mem_logSubsectorFilter_iff {a b : ℝ} {s : Set ℂ} :
    s ∈ logSubsectorFilter a b ↔ ∃ X : ℝ, ∀ ζ : ℂ, ζ.re ≤ X → ζ.im ∈ Icc a b → ζ ∈ s := by
  simp [(hasBasis_logSubsectorFilter a b).mem_iff, subset_def]

/-- Along {lean}`logSubsectorFilter a b`, $`re \zeta \to -\infty`. -/
theorem tendsto_re_logSubsectorFilter (a b : ℝ) :
    Tendsto re (logSubsectorFilter a b) atBot :=
  tendsto_comap.mono_left inf_le_left

/-- For a direction $`\varphi \in [a, b]`, the ray $`x + i \varphi`, $`x \to -\infty`, tends to
{lean}`logSubsectorFilter a b`.
-/
theorem tendsto_ofReal_add_mul_I_logSubsectorFilter {a b φ : ℝ} (hφ : φ ∈ Icc a b) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) + φ * I) atBot (logSubsectorFilter a b) :=
  (hasBasis_logSubsectorFilter a b).tendsto_right_iff.2 fun X _ ↦
    (eventually_le_atBot X).mono fun x hx ↦ by simpa using ⟨hx, hφ⟩

/-- The filter of a nonempty closed arc is not {lean}`(⊥ : Filter ℂ)`. -/
theorem logSubsectorFilter_neBot {a b : ℝ} (h : a ≤ b) : (logSubsectorFilter a b).NeBot :=
  (tendsto_ofReal_add_mul_I_logSubsectorFilter (left_mem_Icc.2 h)).neBot

/-- {lean}`logSubsectorFilter a b` is {lean}`(⊥ : Filter ℂ)` exactly when the arc $`[a, b]` is
empty. -/
@[simp]
theorem logSubsectorFilter_eq_bot_iff {a b : ℝ} : logSubsectorFilter a b = ⊥ ↔ b < a :=
  ⟨fun h ↦ not_le.1 fun hab ↦ (logSubsectorFilter_neBot hab).ne h, fun h ↦ by
    simp [logSubsectorFilter_def, Icc_eq_empty_of_lt h]⟩

/-- The filter of a closed subsector is monotone in the arc: a smaller arc
$`[a', b'] \subseteq [a, b]` has a smaller filter. -/
theorem logSubsectorFilter_mono {a a' b b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    logSubsectorFilter a' b' ≤ logSubsectorFilter a b :=
  inf_le_inf_left _ (principal_mono.2 fun _ h ↦ Icc_subset_Icc ha hb h)

variable {P E : Type*}

/-- The family $`f(\cdot, u)`, $`u \in U`, has the asymptotic expansion $`\sum c_n(u) z^n` on the
open sector $`a < \arg z < b`, uniformly in $`u \in U`, in the logarithmic coordinate
$`z = \exp \zeta`: on every closed proper subsector $`a < a' \le \arg z \le b' < b`, the remainder
after $`N` terms is $`O(|z|^N)`, with one constant for all $`u \in U`. -/
def HasSectorialExpansion [SeminormedAddCommGroup E] [Module ℂ E] (a b : ℝ) (U : Set P)
    (c : ℕ → P → E) (f : ℂ → P → E) : Prop :=
  ∀ a' b', a < a' → b' < b → ∀ N : ℕ,
    (fun p : ℂ × P ↦ f p.1 p.2 - ∑ n ∈ Finset.range N, cexp (n * p.1) • c n p.2)
      =O[logSubsectorFilter a' b' ×ˢ 𝓟 U] fun p ↦ cexp (N * p.1)

/-- The defining property of {name}`TauCeti.HasSectorialExpansion`. -/
theorem hasSectorialExpansion_iff [SeminormedAddCommGroup E] [Module ℂ E] {a b : ℝ} {U : Set P}
    {c : ℕ → P → E} {f : ℂ → P → E} :
    HasSectorialExpansion a b U c f ↔ ∀ a' b', a < a' → b' < b → ∀ N : ℕ,
      (fun p : ℂ × P ↦ f p.1 p.2 - ∑ n ∈ Finset.range N, cexp (n * p.1) • c n p.2)
        =O[logSubsectorFilter a' b' ×ˢ 𝓟 U] fun p ↦ cexp (N * p.1) := Iff.rfl

/-- A sectorial expansion on the open sector $`a < \arg z < b`, uniformly in $`u \in U`, restricts
to every smaller open sector $`a_1 < \arg z < b_1` with $`a \le a_1`, $`b_1 \le b`, and to every
smaller parameter set $`V \subseteq U`. -/
theorem HasSectorialExpansion.mono [SeminormedAddCommGroup E] [Module ℂ E] {a a₁ b b₁ : ℝ}
    {U V : Set P} {c : ℕ → P → E} {f : ℂ → P → E} (h : HasSectorialExpansion a b U c f)
    (ha : a ≤ a₁) (hb : b₁ ≤ b) (hV : V ⊆ U) : HasSectorialExpansion a₁ b₁ V c f :=
  fun a' b' ha' hb' N ↦ (h a' b' (ha.trans_lt ha') (hb'.trans_le hb) N).mono
    (prod_mono le_rfl (principal_mono.2 hV))

/-- At a single parameter {lean}`u`, the sectorial expansion is the asymptotic expansion
{name}`Asymptotics.HasAsymptoticExpansion` in the scale $`\exp(n(\zeta))` along every closed proper
subsector. -/
theorem hasSectorialExpansion_singleton_iff [NormedAddCommGroup E] [NormedSpace ℂ E] (a b : ℝ)
    (u : P) (c : ℕ → P → E) (f : ℂ → P → E) :
    HasSectorialExpansion a b {u} c f ↔ ∀ a' b', a < a' → b' < b →
      HasAsymptoticExpansion (logSubsectorFilter a' b') (fun n ζ ↦ cexp (n * ζ))
        (fun n ↦ c n u) fun ζ ↦ f ζ u := by
  simp only [hasSectorialExpansion_iff, hasAsymptoticExpansion_iff, principal_singleton, prod_pure,
    isBigO_map, Function.comp_def]

/-- The modulus of $`\exp(a \exp(-r \zeta) + \mu \zeta)`, with the real and imaginary parts of
{lean}`ζ` separated. -/
private lemma norm_cexp_mul_cexp_add (r : ℝ) (a μ ζ : ℂ) :
    ‖cexp (a * cexp (-(r * ζ)) + μ * ζ)‖ =
      Real.exp (Real.exp (-(r * ζ.re)) * (a * cexp (-(r * ζ.im * I))).re +
        (μ.re * ζ.re - μ.im * ζ.im)) := by
  -- `exp (-r ζ)` is the positive real `exp (-r re ζ)` times the unimodular `exp (-i r im ζ)`
  have h : a * cexp (-(r * ζ)) = (Real.exp (-(r * ζ.re)) : ℂ) * (a * cexp (-(r * ζ.im * I))) := by
    rw [mul_left_comm, ofReal_exp, ← exp_add]
    congr 2
    conv_lhs => rw [← re_add_im ζ]
    push_cast
    ring
  rw [norm_exp, add_re, h, re_ofReal_mul, mul_re μ ζ]

/-- Necessity in {forward}`TauCeti.isFlat_cexp_iff`: if $`\exp(a \exp(-r \zeta) + \mu \zeta)` is
$`O(\exp(N(\zeta)))` for every $`N` along the closed arc $`[\varphi_1, \varphi_2]`, then
$`\operatorname{re}(a \exp(-i r \varphi)) < 0` on the arc; along a ray where it is $`\ge 0`, the
modulus is at least $`|\exp (\mu \zeta)|`. -/
private lemma re_neg_of_isFlat_cexp {r : ℝ} {a μ : ℂ} {φ₁ φ₂ : ℝ}
    (hflat : ∀ N : ℕ, (fun ζ ↦ cexp (a * cexp (-(r * ζ)) + μ * ζ))
      =O[logSubsectorFilter φ₁ φ₂] fun ζ ↦ cexp (N * ζ))
    {φ : ℝ} (hφ : φ ∈ Icc φ₁ φ₂) : (a * cexp (-(r * φ * I))).re < 0 := by
  by_contra hneg
  obtain ⟨N, hN⟩ := exists_nat_gt μ.re
  obtain ⟨C, hC⟩ :=
    ((hflat N).comp_tendsto (tendsto_ofReal_add_mul_I_logSubsectorFilter hφ)).bound
  have hlim : Tendsto (fun x : ℝ ↦ (μ.re - N) * x - μ.im * φ) atBot atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atBot_of_neg (by linarith))
  obtain ⟨x, hx1, hx2⟩ :=
    (hC.and (hlim.eventually (Real.tendsto_exp_atTop.eventually_gt_atTop C))).exists
  have hre : ((x : ℂ) + φ * I).re = x := by simp
  have him : ((x : ℂ) + φ * I).im = φ := by simp
  have hNre : ((N : ℂ) * ((x : ℂ) + φ * I)).re = N * x := by simp
  simp only [Function.comp_apply] at hx1
  rw [norm_cexp_mul_cexp_add, norm_exp, hre, him, hNre] at hx1
  have h1 : C * Real.exp (N * x) < Real.exp (μ.re * x - μ.im * φ) := by
    calc C * Real.exp (N * x) < Real.exp ((μ.re - N) * x - μ.im * φ) * Real.exp (N * x) :=
          mul_lt_mul_of_pos_right hx2 (Real.exp_pos _)
      _ = Real.exp (μ.re * x - μ.im * φ) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (μ.re * x - μ.im * φ) ≤ Real.exp (Real.exp (-(r * x)) *
      (a * cexp (-(r * φ * I))).re + (μ.re * x - μ.im * φ)) :=
    Real.exp_le_exp.2 (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (not_lt.1 hneg)))
  linarith

/-- Sufficiency in {forward}`TauCeti.isFlat_cexp_iff`: if
$`\operatorname{re}(a \exp(-i r \varphi)) \le -c < 0` on the arc $`[\varphi_1, \varphi_2]` and
$`r > 0`, then $`\exp(a \exp(-r \zeta) + \mu \zeta)` is $`O(\exp(N(\zeta)))` along the arc, since
$`\exp(-c \exp(-r x))` decays faster than every $`\exp(N(x))` as $`x \to -\infty`. -/
private lemma isBigO_cexp_of_re_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {a μ : ℂ} {φ₁ φ₂ : ℝ}
    (hh : ∀ φ ∈ Icc φ₁ φ₂, (a * cexp (-(r * φ * I))).re ≤ -c) (N : ℕ) :
    (fun ζ ↦ cexp (a * cexp (-(r * ζ)) + μ * ζ)) =O[logSubsectorFilter φ₁ φ₂]
      fun ζ ↦ cexp (N * ζ) := by
  set k := |μ.re - N|
  have hcr : 0 < c * r ^ 2 := mul_pos hc (pow_pos hr 2)
  refine IsBigO.of_bound (Real.exp (|μ.im| * max |φ₁| |φ₂|))
    (mem_logSubsectorFilter_iff.2 ⟨-(2 * k / (c * r ^ 2)), fun ζ hre him ↦ ?_⟩)
  rw [mem_ofPred_eq]
  have hNre : ((N : ℂ) * ζ).re = N * ζ.re := by simp
  rw [norm_cexp_mul_cexp_add, norm_exp, ← Real.exp_add, hNre]
  refine Real.exp_le_exp.2 ?_
  have hx : 0 ≤ -ζ.re := by
    have : 0 ≤ 2 * k / (c * r ^ 2) := div_nonneg (by positivity) hcr.le
    linarith
  have hk : 2 * k ≤ c * r ^ 2 * -ζ.re := by
    have := (div_le_iff₀ hcr).1 (le_neg.1 hre)
    linarith
  have he : (r * -ζ.re) ^ 2 / 2 ≤ Real.exp (-(r * ζ.re)) := by
    have := Real.quadratic_le_exp_of_nonneg (mul_nonneg hr.le hx)
    rw [mul_neg] at this
    nlinarith [mul_nonneg hr.le hx]
  have hy : -(μ.im * ζ.im) ≤ |μ.im| * max |φ₁| |φ₂| := by
    rw [← neg_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs him.1 him.2) (abs_nonneg _)
  have hμ : (μ.re - N) * ζ.re ≤ k * -ζ.re := by
    nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (μ.re - N)) hx]
  nlinarith [mul_le_mul_of_nonneg_left he hc.le, mul_le_mul_of_nonneg_right hk hx,
    mul_le_mul_of_nonneg_left (hh _ him) (Real.exp_pos (-(r * ζ.re))).le]

/-- *Flat exponentials.* For $`r > 0`, $`\exp (a z^{-r}) z^{\mu}`, written
$`\exp(a \exp(-r \zeta) + \mu \zeta)` in the coordinate $`z = \exp \zeta`, is $`O(|z|^N)` for every
$`N` on the closed arc $`\varphi_1 \le \arg z \le \varphi_2` exactly when
$`\operatorname{re}(a \exp(-i r \varphi)) < 0` for every direction $`\varphi` of the arc. For
$`\varphi_2 < \varphi_1` the arc is empty and both sides hold.
-/
theorem isFlat_cexp_iff {r : ℝ} (hr : 0 < r) (a μ : ℂ) (φ₁ φ₂ : ℝ) :
    (∀ N : ℕ, (fun ζ ↦ cexp (a * cexp (-(r * ζ)) + μ * ζ)) =O[logSubsectorFilter φ₁ φ₂]
      fun ζ ↦ cexp (N * ζ)) ↔
      ∀ φ ∈ Icc φ₁ φ₂, (a * cexp (-(r * φ * I))).re < 0 := by
  refine ⟨fun hflat _ hφ ↦ re_neg_of_isFlat_cexp hflat hφ, fun hneg N ↦ ?_⟩
  rcases lt_or_ge φ₂ φ₁ with hlt | hle
  · rw [logSubsectorFilter_eq_bot_iff.2 hlt]
    exact isBigO_bot _ _
  have hcont : Continuous fun φ : ℝ ↦ (a * cexp (-(r * φ * I))).re := by fun_prop
  obtain ⟨φm, hφm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hle) hcont.continuousOn
  refine isBigO_cexp_of_re_le hr (neg_pos.2 (hneg φm hφm)) (fun φ hφ ↦ ?_) N
  rw [neg_neg]
  exact isMaxOn_iff.1 hmax φ hφ

end TauCeti
