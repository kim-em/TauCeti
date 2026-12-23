/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Gevrey asymptotics on sectors, flatness and optimal truncation

For $`0 < \rho`, a sector $`\{x \mid \alpha < \arg x < \beta,\ 0 < |x| < \rho\}` at the singular
point $`x = 0`, of any opening, also wider than $`2\pi`, is described in the logarithmic coordinate
$`x = \exp \zeta` as the half-strip
$`\operatorname{logSector}(\alpha, \beta, \rho) = \{\zeta \mid \operatorname{Re} \zeta < \log \rho,\ \alpha < \operatorname{Im} \zeta < \beta\}`
(the definition uses {forward_lean}`Real.log ρ` for every $`\rho`, so for $`\rho \le 0` it is a
half-strip that corresponds to no such sector); the term $`a_n x^n` of a series becomes
$`\operatorname{cexp}(n \cdot \zeta) \cdot a(n)` and $`|x| = \exp (\operatorname{Re} \zeta)`. A
proper subsector is $`\alpha < \alpha' \le \operatorname{Im} \zeta \le \beta' < \beta`,
$`\operatorname{Re} \zeta \le \log \rho'` with $`0 < \rho' < \rho`.

A function $`f` is Gevrey asymptotic of order $`s` to $`\sum a_n x^n` on the sector
({forward}`TauCeti.IsGevreyAsymp` applied to s, a, f, α, β, ρ) when it is holomorphic there and on
every proper subsector the remainder after $`N` terms is at most $`C A^N (N!)^s |x|^N` for all $`N`;
it is exponentially flat of order $`k` ({forward}`TauCeti.IsExpFlat` applied to k, f, α, β, ρ) when
on every proper subsector $`\|f x\| \le K \exp(-A/|x|^k)` with $`A > 0`.

For $`s > 0`, the functions Gevrey asymptotic of order $`s` to the zero series are exactly the
holomorphic functions exponentially flat of order $`1/s`
({forward (full := TauCeti.isGevreyAsymp_zero_iff)}`isGevreyAsymp_zero_iff`), and truncating a
Gevrey asymptotic series after $`\lfloor(B |x|)^{-1/s}\rfloor` terms leaves a remainder at most
$`C \exp(-(B |x|)^{-1/s})`
({forward (full := TauCeti.IsGevreyAsymp.optimal_truncation)}`IsGevreyAsymp.optimal_truncation`; for
$`s \le 0` the number of terms is bounded on a proper subsector and the statement holds trivially).
Both rest on two real estimates from {module}`TauCeti.Analysis.SpecialFunctions.Exp.Bounds`: for
$`N^s e A r \le 1`, as for $`N = \lfloor(e A r)^{-1/s}\rfloor`, $`A^N (N!)^s r^N \le e^{-N}`
({name}`TauCeti.pow_mul_factorial_rpow_mul_pow_le_exp`), and
$`\exp(-A u) \le (N!)^s (s/A)^{sN} u^{-sN}` ({name}`TauCeti.exp_neg_mul_le_factorial_rpow_mul`).

## Main definitions

* {forward_lean}`TauCeti.logSector α β ρ`: the sector in logarithmic coordinates.
* {forward}`TauCeti.IsGevreyAsymp` applied to s, a, f, α, β, ρ: $`f` is Gevrey asymptotic of order
  $`s` to $`a` on the sector.
* {forward}`TauCeti.IsExpFlat` applied to k, f, α, β, ρ: $`f` is exponentially flat of order $`k` on
  the sector.

## Main results

* {forward}`TauCeti.isGevreyAsymp_zero_iff`: Gevrey asymptotic to $`0` of order $`s` is holomorphic
  and exponentially flat of order $`1/s`.
* {forward}`TauCeti.IsGevreyAsymp.optimal_truncation`: optimal truncation.
* {forward}`TauCeti.IsGevreyAsymp.sub`: the difference of two Gevrey asymptotic functions.
* {forward}`TauCeti.isOpen_logSector`, {forward}`TauCeti.convex_logSector`,
  {forward}`DifferentiableOn.eqOn_zero_logSector`: the half-strip
  {forward (full := TauCeti.logSector)}`logSector` in the coordinate $`\zeta` is open and convex. A
  holomorphic function on it that vanishes near $`x = 0` on one ray vanishes throughout the
  half-strip.
* {forward}`TauCeti.isGevreyAsymp_iff`, {forward}`TauCeti.isExpFlat_iff`: the defining conditions,
  with the accessors {forward}`TauCeti.IsGevreyAsymp.differentiableOn` and
  {forward}`TauCeti.IsGevreyAsymp.exists_bound`.

## References

* M. Loday-Richaud, _Divergent Series, Summability and Resurgence II_, Lecture Notes in
  Mathematics 2154, Springer, 2016, Definitions 1.2.7 and 1.2.15, (1.13), and Proposition 1.2.17,
  pp. 16–21.
-/

public section

noncomputable section

open Set Complex
open scoped Nat

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The half-strip $`\operatorname{Re} \zeta < \log \rho`,
$`\alpha < \operatorname{Im} \zeta < \beta`. For $`0 < \rho` it is the sector
$`\{x \mid \alpha < \arg x < \beta,\ 0 < |x| < \rho\}` of the Riemann surface of the logarithm, in
the coordinate $`x = \exp \zeta`; the definition uses {lean}`Real.log ρ` for every {lean}`ρ`, so for
$`\rho \le 0` (where {lean}`Real.log ρ` is {lean}`Real.log |ρ|`) it corresponds to no such sector.
-/
def logSector (α β ρ : ℝ) : Set ℂ :=
  {ζ | ζ.re < Real.log ρ ∧ ζ.im ∈ Ioo α β}

/-- Membership in {lean}`logSector α β ρ`. -/
@[simp]
theorem mem_logSector {α β ρ : ℝ} {ζ : ℂ} :
    ζ ∈ logSector α β ρ ↔ ζ.re < Real.log ρ ∧ ζ.im ∈ Ioo α β := Iff.rfl

/-- A sector with $`\beta \le \alpha` is empty. -/
theorem logSector_eq_empty {α β ρ : ℝ} (h : β ≤ α) : logSector α β ρ = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hζ ↦ (hζ.2.1.trans hζ.2.2).not_ge h

/-- A sector is open. -/
theorem isOpen_logSector {α β ρ : ℝ} : IsOpen (logSector α β ρ) :=
  (isOpen_lt continuous_re continuous_const).inter (isOpen_Ioo.preimage continuous_im)

/-- A sector is convex in the logarithmic coordinate. -/
theorem convex_logSector {α β ρ : ℝ} : Convex ℝ (logSector α β ρ) :=
  (convex_halfSpace_re_lt _).inter ((convex_Ioo α β).is_linear_preimage imLm.isLinear)

/-- *Identity theorem on a sector.* A holomorphic function on {lean}`logSector α β ρ` that vanishes
near $`x = 0` on one ray {lean}`arg x = c`, $`\alpha < c < \beta`, vanishes on the sector. -/
theorem _root_.DifferentiableOn.eqOn_zero_logSector {f : ℂ → E} {α β ρ c T : ℝ}
    (hf : DifferentiableOn ℂ f (logSector α β ρ)) (hc : c ∈ Ioo α β)
    (h : ∀ t : ℝ, t < T → f (t + c * I) = 0) : EqOn f 0 (logSector α β ρ) := by
  -- Translate the ray to the real axis.
  let τ : ℂ → ℂ := fun ζ ↦ ζ + c * I
  have hτ : Continuous τ := by fun_prop
  have hconv : Convex ℝ (τ ⁻¹' logSector α β ρ) := convex_logSector.translate_preimage_left _
  obtain ⟨t₀, ht₀⟩ := exists_lt (min T (Real.log ρ))
  have hzero := (hf.comp (by fun_prop) (mapsTo_preimage τ _)).eqOn_of_frequently_ofReal_eq
    (g := 0) (differentiableOn_const 0) (isOpen_logSector.preimage hτ) hconv.isPreconnected
    (t₀ := t₀) (by simpa [τ] using And.intro (ht₀.trans_le (min_le_right _ _)) hc)
    (eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds (ht₀.trans_le (min_le_left _ _))).mono h)).frequently
  intro ζ hζ
  simpa [τ] using hzero (x := ζ - c * I) (by simpa [τ] using hζ)

/-- {lean}`f` is holomorphic on {lean}`logSector α β ρ` and Gevrey asymptotic of order {lean}`s` to
$`\sum a_n x^n` on it: on every proper subsector the remainder after $`N` terms is at most
$`C A^N (N!)^s |x|^N` (Loday-Richaud, Definition 1.2.7, (1.13)). -/
def IsGevreyAsymp (s : ℝ) (a : ℕ → E) (f : ℂ → E) (α β ρ : ℝ) : Prop :=
  DifferentiableOn ℂ f (logSector α β ρ) ∧
    ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
      ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
        ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤
          C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re)

/-- {lean}`f` is exponentially flat of order {lean}`k` on {lean}`logSector α β ρ`: on every proper
subsector, $`\|f x\| \le K \exp(-A/|x|^k)` with $`A > 0` (Loday-Richaud, Definition 1.2.15). -/
def IsExpFlat (k : ℝ) (f : ℂ → E) (α β ρ : ℝ) : Prop :=
  ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
    ∃ K A : ℝ, 0 < A ∧ ∀ ζ : ℂ, ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖f ζ‖ ≤ K * Real.exp (-A * Real.exp (-k * ζ.re))

/-- Unfolding lemma for {name}`IsGevreyAsymp`. -/
theorem isGevreyAsymp_iff {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ} :
    IsGevreyAsymp s a f α β ρ ↔ DifferentiableOn ℂ f (logSector α β ρ) ∧
      ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
        ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
          ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤
            C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re) :=
  Iff.rfl

/-- A function Gevrey asymptotic on {lean}`logSector α β ρ` is holomorphic there. -/
theorem IsGevreyAsymp.differentiableOn {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ}
    (h : IsGevreyAsymp s a f α β ρ) : DifferentiableOn ℂ f (logSector α β ρ) :=
  h.1

/-- The Gevrey bound of a Gevrey asymptotic function on a proper subsector. -/
theorem IsGevreyAsymp.exists_bound {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ}
    (h : IsGevreyAsymp s a f α β ρ) {α' β' ρ' : ℝ} (hα : α < α') (hβ : β' < β) (hρ' : 0 < ρ')
    (hρ : ρ' < ρ) :
    ∃ C A : ℝ, ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤
        C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re) :=
  h.2 α' β' ρ' hα hβ hρ' hρ

omit [NormedSpace ℂ E] in
/-- Unfolding lemma for {name}`IsExpFlat`. -/
theorem isExpFlat_iff {k : ℝ} {f : ℂ → E} {α β ρ : ℝ} :
    IsExpFlat k f α β ρ ↔ ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
      ∃ K A : ℝ, 0 < A ∧ ∀ ζ : ℂ, ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
        ‖f ζ‖ ≤ K * Real.exp (-A * Real.exp (-k * ζ.re)) :=
  Iff.rfl

/-- The Gevrey bound of {name}`IsGevreyAsymp.exists_bound` with $`0 \le C`, $`1 \le A` and $`|x|^N`
written as $`(\exp (\operatorname{Re} \zeta))^N`. -/
theorem IsGevreyAsymp.exists_bound_nonneg {s : ℝ} {a : ℕ → E} {f : ℂ → E} {α β ρ : ℝ}
    (h : IsGevreyAsymp s a f α β ρ) {α' β' ρ' : ℝ} (hα : α < α') (hβ : β' < β) (hρ' : 0 < ρ')
    (hρ : ρ' < ρ) :
    ∃ C A : ℝ, 0 ≤ C ∧ 1 ≤ A ∧ ∀ (N : ℕ) (ζ : ℂ), ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n‖ ≤
        C * A ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := by
  obtain ⟨C, A, hCA⟩ := h.exists_bound hα hβ hρ' hρ
  refine ⟨|C|, max |A| 1, abs_nonneg C, le_max_right _ _, fun N ζ hre him ↦ ?_⟩
  have hCA' : C * A ^ N ≤ |C| * max |A| 1 ^ N := by
    calc C * A ^ N ≤ |C| * |A| ^ N := (le_abs_self _).trans_eq (by rw [abs_mul, abs_pow])
      _ ≤ |C| * max |A| 1 ^ N := by gcongr; exact le_max_left _ _
  calc _ ≤ C * A ^ N * (N ! : ℝ) ^ s * Real.exp (N * ζ.re) := hCA N ζ hre him
    _ = C * A ^ N * ((N ! : ℝ) ^ s * Real.exp ζ.re ^ N) := by rw [Real.exp_natCast_mul]; ring
    _ ≤ |C| * max |A| 1 ^ N * ((N ! : ℝ) ^ s * Real.exp ζ.re ^ N) := by gcongr
    _ = _ := by ring

/-- The difference of two functions Gevrey asymptotic of the same order on the same sector is Gevrey
asymptotic of that order to the difference of the series. -/
theorem IsGevreyAsymp.sub {s : ℝ} {a b : ℕ → E} {f g : ℂ → E} {α β ρ : ℝ}
    (hf : IsGevreyAsymp s a f α β ρ) (hg : IsGevreyAsymp s b g α β ρ) :
    IsGevreyAsymp s (a - b) (f - g) α β ρ := by
  refine ⟨hf.differentiableOn.sub hg.differentiableOn, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
  obtain ⟨C₁, A₁, hC₁, hA₁, h₁⟩ := hf.exists_bound_nonneg hα hβ hρ' hρ
  obtain ⟨C₂, A₂, hC₂, hA₂, h₂⟩ := hg.exists_bound_nonneg hα hβ hρ' hρ
  refine ⟨C₁ + C₂, max A₁ A₂, fun N ζ hre him ↦ ?_⟩
  have hrw : (f - g) ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • (a - b) n =
      (f ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • a n) -
        (g ζ - ∑ n ∈ Finset.range N, cexp (n * ζ) • b n) := by
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hrw, Real.exp_natCast_mul]
  calc _ ≤ C₁ * A₁ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N +
        C₂ * A₂ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N :=
        norm_sub_le_of_le (h₁ N ζ hre him) (h₂ N ζ hre him)
    _ ≤ C₁ * max A₁ A₂ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N +
        C₂ * max A₁ A₂ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by ring

/-- Optimal truncation for $`s \le 0`: then $`\lfloor|x|^{-1/s}\rfloor` is bounded on a proper
subsector, and so is the remainder. -/
private theorem IsGevreyAsymp.optimal_truncation_of_nonpos {s α β ρ : ℝ} (hs : s ≤ 0)
    {a : ℕ → E} {f : ℂ → E} (h : IsGevreyAsymp s a f α β ρ) (α' β' ρ' : ℝ) (hα : α < α')
    (hβ : β' < β) (hρ' : 0 < ρ') (hρ : ρ' < ρ) :
    ∃ C : ℝ, ∀ ζ : ℂ, ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
      ‖f ζ - ∑ n ∈ Finset.range ⌊(1 * Real.exp ζ.re) ^ (-1 / s)⌋₊, cexp (n * ζ) • a n‖ ≤
        C * Real.exp (-(1 * Real.exp ζ.re) ^ (-1 / s)) := by
  obtain ⟨C, A, hC, hA, hCA⟩ := h.exists_bound_nonneg hα hβ hρ' hρ
  have he : 0 ≤ -1 / s := div_nonneg_of_nonpos (by norm_num) hs
  set M := ⌊ρ' ^ (-1 / s)⌋₊
  set D := A * max ρ' 1
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hA (le_max_right _ _)
  have hCD : 0 ≤ C * D ^ M := mul_nonneg hC (pow_nonneg (zero_le_one.trans hD) M)
  refine ⟨C * D ^ M * Real.exp (ρ' ^ (-1 / s)), fun ζ hre him ↦ ?_⟩
  rw [one_mul]
  set r := Real.exp ζ.re
  have hr : r ≤ ρ' := (Real.exp_le_exp.2 hre).trans_eq (Real.exp_log hρ')
  set N := ⌊r ^ (-1 / s)⌋₊
  have hNM : N ≤ M := Nat.floor_le_floor (Real.rpow_le_rpow (Real.exp_pos _).le hr he)
  have h1 : (N ! : ℝ) ^ s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 N.factorial_pos) hs
  have h2 : r ^ N ≤ max ρ' 1 ^ N :=
    pow_le_pow_left₀ (Real.exp_pos _).le (hr.trans (le_max_left _ _)) N
  calc _ ≤ C * A ^ N * (N ! : ℝ) ^ s * r ^ N := hCA N ζ hre him
    _ ≤ C * A ^ N * 1 * max ρ' 1 ^ N := by gcongr
    _ = C * D ^ N := by rw [mul_one, mul_assoc, ← mul_pow]
    _ ≤ C * D ^ M := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hNM) hC
    _ ≤ C * D ^ M * Real.exp (ρ' ^ (-1 / s) - r ^ (-1 / s)) := by
        refine le_mul_of_one_le_right hCD (Real.one_le_exp (sub_nonneg.2 ?_))
        exact Real.rpow_le_rpow (Real.exp_pos _).le hr he
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- *Optimal truncation*: on every proper subsector there are $`C` and $`B > 0` such that truncating
a Gevrey asymptotic series of order {lean}`s` after $`\lfloor(B |x|)^{-1/s}\rfloor` terms leaves a
remainder at most $`C \exp(-(B |x|)^{-1/s})`. For $`s > 0`, $`B = e A` and $`C = e |C_0|` from the
defining bound $`C_0 A^N (N!)^s |x|^N` with $`A \ge 1`. -/
theorem IsGevreyAsymp.optimal_truncation {s α β ρ : ℝ} {a : ℕ → E} {f : ℂ → E}
    (h : IsGevreyAsymp s a f α β ρ) :
    ∀ α' β' ρ' : ℝ, α < α' → β' < β → 0 < ρ' → ρ' < ρ →
      ∃ C B : ℝ, 0 < B ∧ ∀ ζ : ℂ, ζ.re ≤ Real.log ρ' → ζ.im ∈ Icc α' β' →
        ‖f ζ - ∑ n ∈ Finset.range ⌊(B * Real.exp ζ.re) ^ (-1 / s)⌋₊, cexp (n * ζ) • a n‖ ≤
          C * Real.exp (-(B * Real.exp ζ.re) ^ (-1 / s)) := by
  intro α' β' ρ' hα hβ hρ' hρ
  rcases le_or_gt s 0 with hs | hs
  · obtain ⟨C, hC⟩ := h.optimal_truncation_of_nonpos hs α' β' ρ' hα hβ hρ' hρ
    exact ⟨C, 1, one_pos, hC⟩
  obtain ⟨C, A₀, hC, hA₀1, hCA⟩ := h.exists_bound_nonneg hα hβ hρ' hρ
  have hA₀ : 0 < A₀ := zero_lt_one.trans_le hA₀1
  refine ⟨C * Real.exp 1, Real.exp 1 * A₀, mul_pos (Real.exp_pos 1) hA₀, fun ζ hre him ↦ ?_⟩
  set B := Real.exp 1 * A₀ * Real.exp ζ.re
  have hB : 0 < B := mul_pos (mul_pos (Real.exp_pos 1) hA₀) (Real.exp_pos _)
  set t := B ^ (-1 / s)
  set N := ⌊t⌋₊
  -- `N^s B ≤ t^s B = 1`
  have hN : (N : ℝ) ^ s * B ≤ 1 := by
    have hts : t ^ s = B⁻¹ := by
      rw [← Real.rpow_mul hB.le, div_mul_cancel₀ _ hs.ne', Real.rpow_neg_one]
    calc (N : ℝ) ^ s * B ≤ t ^ s * B := by
          gcongr; exact Nat.floor_le (Real.rpow_nonneg hB.le _)
      _ = 1 := by rw [hts, inv_mul_cancel₀ hB.ne']
  calc _ ≤ C * A₀ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N := hCA N ζ hre him
    _ = C * (A₀ ^ N * (N ! : ℝ) ^ s * Real.exp ζ.re ^ N) := by ring
    _ ≤ C * Real.exp (1 - t) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        refine (pow_mul_factorial_rpow_mul_pow_le_exp hs.le hA₀.le (Real.exp_pos _).le hN).trans ?_
        exact Real.exp_le_exp.2 (by linarith [Nat.lt_floor_add_one t])
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

/-- *Flat equals exponentially flat*: for $`s > 0`, {lean}`f` is Gevrey asymptotic of order
{lean}`s` to the zero series on {lean}`logSector α β ρ` exactly when it is holomorphic there and
exponentially flat of order $`1/s` (Loday-Richaud, Proposition 1.2.17). -/
theorem isGevreyAsymp_zero_iff {s α β ρ : ℝ} (hs : 0 < s) {f : ℂ → E} :
    IsGevreyAsymp s (fun _ ↦ (0 : E)) f α β ρ ↔
      DifferentiableOn ℂ f (logSector α β ρ) ∧ IsExpFlat (1 / s) f α β ρ := by
  constructor
  · refine fun h ↦ ⟨h.differentiableOn, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
    obtain ⟨C, B, hB, hCB⟩ := h.optimal_truncation α' β' ρ' hα hβ hρ' hρ
    refine ⟨C, B ^ (-1 / s), Real.rpow_pos_of_pos hB _, fun ζ hre him ↦ ?_⟩
    -- `(B |x|)^(−1/s) = B^(−1/s) exp(−Re ζ / s)`
    have hrw : (B * Real.exp ζ.re) ^ (-1 / s) = B ^ (-1 / s) * Real.exp (-(1 / s) * ζ.re) := by
      rw [Real.mul_rpow hB.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; ring
    have hC := hCB ζ hre him
    simp only [smul_zero, Finset.sum_const_zero, sub_zero] at hC
    rwa [hrw, ← neg_mul] at hC
  · rintro ⟨hf, hflat⟩
    refine ⟨hf, fun α' β' ρ' hα hβ hρ' hρ ↦ ?_⟩
    obtain ⟨K, A, hA, hKA⟩ := hflat α' β' ρ' hα hβ hρ' hρ
    refine ⟨K, (s / A) ^ s, fun N ζ hre him ↦ ?_⟩
    have hK := hKA ζ hre him
    have hK0 : 0 ≤ K := by
      by_contra! hK0
      exact (norm_nonneg _).not_gt (hK.trans_lt (mul_neg_of_neg_of_pos hK0 (Real.exp_pos _)))
    simp only [smul_zero, Finset.sum_const_zero, sub_zero]
    exact hK.trans ((mul_le_mul_of_nonneg_left (exp_neg_mul_le_factorial_rpow_mul hs hA N ζ.re)
      hK0).trans_eq (by ring))

end TauCeti
