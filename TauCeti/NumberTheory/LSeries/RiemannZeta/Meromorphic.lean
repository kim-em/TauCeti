/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import TauCeti.Analysis.Meromorphic.ZeroFree
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Meromorphic.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Meromorphy, pole order, and zeros of the Riemann zeta function

Mathlib's {name}`riemannZeta` is analytic away from $`s = 1` ({name}`analyticOn_riemannZeta`) and
decomposes away from $`1` as {forward_lean}`(s - 1)⁻¹ + riemannZeta₀ s` with {name}`riemannZeta₀`
entire ({name}`riemannZeta_eq_inv_sub_add`, {name}`differentiable_riemannZeta₀`). Consequently
{name}`riemannZeta` is meromorphic on $`\mathbb{C}`. Its residue at $`s = 1`
({name}`riemannZeta_residue_one`) reads off its simple pole of order $`-1` at $`s = 1`, and
analyticity away from $`1` together with {name}`riemannZeta_one_ne_zero` characterizes positive
meromorphic order by {forward_lean}`riemannZeta s = 0`; so {name}`riemannZeta` is zero-free right of
$`\sigma` in the order sense of {name}`TauCeti.ZeroFreeRightOf` exactly when it has no zero $`s`
with $`\sigma < \operatorname{Re} s`, the pole $`1` included. Every closed disc whose radius is less
than the distance $`|\operatorname{Im} c|` from its centre $`c` to the real axis avoids the pole, so
{name}`riemannZeta` is analytic on it, and nonvanishing on $`1 \le \operatorname{Re} s`
({name}`riemannZeta_ne_zero_of_one_le_re`) puts every zero in $`\operatorname{Re} s < 1`. Since the
zeros with $`\operatorname{Re} s \le 0` are the trivial zeros $`-2(n + 1)`
({name}`riemannZeta_eq_zero_iff_of_re_nonpos`), every other zero lies in the open critical strip
$`0 < \operatorname{Re} s < 1`.

## Main results

* {forward}`TauCeti.meromorphic_riemannZeta`: {name}`riemannZeta` is meromorphic on $`\mathbb{C}`.
* {forward}`TauCeti.meromorphicOrderAt_riemannZeta_one`:
  {lean}`meromorphicOrderAt riemannZeta 1 = -1`.
* {forward}`TauCeti.not_analyticAt_riemannZeta_one`: {name}`riemannZeta` is not analytic at $`1`.
* {forward}`TauCeti.meromorphicOrderAt_riemannZeta_pos_iff`:
  {forward_lean}`0 < meromorphicOrderAt riemannZeta s ↔ riemannZeta s = 0`.
* {forward}`TauCeti.zeroFreeRightOf_riemannZeta_iff`:
  {forward_lean (ns := TauCeti)}`ZeroFreeRightOf σ riemannZeta ↔ ∀ s, σ < Complex.re s → riemannZeta s ≠ 0`
  (with Re the real part).
* {forward}`TauCeti.zeroFreeRightOf_one_riemannZeta`: {name}`riemannZeta` is zero-free right of
  $`1`.
* {forward}`TauCeti.analyticOnNhd_riemannZeta_closedBall`: analyticity on
  $`\operatorname{closedBall}(c, r)` for $`r < |\operatorname{Im} c|`.
* {forward}`TauCeti.re_lt_one_of_riemannZeta_eq_zero`: every zero of {name}`riemannZeta` has
  $`\operatorname{Re} s < 1`.
* {forward}`TauCeti.re_neg_two_mul_nat_add_one_lt_zero`: the trivial zeros $`-2(n + 1)` have
  negative real part.
* {forward}`TauCeti.re_mem_Ioo_of_riemannZeta_eq_zero`: every nontrivial zero of {name}`riemannZeta`
  lies in the open critical strip $`0 < \operatorname{Re} s < 1`.
* {forward}`TauCeti.riemannZeta_ne_zero_of_re_eq_zero`: the imaginary axis is zero-free.
* {forward}`TauCeti.one_le_toNat_analyticOrderAt_riemannZeta`: at a zero of {name}`riemannZeta` the
  analytic order is a positive natural number.

## References

* David Loeffler and Terence Tao, {name}`riemannZeta_eq_inv_sub_add`,
  {name}`differentiable_riemannZeta₀` and {name}`riemannZeta_one_ne_zero` in
  {module}`Mathlib.NumberTheory.Harmonic.ZetaAsymp`, for the decomposition
  {forward_lean}`riemannZeta s = (s - 1)⁻¹ + riemannZeta₀ s` with entire remainder.
* David Loeffler, {name}`analyticOn_riemannZeta` and the residue {name}`riemannZeta_residue_one` in
  {module}`Mathlib.NumberTheory.LSeries.RiemannZeta`.
* Michael Stoll, David Loeffler, and Terence Tao, {name}`riemannZeta_ne_zero_of_one_le_re` in
  {module}`Mathlib.NumberTheory.LSeries.Nonvanishing`.
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti

/-- Mathlib's Riemann zeta function is meromorphic on $`\mathbb{C}`. Away from $`1` it is analytic
({name}`analyticOn_riemannZeta`), and near $`1` it agrees on a punctured neighbourhood with
{forward_lean}`(s - 1)⁻¹ + riemannZeta₀ s`. -/
@[fun_prop]
theorem meromorphic_riemannZeta : Meromorphic riemannZeta := by
  intro z
  rcases eq_or_ne z 1 with rfl | hz
  · have h₀ : AnalyticAt ℂ riemannZeta₀ 1 := differentiable_riemannZeta₀.analyticAt 1
    refine (by fun_prop : MeromorphicAt (fun s : ℂ ↦ (s - 1)⁻¹ + riemannZeta₀ s) 1).congr ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
    exact (riemannZeta_eq_inv_sub_add hs).symm
  · exact (analyticOn_riemannZeta z hz).meromorphicAt

/-- The Riemann zeta function has a simple pole at $`1`. -/
@[simp]
theorem meromorphicOrderAt_riemannZeta_one :
    meromorphicOrderAt riemannZeta 1 = -1 := by
  simpa using (meromorphic_riemannZeta 1).meromorphicOrderAt_eq_neg_one_of_tendsto_sub_smul
    one_ne_zero riemannZeta_residue_one

/-- The Riemann zeta function is not analytic at its pole $`1`. -/
theorem not_analyticAt_riemannZeta_one : ¬ AnalyticAt ℂ riemannZeta 1 := fun h ↦ by
  have h0 := h.meromorphicOrderAt_nonneg
  rw [meromorphicOrderAt_riemannZeta_one] at h0
  exact absurd h0 (by decide)

/-- The Riemann zeta function has positive meromorphic order at {lean}`s` if and only if
{lean}`riemannZeta s = 0`. -/
@[simp]
theorem meromorphicOrderAt_riemannZeta_pos_iff {s : ℂ} :
    0 < meromorphicOrderAt riemannZeta s ↔ riemannZeta s = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · simp [meromorphicOrderAt_riemannZeta_one, riemannZeta_one_ne_zero]
  · exact (analyticOn_riemannZeta s hs).meromorphicOrderAt_pos_iff_eq_zero

/-- {name}`riemannZeta` is zero-free right of {lean}`σ` exactly when it has no zero $`s` with
$`\sigma < re s`. The pole at $`1` is no exception: the order there is $`-1`, and Mathlib's junk
value {lean}`riemannZeta 1` is not $`0`. -/
theorem zeroFreeRightOf_riemannZeta_iff {σ : ℝ} :
    ZeroFreeRightOf σ riemannZeta ↔ ∀ s : ℂ, σ < s.re → riemannZeta s ≠ 0 :=
  zeroFreeRightOf_iff.trans <| forall₂_congr fun _ _ => by
    rw [← not_lt, meromorphicOrderAt_riemannZeta_pos_iff]

/-- {name}`riemannZeta` is zero-free right of $`1`: it has no zero with {lean}`1 < re s`
({name}`riemannZeta_ne_zero_of_one_le_re`). The pole at $`1` lies on the boundary line, outside this
half-plane. -/
theorem zeroFreeRightOf_one_riemannZeta : ZeroFreeRightOf 1 riemannZeta :=
  zeroFreeRightOf_riemannZeta_iff.2 fun _ hs ↦ riemannZeta_ne_zero_of_one_le_re hs.le

/-- The Riemann zeta function is analytic on every closed disc $`\operatorname{closedBall}(c, r)`
with {lean}`r < |c.im|`, since such a disc does not contain the pole $`1`. -/
theorem analyticOnNhd_riemannZeta_closedBall {c : ℂ} {r : ℝ} (hr : r < |c.im|) :
    AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c r) :=
  analyticOn_riemannZeta.mono fun w hw h1 ↦ by
    subst h1
    have him : |c.im| ≤ ‖1 - c‖ := by simpa using abs_im_le_norm (1 - c)
    have hdist : ‖1 - c‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.1 hw
    linarith

/-- Every zero of the Riemann zeta function lies in the open half-plane $`\operatorname{Re} s < 1`.
-/
theorem re_lt_one_of_riemannZeta_eq_zero {s : ℂ} (h : riemannZeta s = 0) : s.re < 1 :=
  not_le.mp fun hs ↦ riemannZeta_ne_zero_of_one_le_re hs h

/-- The trivial zeros $`-2(n + 1)` of {name}`riemannZeta` have negative real part. -/
theorem re_neg_two_mul_nat_add_one_lt_zero (n : ℕ) : (-2 * (n + 1) : ℂ).re < 0 := by
  simp only [mul_re, neg_re, re_ofNat, add_re, natCast_re, one_re, neg_im, im_ofNat, add_im,
    natCast_im, one_im]
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- Every nontrivial zero of {name}`riemannZeta` lies in the open critical strip
$`0 < \operatorname{re} s < 1`. -/
theorem re_mem_Ioo_of_riemannZeta_eq_zero {s : ℂ} (hs : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) : s.re ∈ Set.Ioo 0 1 :=
  ⟨lt_of_not_ge fun hle ↦ htriv ((riemannZeta_eq_zero_iff_of_re_nonpos hle).1 hs),
    re_lt_one_of_riemannZeta_eq_zero hs⟩

/-- The Riemann zeta function has no zeros on the imaginary axis. -/
theorem riemannZeta_ne_zero_of_re_eq_zero {s : ℂ} (hs : s.re = 0) : riemannZeta s ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hs.le).mp h
  exact (re_neg_two_mul_nat_add_one_lt_zero n).ne ((congrArg re hn).symm.trans hs)

/-- At a zero of {name}`riemannZeta`, the analytic order is finite and positive, so its
{name (full := ENat.toNat)}`toNat` is at least $`1`. It is finite because {name}`riemannZeta` is
meromorphic on the connected set $`\mathbb{C}` and has finite order $`-1` at $`1`. -/
theorem one_le_toNat_analyticOrderAt_riemannZeta {ρ : ℂ} (hρ : riemannZeta ρ = 0) :
    1 ≤ (analyticOrderAt riemannZeta ρ).toNat := by
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    exact riemannZeta_one_ne_zero hρ
  have htop : meromorphicOrderAt riemannZeta ρ ≠ ⊤ :=
    meromorphic_riemannZeta.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ ρ) (by simp)
  have hpos := meromorphicOrderAt_riemannZeta_pos_iff.mpr hρ
  rw [(analyticOn_riemannZeta ρ hρ1).meromorphicOrderAt_eq] at htop hpos
  cases h : analyticOrderAt riemannZeta ρ with
  | top => simp [h] at htop
  | coe n =>
    simp only [h, ENat.map_natCast] at hpos
    simpa using Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')

end TauCeti
