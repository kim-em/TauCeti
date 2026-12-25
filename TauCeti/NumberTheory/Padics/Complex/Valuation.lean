/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.Analysis.Normed.Ring.LogGauge.Rational
public import TauCeti.NumberTheory.Padics.LogGauge
public import TauCeti.RingTheory.Valuation.Spectral
import TauCeti.Analysis.Normed.Ring.Commensurable
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Commensurable
import TauCeti.NumberTheory.Padics.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational and real valuations on $`\mathbb{C}_p`

Every nonzero norm of the algebraic closure {forward_lean}`PadicAlgCl p` of $`\mathbb{Q}_p` is a
rational power of $`p`, because the norm of an algebraic element is a root of the norm of an element
of $`\mathbb{Q}_p`. Every nonzero norm of its completion $`\mathbb{C}_p` is a norm of
{forward_lean}`PadicAlgCl p`, because in an ultrametric field a sufficiently close approximation of
a nonzero element has the same norm. So the norm of $`\mathbb{C}_p` is commensurable with $`p`, and $`\mathbb{C}_p` carries both
the rational-valued additive valuation {forward}`PadicComplex.addValuation` of $`p` (with values in
{lean}`WithTop ℚ`) and the real-valued additive valuation {forward}`PadicComplex.realValuation` of
$`p` (with values in {lean}`WithTop ℝ`), both normalised by $`v(p) = 1` and recovering the norm
through $`\|x\| = p^{-v(x)}`.

On $`\mathbb{Q}_p` {forward}`PadicComplex.addValuation` of $`p` restricts to Mathlib's
{name}`Padic.addValuation`. {forward}`PadicComplex.realValuation` of $`p` agrees with
{forward}`PadicComplex.addValuation` of $`p` cast to $`\mathbb{R}`, equals
{name}`AddValuation.ofNorm` with base $`p` on $`\mathbb{C}_p`, restricts on $`\mathbb{Q}_p` to
{name}`TauCeti.padicRealValuation` of $`p`, and restricts on {name}`PadicAlgCl` of $`p` to the
spectral additive valuation of the algebraic closure of $`\mathbb{Q}_p` with base $`p`. Changing
from base $`p` to base {lean}`Real.exp 1` scales finite values by {forward_lean}`Real.log p`. Since
$`\mathbb{C}_p` is algebraically closed, every rational number is a value: a root $`x` of
$`x^n = p^m` with $`n > 0` has $`v(x) = m / n`. For example a cube root of $`p` has valuation
$`1 / 3`. Consequently every rational power of $`p` is attained as a norm on $`\mathbb{C}_p`.

## Main definitions

* {forward}`PadicComplex.pseudoUniformizer`: the multiplicative pseudo-uniformiser $`p` of
  $`\mathbb{C}_p`.
* {forward}`PadicComplex.addValuation`: the additive valuation on $`\mathbb{C}_p` with values in
  {lean}`WithTop ℚ`, normalised by $`v(p) = 1`.
* {forward}`PadicComplex.realValuation`: the real additive valuation on $`\mathbb{C}_p` with values
  in {lean}`WithTop ℝ`, normalised by $`v(p) = 1`.

## Main results

* {forward}`PadicAlgCl.isCommensurable`, {forward}`PadicComplex.isCommensurable`: the norms of
  {forward_lean}`PadicAlgCl p` and $`\mathbb{C}_p` are commensurable with every multiplicative
  pseudo-uniformiser.
* {forward}`PadicComplex.addValuation_eq_coe_iff` and
  {forward}`PadicComplex.realValuation_eq_coe_iff`: norm recovery,
  $`v(x) = t \leftrightarrow \|x\| = p^{-t}`, together with uniqueness
  ({forward}`PadicComplex.eq_addValuation`, {forward}`PadicComplex.eq_realValuation`).
* {forward}`PadicComplex.addValuation_algebraMap`: on $`\mathbb{Q}_p` the rational valuation is
  {name}`Padic.addValuation`.
* {forward}`PadicComplex.realValuation_eq_map_addValuation`,
  {forward}`PadicComplex.realValuation_eq_ofNorm`, {forward}`PadicComplex.realValuation_algebraMap`,
  and {forward}`PadicComplex.realValuation_coe`: compatibility between rational, real,
  $`\mathbb{Q}_p`, and {name}`PadicAlgCl` of $`p` valuations.
* {forward}`PadicComplex.addValuation_eq_of_pow_eq_zpow`,
  {forward}`PadicComplex.addValuation_eq_of_mem_roots_X_pow_sub_C_zpow_p`,
  {forward}`PadicComplex.realValuation_eq_of_pow_eq_zpow`,
  {forward}`PadicComplex.addValuation_surjective`, and
  {forward}`PadicComplex.exists_rat_realValuation`: values at roots of $`x^n = p^m` and rationality
  of finite values.
* {forward}`PadicComplex.ofNorm_exp_one_eq_map_realValuation`: base change from $`p` to
  {lean}`Real.exp 1` scales values by {forward_lean}`Real.log p`.
* {forward}`PadicComplex.exists_norm_eq_rpow`: every rational power of $`p` is attained as a norm on
  $`\mathbb{C}_p`.

## References

* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, 2nd ed., Graduate Texts in
  Mathematics 58, Springer, 1984, Chapter III, §§3–4.
* A. M. Robert, _A Course in p-adic Analysis_, Graduate Texts in Mathematics 198, Springer, 2000,
  Chapter 3.
-/

public section

open TauCeti.NormedRing
open scoped Polynomial

variable (p : ℕ) [Fact p.Prime]

/-- The norm of the algebraic closure {lean}`PadicAlgCl p` of $`\mathbb{Q}_p` is commensurable with
every multiplicative pseudo-uniformiser: its nonzero norms are rational powers of {lean}`p`. -/
theorem PadicAlgCl.isCommensurable (ϖ : PseudoUniformizer (PadicAlgCl p)) : ϖ.IsCommensurable :=
  PseudoUniformizer.isCommensurable_of_isAlgebraic
    (PseudoUniformizer.isCommensurable_padic (TauCeti.padicPseudoUniformizer p)) ϖ

namespace PadicComplex

/-- The norm of $`\mathbb{C}_p` is commensurable with every multiplicative pseudo-uniformiser: its
nonzero norms are rational powers of {lean}`p`. -/
theorem isCommensurable (ϖ : PseudoUniformizer ℂ_[p]) : ϖ.IsCommensurable :=
  PseudoUniformizer.isCommensurable_of_denseRange
    (PadicAlgCl.isCommensurable p (PseudoUniformizer.ofAlgebraMap (K := ℚ_[p])
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) Padic.norm_p_lt_one))
    (norm_extends p) UniformSpace.Completion.denseRange_coe ϖ

/-- The multiplicative pseudo-uniformiser {lean}`p` of $`\mathbb{C}_p`, of norm $`p^{-1}`. -/
noncomputable def pseudoUniformizer : PseudoUniformizer ℂ_[p] :=
  PseudoUniformizer.ofAlgebraMap (K := ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    Padic.norm_p_lt_one

/-- The underlying element of {lean}`PadicComplex.pseudoUniformizer p` is {lean}`p`. -/
@[simp]
theorem coe_unit_pseudoUniformizer : ((pseudoUniformizer p).unit : ℂ_[p]) = p := by
  simp [pseudoUniformizer]

/-- The additive valuation on $`\mathbb{C}_p` with values in {lean}`WithTop ℚ`, normalised by
$`v(p) = 1`. It recovers the norm through $`\|x\| = p^{-v(x)}`
({forward}`PadicComplex.addValuation_eq_coe_iff`). -/
noncomputable def addValuation : AddValuation ℂ_[p] (WithTop ℚ) :=
  (pseudoUniformizer p).ratAddValuation (isCommensurable p _)

/-- {lean}`PadicComplex.addValuation p` is the rational valuation of the pseudo-uniformiser
{lean}`p`, so the general API of {name}`TauCeti.NormedRing.PseudoUniformizer.ratAddValuation`
applies to it. -/
theorem addValuation_def :
    addValuation p = (pseudoUniformizer p).ratAddValuation (isCommensurable p _) := by
  rw [addValuation]

variable {p}

/-- $`\|p\|^q = p^{-q}` in $`\mathbb{C}_p`, for real {lean}`q`. -/
private theorem norm_unit_pseudoUniformizer_rpow (q : ℝ) :
    ‖((pseudoUniformizer p).unit : ℂ_[p])‖ ^ q = (p : ℝ) ^ (-q) := by
  rw [coe_unit_pseudoUniformizer, norm_p, Real.inv_rpow (Nat.cast_nonneg p),
    Real.rpow_neg (Nat.cast_nonneg p)]

/-- *Norm recovery*: $`v(x) = q` exactly when $`\|x\| = p^{-q}`. -/
theorem addValuation_eq_coe_iff {x : ℂ_[p]} {q : ℚ} :
    addValuation p x = q ↔ ‖x‖ = (p : ℝ) ^ (-(q : ℝ)) := by
  rw [addValuation_def, PseudoUniformizer.ratAddValuation_eq_coe_iff,
    norm_unit_pseudoUniformizer_rpow]

/-- *Uniqueness*: a rational-valued additive valuation {lean}`w` on $`\mathbb{C}_p` recovering the
norm through $`\|x\| = p^{-w(x)}` is {lean}`PadicComplex.addValuation p`. -/
theorem eq_addValuation {w : AddValuation ℂ_[p] (WithTop ℚ)}
    (hw : ∀ (x : ℂ_[p]) (q : ℚ), w x = q ↔ ‖x‖ = (p : ℝ) ^ (-(q : ℝ))) :
    w = addValuation p := by
  rw [addValuation_def]
  exact PseudoUniformizer.eq_ratAddValuation _ fun x q ↦ by
    rw [hw, norm_unit_pseudoUniformizer_rpow]

/-- The valuation reverses the order of the norm. -/
theorem addValuation_le_addValuation_iff {x y : ℂ_[p]} :
    addValuation p x ≤ addValuation p y ↔ ‖y‖ ≤ ‖x‖ := by
  rw [addValuation_def]
  exact PseudoUniformizer.ratAddValuation_le_ratAddValuation_iff _

/-- The valuation of {lean}`p` is one. -/
@[simp]
theorem addValuation_p : addValuation p (p : ℂ_[p]) = 1 := by
  rw [← coe_unit_pseudoUniformizer p, addValuation_def]
  exact PseudoUniformizer.ratAddValuation_unit _

/-- *Compatibility with $`\mathbb{Q}_p`*: on $`\mathbb{Q}_p` the valuation is the {lean}`p`-adic
valuation {name}`Padic.addValuation`, with its integer values viewed as rationals. -/
@[simp]
theorem addValuation_algebraMap (x : ℚ_[p]) :
    addValuation p (algebraMap ℚ_[p] ℂ_[p] x) = (Padic.addValuation x).map ((↑) : ℤ → ℚ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [Padic.addValuation.apply hx, WithTop.map_coe, addValuation_eq_coe_iff, norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation hx, Rat.cast_intCast, ← Real.rpow_intCast, Int.cast_neg]

/-- *Roots of powers of {lean}`p`*: if $`x^n = p^m` with $`n > 0`, then $`v(x) = m / n`. -/
theorem addValuation_eq_of_pow_eq_zpow {x : ℂ_[p]} {m : ℤ} {n : ℕ} (hn : 0 < n)
    (h : x ^ n = (p : ℂ_[p]) ^ m) : addValuation p x = ((m / n : ℚ) : WithTop ℚ) := by
  rw [addValuation_def]
  exact PseudoUniformizer.ratAddValuation_eq_of_norm_pow_eq _ hn <| by
    rw [← norm_pow, h, norm_zpow, coe_unit_pseudoUniformizer]

/-- Every root {lean}`α` in $`\mathbb{C}_p` of $`X^n - C (p^m)` ($`n > 0`, $`m : \mathbb{Z}`) has
rational valuation $`m / n`. -/
theorem addValuation_eq_of_mem_roots_X_pow_sub_C_zpow_p {α : ℂ_[p]} {m : ℤ} {n : ℕ} (hn : 0 < n)
    (hα : α ∈ ((Polynomial.X : ℂ_[p][X]) ^ n - Polynomial.C ((p : ℂ_[p]) ^ m)).roots) :
    addValuation p α = ((m / n : ℚ) : WithTop ℚ) := by
  have hroot := Polynomial.isRoot_of_mem_roots hα
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hroot
  exact addValuation_eq_of_pow_eq_zpow hn hroot

/-- *The value group is $`\mathbb{Q}`*: every element of {lean}`WithTop ℚ` is a value of the
valuation. -/
theorem addValuation_surjective : Function.Surjective (addValuation p) := by
  intro v
  induction v using WithTop.recTopCoe with
  | top => exact ⟨0, (addValuation p).map_zero⟩
  | coe q =>
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ q.num) q.pos
    exact ⟨x, by rw [addValuation_eq_of_pow_eq_zpow q.pos hx, Rat.num_div_den]⟩

/-- Every rational power of {lean}`p` is attained as a norm on $`\mathbb{C}_p`. -/
theorem exists_norm_eq_rpow (q : ℚ) : ∃ x : ℂ_[p], ‖x‖ = (p : ℝ) ^ (q : ℝ) := by
  obtain ⟨x, hx⟩ := addValuation_surjective (p := p) (-q : ℚ)
  exact ⟨x, by simpa using addValuation_eq_coe_iff.mp hx⟩

variable (p) in
/-- The real additive valuation on $`\mathbb{C}_p` with values in {lean}`WithTop ℝ`, normalised by
$`v(p) = 1`. It agrees with {lean}`PadicComplex.addValuation p` cast to $`\mathbb{R}` and recovers
the norm through $`\|x\| = p^{-v(x)}`. -/
noncomputable def realValuation : AddValuation ℂ_[p] (WithTop ℝ) :=
  (pseudoUniformizer p).addValuation

variable (p) in
/-- {lean}`PadicComplex.realValuation p` is the real additive valuation of the pseudo-uniformiser
{lean}`p`. -/
theorem realValuation_def : realValuation p = (pseudoUniformizer p).addValuation :=
  (rfl)

/-- *Norm recovery*: {lean}`realValuation p x = t` if and only if $`\|x\| = p^{-t}`. -/
theorem realValuation_eq_coe_iff {x : ℂ_[p]} {t : ℝ} :
    realValuation p x = t ↔ ‖x‖ = (p : ℝ) ^ (-t) := by
  rw [realValuation_def, PseudoUniformizer.addValuation_apply,
    PseudoUniformizer.logGauge_eq_coe_iff, norm_unit_pseudoUniformizer_rpow]

/-- Every nonzero $`x : \mathbb{C}_p` has norm {lean}`(p : ℝ) ^ (-(realValuation p x).untop₀)`. -/
theorem norm_eq_rpow_neg_realValuation {x : ℂ_[p]} (hx : x ≠ 0) :
    ‖x‖ = (p : ℝ) ^ (-(realValuation p x).untop₀) :=
  realValuation_eq_coe_iff.1
    (WithTop.coe_untop₀_of_ne_top ((realValuation p).ne_top_iff.2 hx)).symm

/-- {lean}`PadicComplex.realValuation p` equals {name}`AddValuation.ofNorm` at base {lean}`p`. -/
theorem realValuation_eq_ofNorm :
    realValuation p = AddValuation.ofNorm (p : ℝ) (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt) :=
  AddValuation.eq_ofNorm_of_norm_eq_rpow (realValuation p) _ fun _ ↦
    norm_eq_rpow_neg_realValuation

/-- *Uniqueness*: any real additive valuation on $`\mathbb{C}_p` recovering the norm at base
{lean}`p` equals {lean}`PadicComplex.realValuation p`. -/
theorem eq_realValuation {w : AddValuation ℂ_[p] (WithTop ℝ)}
    (hw : ∀ x ≠ 0, ‖x‖ = (p : ℝ) ^ (-(w x).untop₀)) : w = realValuation p :=
  (realValuation p).eq_of_norm_eq_rpow w (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    (fun _ ↦ norm_eq_rpow_neg_realValuation) hw

/-- {lean}`PadicComplex.realValuation p` agrees with {lean}`PadicComplex.addValuation p` after
casting rational values to $`\mathbb{R}`. -/
theorem realValuation_eq_map_addValuation (x : ℂ_[p]) :
    realValuation p x = (addValuation p x).map ((↑) : ℚ → ℝ) := by
  rw [realValuation_def, addValuation_def, PseudoUniformizer.addValuation_apply,
    PseudoUniformizer.map_ratAddValuation]

/-- {name}`WithTop.untop₀` of {lean}`PadicComplex.realValuation p` is the real cast of
{lean}`(PadicComplex.addValuation p x).untop₀` for every {lean}`x`, including $`0`. -/
@[simp]
theorem untop₀_realValuation (x : ℂ_[p]) :
    (realValuation p x).untop₀ = ((addValuation p x).untop₀ : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have htop : addValuation p x ≠ ⊤ := (addValuation p).ne_top_iff.2 hx
  rw [realValuation_eq_map_addValuation, ← WithTop.coe_untop₀_of_ne_top htop,
    WithTop.map_coe, WithTop.untop₀_coe, WithTop.untop₀_coe]

/-- {lean}`PadicComplex.realValuation p` reverses the order of the norm. -/
theorem realValuation_le_realValuation_iff {x y : ℂ_[p]} :
    realValuation p x ≤ realValuation p y ↔ ‖y‖ ≤ ‖x‖ := by
  simp only [realValuation_def, PseudoUniformizer.addValuation_apply,
    PseudoUniformizer.logGauge_le_logGauge_iff]

/-- {lean}`realValuation p x` is at least {lean}`t` if and only if $`\|x\| \le p^{-t}`. -/
theorem coe_le_realValuation_iff {x : ℂ_[p]} {t : ℝ} :
    (t : WithTop ℝ) ≤ realValuation p x ↔ ‖x‖ ≤ (p : ℝ) ^ (-t) := by
  rw [realValuation_def, PseudoUniformizer.addValuation_apply,
    PseudoUniformizer.coe_le_logGauge_iff, norm_unit_pseudoUniformizer_rpow]

/-- {lean}`realValuation p x` exceeds {lean}`t` if and only if $`\|x\| < p^{-t}`. -/
theorem coe_lt_realValuation_iff {x : ℂ_[p]} {t : ℝ} :
    (t : WithTop ℝ) < realValuation p x ↔ ‖x‖ < (p : ℝ) ^ (-t) := by
  rw [realValuation_def, PseudoUniformizer.addValuation_apply,
    PseudoUniformizer.coe_lt_logGauge_iff, norm_unit_pseudoUniformizer_rpow]

/-- The real valuation of {lean}`p` in $`\mathbb{C}_p` is $`1`. -/
@[simp]
theorem realValuation_p : realValuation p (p : ℂ_[p]) = 1 := by
  rw [realValuation_eq_map_addValuation, addValuation_p, ← WithTop.coe_one, WithTop.map_coe,
    Rat.cast_one, WithTop.coe_one]

/-- On $`\mathbb{Q}_p`, {lean}`PadicComplex.realValuation p` restricts to
{lean}`TauCeti.padicRealValuation p`. -/
@[simp]
theorem realValuation_algebraMap (x : ℚ_[p]) :
    realValuation p (algebraMap ℚ_[p] ℂ_[p] x) = TauCeti.padicRealValuation p x := by
  rw [realValuation_eq_map_addValuation, addValuation_algebraMap,
    TauCeti.padicRealValuation_eq_map, WithTop.map_map]
  simp only [Function.comp_def, Rat.cast_intCast]

/-- Pulling {lean}`PadicComplex.realValuation p` back to $`\mathbb{Q}_p` gives
{lean}`TauCeti.padicRealValuation p`. -/
@[simp]
theorem comap_realValuation :
    (realValuation p).comap (algebraMap ℚ_[p] ℂ_[p]) = TauCeti.padicRealValuation p :=
  AddValuation.ext realValuation_algebraMap

/-- On the algebraic closure {lean}`PadicAlgCl p`, {lean}`PadicComplex.realValuation p` agrees with
the canonical spectral additive valuation {name}`TauCeti.spectralAddValuation` at base {lean}`p`. -/
theorem realValuation_coe (x : PadicAlgCl p) :
    realValuation p (x : ℂ_[p]) =
      TauCeti.spectralAddValuation ℚ_[p] (PadicAlgCl p) (p : ℝ)
        (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt) x := by
  rw [realValuation_eq_ofNorm, TauCeti.spectralAddValuation_eq_ofNorm]
  exact AddValuation.ofNorm_eq_of_norm_eq _ (norm_extends p x)

/-- Every nonzero element of $`\mathbb{C}_p` has rational real valuation. -/
theorem exists_rat_realValuation {x : ℂ_[p]} (hx : x ≠ 0) :
    ∃ q : ℚ, realValuation p x = ((q : ℝ) : WithTop ℝ) := by
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 ((addValuation p).ne_top_iff.2 hx)
  exact ⟨q, by rw [realValuation_eq_map_addValuation, ← hq, WithTop.map_coe]⟩

/-- If $`x^n = p^m` in $`\mathbb{C}_p` with $`n > 0`, then
{lean}`realValuation p x = ((m / n : ℝ) : WithTop ℝ)`. -/
theorem realValuation_eq_of_pow_eq_zpow {x : ℂ_[p]} {m : ℤ} {n : ℕ} (hn : 0 < n)
    (h : x ^ n = (p : ℂ_[p]) ^ m) : realValuation p x = ((m / n : ℝ) : WithTop ℝ) := by
  rw [realValuation_eq_map_addValuation, addValuation_eq_of_pow_eq_zpow hn h, WithTop.map_coe,
    WithTop.coe_eq_coe]
  push_cast
  ring

/-- Changing from base {lean}`p` ({lean}`PadicComplex.realValuation p`) to base {lean}`Real.exp 1`
({lean}`-Real.log ‖x‖`) multiplies finite valuation values by {lean}`Real.log p`. -/
theorem ofNorm_exp_one_eq_map_realValuation (x : ℂ_[p]) :
    AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 zero_lt_one) x =
      (realValuation p x).map (Real.log p * ·) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [realValuation_eq_ofNorm,
    AddValuation.ofNorm_eq_map_ofNorm hp (Real.one_lt_exp_iff.2 zero_lt_one)]
  simp [Real.log_exp]

end PadicComplex

