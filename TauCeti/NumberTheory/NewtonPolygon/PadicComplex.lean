/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NewtonPolygon.Normalization
public import TauCeti.NumberTheory.NewtonPolygon.Roots
public import TauCeti.NumberTheory.Padics.Complex.Valuation
import scripts.DocRoles

set_option doc.verso true

/-!
# Newton polygons, slopes, and roots over $`\mathbb{C}_p` and $`\mathbb{Q}_p`

The field $`\mathbb{C}_p` of $`p`-adic complex numbers is algebraically closed and carries both the
rational-valued additive valuation {name}`PadicComplex.addValuation` $`p` (with values in
{lean}`WithTop ℚ`) and the real-valued additive valuation {name}`PadicComplex.realValuation` $`p`
(with values in {lean}`WithTop ℝ`), both normalised by $`v(p) = 1` and recovering the $`p`-adic norm
through $`\|x\| = p^{-v(x)}`. On $`\mathbb{Q}_p`, {name}`PadicComplex.realValuation` $`p` restricts
to {name}`TauCeti.padicRealValuation` $`p`.

Because every polynomial over $`\mathbb{C}_p` splits into linear factors, the slope-root dictionary
and finite-face ball counts hold unconditionally (without any splitting hypothesis) for every
polynomial in $`\mathbb{C}_p[X]`, and after scalar extension along {name}`algebraMap` from
$`\mathbb{Q}_p` to $`\mathbb{C}_p` for every polynomial in $`\mathbb{Q}_p[X]`:
* Scalar extension from $`\mathbb{Q}_p` with {name}`TauCeti.padicRealValuation` $`p` to
  $`\mathbb{C}_p` with {name}`PadicComplex.realValuation` $`p` preserves power-series and polynomial
  Newton polygons and polynomial finite slope multisets.
* Changing from base $`p` ({name}`PadicComplex.realValuation` $`p`) to base {lean}`Real.exp 1`
  ($`-\log\|x\|`) scales Newton heights and finite slopes on $`\mathbb{C}_p` by
  {forward_lean}`Real.log p`.
* For every $`f : \mathbb{C}_p[X]`, {name}`Polynomial.newtonSlopes` of $`f` with respect to
  {name}`PadicComplex.realValuation` $`p` equals the multiset of $`-v(\alpha)` (with $`v` =
  {name}`PadicComplex.addValuation` $`p`, taken in $`\mathbb{R}` via {name}`WithTop.untop₀`) (and of
  $`\log_p\|\alpha\|` ({name}`Real.logb`)) over nonzero roots $`\alpha \in \operatorname{roots}(f)`;
  in particular every finite slope is rational.
* For every finite face $`(\sigma, l, u)` of the {name}`Polynomial.newtonPolygon` of $`f` with
  respect to {name}`PadicComplex.realValuation` $`p` (or with respect to
  {name}`TauCeti.padicRealValuation` $`p` for $`f : \mathbb{Q}_p[X]`), $`l`, $`u`, and
  $`u - l` count the roots in $`\mathbb{C}_p` in the open ball $`\|\alpha\| < p^{\sigma}`, closed
  ball $`\|\alpha\| \le p^{\sigma}`, and sphere $`\|\alpha\| = p^{\sigma}` (and at rational slopes
  $`q : \mathbb{Q}`, in the valuation regions $`-q < v(\alpha)`, $`-q \le v(\alpha)`, and
  $`v(\alpha) = -q`).
* For $`n : \mathbb{N}` and $`m : \mathbb{Z}`, $`X^n - C (p^m)` over $`\mathbb{C}_p` has finite
  slope multiset {forward_lean}`Multiset.replicate n (-(m : ℝ) / n)` (specialising at
  $`n = 3, m = 1` to $`X^3 - C p` with three slopes equal to $`-1 / 3`).

## Main results

* {forward}`PowerSeries.newtonPolygon_map_padicComplex`,
  {forward}`Polynomial.newtonPolygon_map_padicComplex`, and
  {forward}`Polynomial.newtonSlopes_map_padicComplex`: invariance of Newton polygons and finite
  slopes from $`\mathbb{Q}_p` to $`\mathbb{C}_p`.
* {forward}`PowerSeries.newtonPolygon_ofNorm_exp_one_padicComplex`,
  {forward}`Polynomial.newtonPolygon_ofNorm_exp_one_padicComplex`, and
  {forward}`Polynomial.newtonSlopes_ofNorm_exp_one_padicComplex`: base-change scaling by
  {forward_lean}`Real.log p` between base $`p` and base {lean}`Real.exp 1` on $`\mathbb{C}_p`.
* {forward}`Polynomial.newtonSlopes_realValuation_eq_map_roots_padicComplexAddValuation`,
  {forward}`Polynomial.newtonSlopes_realValuation_eq_map_roots_norm`, and
  {forward}`Polynomial.exists_rat_of_mem_newtonSlopes_realValuation`: unconditional slope-root
  identities and rationality of finite slopes over $`\mathbb{C}_p`.
* {forward}`Polynomial.card_filter_roots_padicComplex_norm_lt`,
  {forward}`Polynomial.card_filter_roots_padicComplex_norm_le`,
  {forward}`Polynomial.card_filter_roots_padicComplex_norm_eq`, and their
  $`\mathbb{Q}_p \to \mathbb{C}_p` and rational {name}`PadicComplex.addValuation` counterparts:
  unconditional open-ball, closed-ball, and sphere root counts in $`\mathbb{C}_p`.
* {forward}`Polynomial.newtonSlopes_padicRealValuation_eq_map_roots_map_padicComplexAddValuation`,
  {forward}`Polynomial.newtonSlopes_padicRealValuation_eq_map_roots_map_padicComplex_norm`, and
  {forward}`Polynomial.exists_rat_of_mem_newtonSlopes_padicRealValuation`: unconditional slope-root
  dictionary and slope rationality for polynomials over $`\mathbb{Q}_p`.
* {forward}`Polynomial.newtonSlopes_realValuation_X_pow_sub_C_zpow_p`: the finite slopes of
  $`X^n - C (p^m)` over $`\mathbb{C}_p` are {forward_lean}`Multiset.replicate n (-(m : ℝ) / n)`.

## References

* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter III §4 and Chapter IV §3.
* A. M. Robert, _A Course in p-adic Analysis_, Graduate Texts in Mathematics 198, Springer, 2000,
  Chapter 3 and Chapter 6 §1.
-/

public section

open scoped PowerSeries
open TauCeti

namespace PowerSeries

variable {p : ℕ} [Fact p.Prime]

/-- Extending scalars of a power series from $`\mathbb{Q}_p` to $`\mathbb{C}_p` preserves its Newton
polygon. -/
@[simp]
theorem newtonPolygon_map_padicComplex (f : ℚ_[p]⟦X⟧) :
    (map (algebraMap ℚ_[p] ℂ_[p]) f).newtonPolygon (PadicComplex.realValuation p) =
      f.newtonPolygon (padicRealValuation p) :=
  f.newtonPolygon_map (padicRealValuation p) (algebraMap ℚ_[p] ℂ_[p])
    PadicComplex.realValuation_algebraMap

/-- Changing from base {lean}`p` ({lean}`PadicComplex.realValuation p`) to base {lean}`Real.exp 1`
($`-\log\|x\|`) multiplies power-series Newton heights on $`\mathbb{C}_p` by {lean}`Real.log p`.
-/
theorem newtonPolygon_ofNorm_exp_one_padicComplex (f : ℂ_[p]⟦X⟧) :
    f.newtonPolygon (AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 zero_lt_one)) =
      fun n ↦ (f.newtonPolygon (PadicComplex.realValuation p) n).map (Real.log p * ·) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  simpa [Real.log_exp] using f.newtonPolygon_eq_map_of_norm_eq_rpow
    (PadicComplex.realValuation p)
    (AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 zero_lt_one))
    hp (Real.one_lt_exp_iff.2 zero_lt_one)
    (fun _ ↦ PadicComplex.norm_eq_rpow_neg_realValuation)
    (fun _ ↦ AddValuation.norm_eq_rpow_neg_ofNorm_of_ne_zero _)

end PowerSeries

namespace Polynomial

variable {p : ℕ} [Fact p.Prime]

/-! ### Scalar extension $`\mathbb{Q}_p \to \mathbb{C}_p` and base-change normalisation -/

/-- Extending scalars of a polynomial from $`\mathbb{Q}_p` to $`\mathbb{C}_p` preserves its Newton
polygon. -/
@[simp]
theorem newtonPolygon_map_padicComplex (f : ℚ_[p][X]) :
    (f.map (algebraMap ℚ_[p] ℂ_[p])).newtonPolygon (PadicComplex.realValuation p) =
      f.newtonPolygon (padicRealValuation p) :=
  f.newtonPolygon_map (padicRealValuation p) (algebraMap ℚ_[p] ℂ_[p])
    PadicComplex.realValuation_algebraMap

/-- Extending scalars of a polynomial from $`\mathbb{Q}_p` to $`\mathbb{C}_p` preserves its finite
slope multiset. -/
@[simp]
theorem newtonSlopes_map_padicComplex (f : ℚ_[p][X]) :
    (f.map (algebraMap ℚ_[p] ℂ_[p])).newtonSlopes (PadicComplex.realValuation p) =
      f.newtonSlopes (padicRealValuation p) :=
  f.newtonSlopes_map (padicRealValuation p) (algebraMap ℚ_[p] ℂ_[p])
    PadicComplex.realValuation_algebraMap

/-- Changing from base {lean}`p` ({lean}`PadicComplex.realValuation p`) to base {lean}`Real.exp 1`
($`-\log\|x\|`) multiplies polynomial Newton heights on $`\mathbb{C}_p` by {lean}`Real.log p`. -/
theorem newtonPolygon_ofNorm_exp_one_padicComplex (f : ℂ_[p][X]) :
    f.newtonPolygon (AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 zero_lt_one)) =
      fun n ↦ (f.newtonPolygon (PadicComplex.realValuation p) n).map (Real.log p * ·) := by
  simpa [Real.log_exp] using f.newtonPolygon_eq_map_of_norm_eq_rpow
    (PadicComplex.realValuation p)
    (AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 zero_lt_one))
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt) (Real.one_lt_exp_iff.2 zero_lt_one)
    (fun _ ↦ PadicComplex.norm_eq_rpow_neg_realValuation)
    (fun _ ↦ AddValuation.norm_eq_rpow_neg_ofNorm_of_ne_zero _)

/-- Changing from base {lean}`p` ({lean}`PadicComplex.realValuation p`) to base {lean}`Real.exp 1`
($`-\log\|x\|`) multiplies every finite polynomial slope on $`\mathbb{C}_p` by {lean}`Real.log p`.
-/
theorem newtonSlopes_ofNorm_exp_one_padicComplex (f : ℂ_[p][X]) :
    f.newtonSlopes (AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 zero_lt_one)) =
      (f.newtonSlopes (PadicComplex.realValuation p)).map (Real.log p * ·) := by
  simpa [Real.log_exp] using f.newtonSlopes_eq_map_of_norm_eq_rpow
    (PadicComplex.realValuation p)
    (AddValuation.ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 zero_lt_one))
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt) (Real.one_lt_exp_iff.2 zero_lt_one)
    (fun _ ↦ PadicComplex.norm_eq_rpow_neg_realValuation)
    (fun _ ↦ AddValuation.norm_eq_rpow_neg_ofNorm_of_ne_zero _)

/-! ### Unconditional slope-root dictionary and ball counts over $`\mathbb{C}_p` -/

/-- Every polynomial $`f : \mathbb{C}_p[X]` splits, so its finite slope multiset equals the multiset
of negated real valuations of its nonzero roots, counted with multiplicity. -/
theorem newtonSlopes_realValuation_eq_map_roots [DecidableEq ℂ_[p]] (f : ℂ_[p][X]) :
    f.newtonSlopes (PadicComplex.realValuation p) =
      (f.roots.filter (· ≠ 0)).map fun α ↦ -(PadicComplex.realValuation p α).untop₀ :=
  newtonSlopes_eq_map_roots (fun _ ↦ (PadicComplex.realValuation p).top_iff.mp)
    (IsAlgClosed.splits f)

/-- For every $`f : \mathbb{C}_p[X]`, its finite slope multiset equals the multiset of negated
rational valuations $`-v(\alpha)` (with $`v` = {name}`PadicComplex.addValuation` $`p`, taken in
$`\mathbb{R}` via {name}`WithTop.untop₀`) of its nonzero roots $`\alpha`.
-/
theorem newtonSlopes_realValuation_eq_map_roots_padicComplexAddValuation [DecidableEq ℂ_[p]]
    (f : ℂ_[p][X]) :
    f.newtonSlopes (PadicComplex.realValuation p) =
      (f.roots.filter (· ≠ 0)).map fun α ↦ -((PadicComplex.addValuation p α).untop₀ : ℝ) := by
  rw [newtonSlopes_realValuation_eq_map_roots]
  exact Multiset.map_congr rfl fun α _ ↦ by rw [PadicComplex.untop₀_realValuation]

/-- For every $`f : \mathbb{C}_p[X]`, its finite slope multiset equals the multiset of
$`\log_p\|\alpha\|` ({name}`Real.logb`) over its nonzero roots $`\alpha`, counted with multiplicity.
-/
theorem newtonSlopes_realValuation_eq_map_roots_norm [DecidableEq ℂ_[p]] (f : ℂ_[p][X]) :
    f.newtonSlopes (PadicComplex.realValuation p) =
      (f.roots.filter (· ≠ 0)).map fun α ↦ Real.logb p ‖α‖ :=
  newtonSlopes_eq_map_roots_norm (PadicComplex.realValuation p)
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    (fun _ ↦ PadicComplex.norm_eq_rpow_neg_realValuation) (IsAlgClosed.splits f)

/-- *Rationality of finite slopes over $`\mathbb{C}_p`*: every finite slope of any polynomial in
$`\mathbb{C}_p[X]` with respect to {lean}`PadicComplex.realValuation p` is a rational number. -/
theorem exists_rat_of_mem_newtonSlopes_realValuation {f : ℂ_[p][X]} {s : ℝ}
    (hs : s ∈ f.newtonSlopes (PadicComplex.realValuation p)) : ∃ q : ℚ, s = q :=
  exists_rat_of_mem_newtonSlopes
    (fun _ hx ↦ PadicComplex.exists_rat_realValuation
      ((PadicComplex.realValuation p).ne_top_iff.1 hx)) hs

/-- Over $`\mathbb{C}_p`, every finite slope of {lean}`f` equals {lean}`m` if and only if every
nonzero root of {lean}`f` has norm $`p^m`. -/
theorem forall_mem_newtonSlopes_realValuation_eq_iff_norm_eq (f : ℂ_[p][X]) {m : ℝ} :
    (∀ s ∈ f.newtonSlopes (PadicComplex.realValuation p), s = m) ↔
      ∀ α ∈ f.roots, α ≠ 0 → ‖α‖ = (p : ℝ) ^ m := by
  simpa [Algebra.algebraMap_self, Polynomial.map_id] using
    forall_mem_newtonSlopes_eq_iff_norm_eq (L := ℂ_[p]) (PadicComplex.realValuation p)
      (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
      (fun _ ↦ PadicComplex.norm_eq_rpow_neg_realValuation)
      (f := f) (by simpa [Algebra.algebraMap_self, Polynomial.map_id] using IsAlgClosed.splits f)

/-- Over $`\mathbb{C}_p`, the left endpoint {lean}`l` of the finite face of slope {lean}`σ` counts
the roots $`\alpha` of {lean}`f` in the open ball $`\|\alpha\| < p^{\sigma}`, counted with
multiplicity and including zero. -/
theorem card_filter_roots_padicComplex_norm_lt {f : ℂ_[p][X]} {σ : ℝ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (PadicComplex.realValuation p)) σ l u) :
    (f.roots.filter fun α ↦ ‖α‖ < (p : ℝ) ^ σ).card = l :=
  card_filter_roots_norm_lt (PadicComplex.realValuation p)
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    (fun _ ↦ PadicComplex.norm_eq_rpow_neg_realValuation) (IsAlgClosed.splits f) hface

/-- Over $`\mathbb{C}_p`, the right endpoint {lean}`u` of the finite face of slope {lean}`σ` counts
the roots $`\alpha` of {lean}`f` in the closed ball $`\|\alpha\| \le p^{\sigma}`, counted with
multiplicity and including zero. -/
theorem card_filter_roots_padicComplex_norm_le {f : ℂ_[p][X]} {σ : ℝ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (PadicComplex.realValuation p)) σ l u) :
    (f.roots.filter fun α ↦ ‖α‖ ≤ (p : ℝ) ^ σ).card = u :=
  card_filter_roots_norm_le (PadicComplex.realValuation p)
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    (fun _ ↦ PadicComplex.norm_eq_rpow_neg_realValuation) (IsAlgClosed.splits f) hface

/-- Over $`\mathbb{C}_p`, the width $`u - l` of the finite face of slope {lean}`σ` counts the roots
$`\alpha` of {lean}`f` on the sphere $`\|\alpha\| = p^{\sigma}`, counted with multiplicity. -/
theorem card_filter_roots_padicComplex_norm_eq {f : ℂ_[p][X]} {σ : ℝ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (PadicComplex.realValuation p)) σ l u) :
    (f.roots.filter fun α ↦ ‖α‖ = (p : ℝ) ^ σ).card = u - l :=
  card_filter_roots_norm_eq (PadicComplex.realValuation p)
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    (fun _ ↦ PadicComplex.norm_eq_rpow_neg_realValuation) (IsAlgClosed.splits f) hface

/-- At a rational slope $`q : \mathbb{Q}`, the left endpoint {lean}`l` of the finite face of slope
{lean}`q` counts the roots $`\alpha` of $`f : \mathbb{C}_p[X]` with
$`-q < v(\alpha)`, where $`v` is {name}`PadicComplex.addValuation` $`p`. -/
theorem card_filter_roots_lt_padicComplexAddValuation {f : ℂ_[p][X]} {q : ℚ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (PadicComplex.realValuation p)) q l u) :
    (f.roots.filter fun α ↦ ((-q : ℚ) : WithTop ℚ) < PadicComplex.addValuation p α).card = l := by
  rw [← card_filter_roots_lt_addValuation
    (fun _ ↦ (PadicComplex.realValuation p).top_iff.mp) (IsAlgClosed.splits f) hface]
  refine congrArg Multiset.card (Multiset.filter_congr fun α _ ↦ ?_)
  rw [PadicComplex.realValuation_eq_map_addValuation, ← Rat.cast_neg,
    ← WithTop.map_coe ((↑) : ℚ → ℝ) (-q), lt_iff_not_ge, lt_iff_not_ge,
    WithTop.map_le_map_iff ((↑) : ℚ → ℝ) Rat.cast_le]

/-- At a rational slope $`q : \mathbb{Q}`, the right endpoint {lean}`u` of the finite face of slope
{lean}`q` counts the roots $`\alpha` of $`f : \mathbb{C}_p[X]` with
$`-q \le v(\alpha)`, where $`v` is {name}`PadicComplex.addValuation` $`p`. -/
theorem card_filter_roots_le_padicComplexAddValuation {f : ℂ_[p][X]} {q : ℚ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (PadicComplex.realValuation p)) q l u) :
    (f.roots.filter fun α ↦ ((-q : ℚ) : WithTop ℚ) ≤ PadicComplex.addValuation p α).card = u := by
  rw [← card_filter_roots_le_addValuation
    (fun _ ↦ (PadicComplex.realValuation p).top_iff.mp) (IsAlgClosed.splits f) hface]
  refine congrArg Multiset.card (Multiset.filter_congr fun α _ ↦ ?_)
  rw [PadicComplex.realValuation_eq_map_addValuation, ← Rat.cast_neg,
    ← WithTop.map_coe ((↑) : ℚ → ℝ) (-q), WithTop.map_le_map_iff ((↑) : ℚ → ℝ) Rat.cast_le]

/-- At a rational slope $`q : \mathbb{Q}`, the width $`u - l` of the finite face of slope {lean}`q`
counts the roots $`\alpha` of $`f : \mathbb{C}_p[X]` of rational valuation
$`v(\alpha) = -q`, where $`v` is {name}`PadicComplex.addValuation` $`p`. -/
theorem card_filter_roots_padicComplexAddValuation_eq {f : ℂ_[p][X]} {q : ℚ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (PadicComplex.realValuation p)) q l u) :
    (f.roots.filter fun α ↦ PadicComplex.addValuation p α = ((-q : ℚ) : WithTop ℚ)).card =
      u - l := by
  rw [← card_filter_roots_addValuation_eq
    (fun _ ↦ (PadicComplex.realValuation p).top_iff.mp) (IsAlgClosed.splits f) hface]
  refine congrArg Multiset.card (Multiset.filter_congr fun α _ ↦ ?_)
  rw [PadicComplex.realValuation_eq_map_addValuation, ← Rat.cast_neg,
    ← WithTop.map_coe ((↑) : ℚ → ℝ) (-q), (WithTop.map_injective Rat.cast_injective).eq_iff]

/-! ### Unconditional dictionary for $`\mathbb{Q}_p[X]` via roots in $`\mathbb{C}_p` -/

/-- For every $`f : \mathbb{Q}_p[X]`, its finite slope multiset with respect to
{lean}`TauCeti.padicRealValuation p` equals the multiset of negated rational valuations
$`-v(\alpha)` (with $`v` = {name}`PadicComplex.addValuation` $`p`, taken in $`\mathbb{R}` via
{name}`WithTop.untop₀`) of its nonzero roots $`\alpha` in $`\mathbb{C}_p`.
-/
theorem newtonSlopes_padicRealValuation_eq_map_roots_map_padicComplexAddValuation
    [DecidableEq ℂ_[p]] (f : ℚ_[p][X]) :
    f.newtonSlopes (padicRealValuation p) =
      ((f.map (algebraMap ℚ_[p] ℂ_[p])).roots.filter (· ≠ 0)).map
        fun α ↦ -((PadicComplex.addValuation p α).untop₀ : ℝ) := by
  rw [← newtonSlopes_map_padicComplex,
    newtonSlopes_realValuation_eq_map_roots_padicComplexAddValuation]

/-- For every $`f : \mathbb{Q}_p[X]`, its finite slope multiset with respect to
{lean}`TauCeti.padicRealValuation p` equals the multiset of $`\log_p\|\alpha\|` ({name}`Real.logb`)
over its nonzero roots $`\alpha` in $`\mathbb{C}_p`, with no splitting assumption on {lean}`f`. -/
theorem newtonSlopes_padicRealValuation_eq_map_roots_map_padicComplex_norm [DecidableEq ℂ_[p]]
    (f : ℚ_[p][X]) :
    f.newtonSlopes (padicRealValuation p) =
      ((f.map (algebraMap ℚ_[p] ℂ_[p])).roots.filter (· ≠ 0)).map fun α ↦ Real.logb p ‖α‖ := by
  rw [← newtonSlopes_map_padicComplex, newtonSlopes_realValuation_eq_map_roots_norm]

/-- Every finite slope of any polynomial $`f : \mathbb{Q}_p[X]` with respect to
{lean}`TauCeti.padicRealValuation p` is rational. -/
theorem exists_rat_of_mem_newtonSlopes_padicRealValuation {f : ℚ_[p][X]} {s : ℝ}
    (hs : s ∈ f.newtonSlopes (padicRealValuation p)) : ∃ q : ℚ, s = q :=
  exists_rat_of_mem_newtonSlopes
    (fun _ hx ↦
      let ⟨n, hn⟩ := exists_int_padicRealValuation ((padicRealValuation p).ne_top_iff.1 hx)
      ⟨n, by rw [hn, Rat.cast_intCast]⟩) hs

/-- For any $`f : \mathbb{Q}_p[X]`, the left endpoint {lean}`l` of the finite face of slope
{lean}`σ` of {lean}`f.newtonPolygon (padicRealValuation p)` counts the roots $`\alpha` of {lean}`f`
in $`\mathbb{C}_p` in the open ball $`\|\alpha\| < p^{\sigma}`, counted with multiplicity and
including zero. -/
theorem card_filter_roots_map_padicComplex_norm_lt {f : ℚ_[p][X]} {σ : ℝ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (padicRealValuation p)) σ l u) :
    ((f.map (algebraMap ℚ_[p] ℂ_[p])).roots.filter fun α ↦ ‖α‖ < (p : ℝ) ^ σ).card = l :=
  card_filter_roots_map_norm_lt (padicRealValuation p)
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    (fun _ ↦ norm_eq_rpow_neg_padicRealValuation)
    (IsAlgClosed.splits (f.map (algebraMap ℚ_[p] ℂ_[p]))) hface

/-- For any $`f : \mathbb{Q}_p[X]`, the right endpoint {lean}`u` of the finite face of slope
{lean}`σ` of {lean}`f.newtonPolygon (padicRealValuation p)` counts the roots $`\alpha` of {lean}`f`
in $`\mathbb{C}_p` in the closed ball $`\|\alpha\| \le p^{\sigma}`, counted with multiplicity and
including zero. -/
theorem card_filter_roots_map_padicComplex_norm_le {f : ℚ_[p][X]} {σ : ℝ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (padicRealValuation p)) σ l u) :
    ((f.map (algebraMap ℚ_[p] ℂ_[p])).roots.filter fun α ↦ ‖α‖ ≤ (p : ℝ) ^ σ).card = u :=
  card_filter_roots_map_norm_le (padicRealValuation p)
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    (fun _ ↦ norm_eq_rpow_neg_padicRealValuation)
    (IsAlgClosed.splits (f.map (algebraMap ℚ_[p] ℂ_[p]))) hface

/-- For any $`f : \mathbb{Q}_p[X]`, the width $`u - l` of the finite face of slope {lean}`σ` of
{lean}`f.newtonPolygon (padicRealValuation p)` counts the roots $`\alpha` of {lean}`f` in
$`\mathbb{C}_p` on the sphere $`\|\alpha\| = p^{\sigma}`, counted with multiplicity. -/
theorem card_filter_roots_map_padicComplex_norm_eq {f : ℚ_[p][X]} {σ : ℝ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon (padicRealValuation p)) σ l u) :
    ((f.map (algebraMap ℚ_[p] ℂ_[p])).roots.filter fun α ↦ ‖α‖ = (p : ℝ) ^ σ).card = u - l :=
  card_filter_roots_map_norm_eq (padicRealValuation p)
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)
    (fun _ ↦ norm_eq_rpow_neg_padicRealValuation)
    (IsAlgClosed.splits (f.map (algebraMap ℚ_[p] ℂ_[p]))) hface

/-! ### Roots of powers of $`p`: $`X^n - C (p^m)` -/

/-- For $`n : \mathbb{N}` and $`m : \mathbb{Z}`, the polynomial $`X^n - C (p^m)` over
$`\mathbb{C}_p` has {lean}`n` finite slopes with respect to {lean}`PadicComplex.realValuation p`,
all equal to $`-(m : \mathbb{R}) / n`. For $`n = 3` and $`m = 1`, $`X^3 - C p` has three finite
slopes equal to $`-1 / 3`. -/
theorem newtonSlopes_realValuation_X_pow_sub_C_zpow_p (n : ℕ) (m : ℤ) :
    ((X : ℂ_[p][X]) ^ n - C ((p : ℂ_[p]) ^ m)).newtonSlopes (PadicComplex.realValuation p) =
      Multiset.replicate n (-(m : ℝ) / n) := by
  have hval : PadicComplex.realValuation p ((p : ℂ_[p]) ^ m) = ((m : ℝ) : WithTop ℝ) := by
    simpa using PadicComplex.realValuation_eq_of_pow_eq_zpow zero_lt_one
      (pow_one ((p : ℂ_[p]) ^ m))
  have hc : PadicComplex.realValuation p ((p : ℂ_[p]) ^ m) ≠ ⊤ := hval ▸ WithTop.coe_ne_top
  rw [newtonSlopes_X_pow_sub_C (PadicComplex.realValuation p) n hc, hval, WithTop.untop₀_coe]

end Polynomial
