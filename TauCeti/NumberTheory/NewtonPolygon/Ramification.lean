/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import TauCeti.NumberTheory.NewtonPolygon.Factorization
public import TauCeti.NumberTheory.NewtonPolygon.Roots
public import TauCeti.RingTheory.Valuation.Denominator
public import TauCeti.RingTheory.Valuation.Discrete.HasExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramification forced by the slopes of a Newton polygon

Let $`v` be a real additive valuation on a field $`K` and $`w` a real additive valuation on an
extension field $`L` restricting to $`v`. If every finite slope of a polynomial $`f` over $`K`
equals the rational number $`q`, every nonzero root $`\alpha` of $`f` in $`L` has valuation
$`w \alpha = -q`, by {name}`Polynomial.addValuation_eq_neg_of_forall_mem_newtonSlopes_eq`. The
denominator of $`q` therefore constrains the arithmetic of $`L`:

* if $`e \cdot w` takes integer values on the nonzero elements of $`L`, as for the integral
  normalisation of $`L` when $`e` is the ramification index, then $`\operatorname{den}(q) \mid e`;
* if $`v` takes integer values on the nonzero elements of $`K` and $`L/K` is finite, then
  $`\operatorname{den}(q) \le [L : K]`, the bound complementing $`e \le [L : K]`.

When $`v`, a {name}`Valuation` on $`K` with values in $`\Gamma_K`, is a rank-one discrete valuation
and $`w`, a {name}`Valuation` on $`L` with values in $`\Gamma_L`, extends $`v`
({name}`Valuation.HasExtension` of $`v` and $`w`), any pure polynomial over $`K` of rational slope
$`q` for {name}`Valuation.normalizedRealAddVal` of $`v` with a nonzero root in $`L` satisfies
$`\operatorname{den}(q)` divides {name}`Valuation.ramificationIdx` of $`w` over $`K` (via the
base-normalized real additive valuation {name}`Valuation.realAddValOver` of $`w` over $`K` whenever
$`w` is rank-one discrete, and trivially when $`\operatorname{ramificationIdx}(w, K) = 0`). When in
addition $`L / K` is finite ({name}`FiniteDimensional` $`K` $`L`) and
$`[L : K] \le \operatorname{den}(q)`, we obtain total ramification
$`\operatorname{ramificationIdx}(w, K) = [L : K]`.

The minimal polynomial of a nonzero algebraic element is a nonzero polynomial with that element as a
root, so the same conclusions hold when it is pure. No completeness of $`K` and no hypothesis on the
residue field is used. For instance, $`X^p - p` has the single slope $`-1 / p`, so any finite
extension of $`\mathbb{Q}_p` containing a $`p`-th root of $`p` has ramification index divisible by
$`p`.

## Main results

* {forward}`Polynomial.den_dvd_of_forall_mem_newtonSlopes_eq`: the denominator of the slope of a
  pure polynomial with a nonzero root in $`L` divides the ramification index.
* {forward}`Polynomial.den_le_finrank_of_forall_mem_newtonSlopes_eq`: that denominator is at most
  $`[L : K]`.
* {forward}`minpoly.den_dvd_of_forall_mem_newtonSlopes_eq` and
  {forward}`minpoly.den_le_finrank_of_forall_mem_newtonSlopes_eq`: the same divisibility and degree
  bound for a pure minimal polynomial.
* {forward}`Polynomial.den_dvd_ramificationIdx_of_forall_mem_newtonSlopes_eq`,
  {forward}`Polynomial.ramificationIdx_eq_finrank_of_forall_mem_newtonSlopes_eq`,
  {forward}`minpoly.den_dvd_ramificationIdx_of_forall_mem_newtonSlopes_eq`, and
  {forward}`minpoly.ramificationIdx_eq_finrank_of_forall_mem_newtonSlopes_eq`: intrinsic versions
  for valuations extending a rank-one discrete valuation and {name}`Valuation.ramificationIdx`.
* {forward}`Polynomial.IsPureSlopeFactorization.den_dvd_of_aeval_eq_zero` and
  {forward}`Polynomial.IsPureSlopeFactorization.den_dvd_ramificationIdx_of_aeval_eq_zero`:
  ramification divisibility for a root of a rational-slope factor $`g(q)` of a pure slope
  factorisation.

## References

* J. Neukirch, _Algebraic Number Theory_, Grundlehren 322, Springer, 1999, Chapter II, §6.
* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter IV §3.
-/

public section

section AddValuation

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {v : AddValuation K (WithTop ℝ)}
  {w : AddValuation L (WithTop ℝ)}

namespace Polynomial

/-- A nonzero root in {lean}`L` of a polynomial over {lean}`K` all of whose finite slopes equal
{lean}`q` has valuation $`-q`. -/
private theorem addValuation_eq_neg_ratCast (hw : ∀ x, w (algebraMap K L x) = v x) {f : K[X]}
    (hf : f ≠ 0) {q : ℚ} (hq : ∀ m ∈ f.newtonSlopes v, m = q) {α : L} (hα : α ≠ 0)
    (hroot : aeval α f = 0) : w α = (((-q : ℚ) : ℝ) : WithTop ℝ) := by
  rw [Rat.cast_neg]
  exact addValuation_eq_neg_of_forall_mem_newtonSlopes_eq (fun x ↦ w.top_iff.mp)
    (algebraMap K L) hw ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr hf) hq hα
    (by rwa [IsRoot, eval_map_algebraMap])

/-- *The slope denominator of a pure polynomial divides the ramification index.* Let {lean}`w` on
{lean}`L` restrict to {lean}`v` on {lean}`K`, and let $`e \cdot w` take integer values on the
nonzero elements of {lean}`L`. If every finite slope of a nonzero $`f : K[X]` equals {lean}`q` and
{lean}`f` has a nonzero root in {lean}`L`, then {lean}`q.den ∣ e`. -/
theorem den_dvd_of_forall_mem_newtonSlopes_eq (hw : ∀ x, w (algebraMap K L x) = v x) {e : ℕ}
    (hL : ∀ y : L, y ≠ 0 → ∃ n : ℤ, w y = ((n / e : ℝ) : WithTop ℝ)) {f : K[X]} (hf : f ≠ 0)
    {q : ℚ} (hq : ∀ m ∈ f.newtonSlopes v, m = q) {α : L} (hα : α ≠ 0)
    (hroot : aeval α f = 0) : q.den ∣ e := by
  simpa using AddValuation.den_dvd_of_map_eq_ratCast hL
    (addValuation_eq_neg_ratCast hw hf hq hα hroot)

/-- *The slope denominator of a pure polynomial is at most the degree.* Let {lean}`w` on a finite
extension {lean}`L` restrict to a valuation {lean}`v` on {lean}`K` taking integer values on nonzero
elements. If every finite slope of a nonzero $`f : K[X]` equals {lean}`q` and {lean}`f` has a
nonzero root in {lean}`L`, then $`\operatorname{den}(q) \le [L : K]`. -/
theorem den_le_finrank_of_forall_mem_newtonSlopes_eq [FiniteDimensional K L]
    (hint : ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    (hw : ∀ x, w (algebraMap K L x) = v x) {f : K[X]} (hf : f ≠ 0) {q : ℚ}
    (hq : ∀ m ∈ f.newtonSlopes v, m = q) {α : L} (hα : α ≠ 0) (hroot : aeval α f = 0) :
    q.den ≤ Module.finrank K L := by
  simpa using AddValuation.den_le_finrank_of_map_eq_ratCast hint hw
    (addValuation_eq_neg_ratCast hw hf hq hα hroot)

end Polynomial

namespace minpoly

/-- *The slope denominator of a pure minimal polynomial divides the ramification index.* Let
{lean}`w` on {lean}`L` restrict to {lean}`v` on {lean}`K`, and let $`e \cdot w` take integer values
on the nonzero elements of {lean}`L`. If $`\alpha \in L` is nonzero and integral over {lean}`K` and
every finite slope of its minimal polynomial equals {lean}`q`, then {lean}`q.den ∣ e`. -/
theorem den_dvd_of_forall_mem_newtonSlopes_eq (hw : ∀ x, w (algebraMap K L x) = v x) {e : ℕ}
    (hL : ∀ y : L, y ≠ 0 → ∃ n : ℤ, w y = ((n / e : ℝ) : WithTop ℝ)) {α : L} (hα : α ≠ 0)
    (hαK : IsIntegral K α) {q : ℚ} (hq : ∀ m ∈ (minpoly K α).newtonSlopes v, m = q) :
    q.den ∣ e :=
  Polynomial.den_dvd_of_forall_mem_newtonSlopes_eq hw hL (minpoly.ne_zero hαK) hq hα
    (minpoly.aeval K α)

/-- *The slope denominator of a pure minimal polynomial is at most the degree.* Let {lean}`w` on a
finite extension {lean}`L` restrict to a valuation {lean}`v` on {lean}`K` taking integer values on
nonzero elements. If $`\alpha \in L` is nonzero and every finite slope of its minimal polynomial
equals {lean}`q`, then $`\operatorname{den}(q) \le [L : K]`. -/
theorem den_le_finrank_of_forall_mem_newtonSlopes_eq [FiniteDimensional K L]
    (hint : ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    (hw : ∀ x, w (algebraMap K L x) = v x) {α : L} (hα : α ≠ 0) {q : ℚ}
    (hq : ∀ m ∈ (minpoly K α).newtonSlopes v, m = q) : q.den ≤ Module.finrank K L :=
  Polynomial.den_le_finrank_of_forall_mem_newtonSlopes_eq hint hw
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)) hq hα (minpoly.aeval K α)

end minpoly

end AddValuation

section DiscreteValuation

variable {K L ΓK ΓL : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]

namespace Polynomial

/-- *Pure Newton slopes force ramification of discrete valuations.* Let {lean}`w` be a valuation on
{lean}`L` extending a rank-one discrete valuation {lean}`v` on {lean}`K`. If every finite slope of a
nonzero $`f : K[X]` with respect to {lean}`v.normalizedRealAddVal` equals {lean}`q` and {lean}`f`
has a nonzero root in {lean}`L`, then {lean}`q.den ∣ w.ramificationIdx K`. -/
theorem den_dvd_ramificationIdx_of_forall_mem_newtonSlopes_eq
    (v : Valuation K ΓK) [v.IsRankOneDiscrete] (w : Valuation L ΓL) [v.HasExtension w] {f : K[X]}
    (hf : f ≠ 0) {q : ℚ} (hq : ∀ m ∈ f.newtonSlopes v.normalizedRealAddVal, m = q) {α : L}
    (hα : α ≠ 0) (hroot : aeval α f = 0) : q.den ∣ w.ramificationIdx K := by
  rcases eq_or_ne (w.ramificationIdx K) 0 with he | he
  · exact he ▸ dvd_zero _
  · have : ((w.comap (algebraMap K L)).valueGroup).IsFiniteRelIndex w.valueGroup :=
      w.ramificationIdx_ne_zero_iff.mp he
    have := Valuation.IsRankOneDiscrete.of_isFiniteRelIndex v w
    exact den_dvd_of_forall_mem_newtonSlopes_eq (Valuation.realAddValOver_algebraMap v w)
      (fun _ hy ↦ w.exists_div_ramificationIdx_realAddValOver hy) hf hq hα hroot

/-- *Criterion for total ramification from a pure Newton polygon.* In a finite extension $`L / K`
with a valuation {lean}`w` extending a rank-one discrete valuation {lean}`v` on {lean}`K`, if a
nonzero $`f : K[X]` is pure of rational slope {lean}`q` for {lean}`v.normalizedRealAddVal`, has a
nonzero root in {lean}`L`, and satisfies {lean}`Module.finrank K L ≤ q.den`, then
{lean}`w.ramificationIdx K = Module.finrank K L`. -/
theorem ramificationIdx_eq_finrank_of_forall_mem_newtonSlopes_eq [FiniteDimensional K L]
    (v : Valuation K ΓK) [v.IsRankOneDiscrete] (w : Valuation L ΓL) [v.HasExtension w]
    {f : K[X]} (hf : f ≠ 0) {q : ℚ} (hq : ∀ m ∈ f.newtonSlopes v.normalizedRealAddVal, m = q)
    {α : L} (hα : α ≠ 0) (hroot : aeval α f = 0) (hdeg : Module.finrank K L ≤ q.den) :
    w.ramificationIdx K = Module.finrank K L :=
  w.ramificationIdx_eq_finrank_of_dvd
    (den_dvd_ramificationIdx_of_forall_mem_newtonSlopes_eq v w hf hq hα hroot) hdeg

end Polynomial

namespace minpoly

/-- For a valuation {lean}`w` on {lean}`L` extending a rank-one discrete valuation {lean}`v` on
{lean}`K`, if $`\alpha \in L` is nonzero and integral over {lean}`K` and every finite slope of
{lean}`minpoly K α` for {lean}`v.normalizedRealAddVal` equals {lean}`q`, then
{lean}`q.den ∣ w.ramificationIdx K`. -/
theorem den_dvd_ramificationIdx_of_forall_mem_newtonSlopes_eq
    (v : Valuation K ΓK) [v.IsRankOneDiscrete] (w : Valuation L ΓL) [v.HasExtension w] {α : L}
    (hα : α ≠ 0) (hαK : IsIntegral K α) {q : ℚ}
    (hq : ∀ m ∈ (minpoly K α).newtonSlopes v.normalizedRealAddVal, m = q) :
    q.den ∣ w.ramificationIdx K :=
  Polynomial.den_dvd_ramificationIdx_of_forall_mem_newtonSlopes_eq v w (minpoly.ne_zero hαK) hq hα
    (minpoly.aeval K α)

/-- In a finite extension $`L / K` with {lean}`w` extending a rank-one discrete valuation {lean}`v`
on {lean}`K`, if $`\alpha \in L` is nonzero and {lean}`minpoly K α` is pure of rational slope
{lean}`q` with {lean}`Module.finrank K L ≤ q.den`, then
{lean}`w.ramificationIdx K = Module.finrank K L`. -/
theorem ramificationIdx_eq_finrank_of_forall_mem_newtonSlopes_eq [FiniteDimensional K L]
    (v : Valuation K ΓK) [v.IsRankOneDiscrete] (w : Valuation L ΓL) [v.HasExtension w]
    {α : L} (hα : α ≠ 0) {q : ℚ}
    (hq : ∀ m ∈ (minpoly K α).newtonSlopes v.normalizedRealAddVal, m = q)
    (hdeg : Module.finrank K L ≤ q.den) :
    w.ramificationIdx K = Module.finrank K L :=
  Polynomial.ramificationIdx_eq_finrank_of_forall_mem_newtonSlopes_eq v w
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)) hq hα (minpoly.aeval K α) hdeg

end minpoly

end DiscreteValuation

section PureSlopeFactorization

namespace Polynomial.IsPureSlopeFactorization

/-- If {lean}`g` is a pure slope factorisation of $`f : K[X]` for {lean}`v`, {lean}`w` on an
extension $`L / K` restricts to {lean}`v` with $`e \cdot w` integer-valued on the nonzero elements
of {lean}`L`, and $`\alpha : L` is a root of the slope-{lean}`q` factor {lean}`g q`, then
{lean}`q.den ∣ e`. -/
theorem den_dvd_of_aeval_eq_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {v : AddValuation K (WithTop ℝ)} {w : AddValuation L (WithTop ℝ)}
    (hw : ∀ x, w (algebraMap K L x) = v x) {e : ℕ}
    (hL : ∀ y : L, y ≠ 0 → ∃ n : ℤ, w y = ((n / e : ℝ) : WithTop ℝ)) {f : K[X]} {g : ℝ → K[X]}
    (hg : f.IsPureSlopeFactorization v g) {q : ℚ} {α : L} (hroot : aeval α (g q) = 0) :
    q.den ∣ e :=
  Polynomial.den_dvd_of_forall_mem_newtonSlopes_eq hw hL (hg.apply_ne_zero q)
    (hg.newtonSlopes_eq q) (hg.ne_zero_of_aeval_eq_zero hroot) hroot

/-- If {lean}`g` is a pure slope factorisation of $`f : K[X]` for {lean}`v.normalizedRealAddVal`,
{lean}`w` on an extension $`L / K` extends the rank-one discrete valuation {lean}`v`, and
$`\alpha : L` is a root of the slope-{lean}`q` factor {lean}`g q`, then
{lean}`q.den ∣ w.ramificationIdx K`. -/
theorem den_dvd_ramificationIdx_of_aeval_eq_zero {K L ΓK ΓL : Type*} [Field K] [Field L]
    [Algebra K L] [LinearOrderedCommGroupWithZero ΓK] [LinearOrderedCommGroupWithZero ΓL]
    (v : Valuation K ΓK) [v.IsRankOneDiscrete] (w : Valuation L ΓL) [v.HasExtension w] {f : K[X]}
    {g : ℝ → K[X]} (hg : f.IsPureSlopeFactorization v.normalizedRealAddVal g) {q : ℚ} {α : L}
    (hroot : aeval α (g q) = 0) : q.den ∣ w.ramificationIdx K :=
  Polynomial.den_dvd_ramificationIdx_of_forall_mem_newtonSlopes_eq v w (hg.apply_ne_zero q)
    (hg.newtonSlopes_eq q) (hg.ne_zero_of_aeval_eq_zero hroot) hroot

end Polynomial.IsPureSlopeFactorization

end PureSlopeFactorization

end
