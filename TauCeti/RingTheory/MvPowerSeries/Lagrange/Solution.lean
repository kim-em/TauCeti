/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Lagrange.Solution
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# The solution of $`f_i = X_i \varphi_i(f)` in several variables

Let $`R` be a commutative ring and $`\varphi = (\varphi_i)` a family of power series over $`R`,
where both the variables and the members of the family are indexed by $`\sigma`. There is a unique
family $`f = (f_i)` of power series with $`f_i = X_i \varphi_i(f)` for every $`i`: the map
$`f \mapsto (X_i \varphi_i(f))_i` raises the order of differences by one, so its iterates from $`0`
stabilize in every total degree. This file defines that family,
{forward}`MvPowerSeries.lagrangeSolution` of $`\varphi`, as the limit of the iterates, and proves
that it solves the equations and is their only solution. It is the family whose coefficients are
given by the Lagrange–Good formula.

No hypothesis on $`\varphi` is needed, and $`\sigma` may be infinite: the factors $`X_i` ensure that
only finitely many $`f_i` contain a given monomial, so that $`f` can be substituted into any power
series ({forward}`MvPowerSeries.HasSubst.lagrangeSolution`).

## Main definitions

* {forward}`MvPowerSeries.lagrangeSolution` of $`\varphi`:
  the unique family $`f` with $`f_i = X_i \varphi_i(f)`.

## Main results

* {forward}`MvPowerSeries.lagrangeSolution_eq`, {forward}`MvPowerSeries.eq_lagrangeSolution`,
  {forward}`MvPowerSeries.existsUnique_eq_X_mul_subst`: existence and uniqueness.
* {forward}`MvPowerSeries.coeff_lagrangeSolution`: the coefficients of total degree $`n` are those
  of the $`(n + 1)`-st iterate of $`f \mapsto (X_i \varphi_i(f))_i` from $`0`.
* {forward}`MvPowerSeries.constantCoeff_lagrangeSolution`: the solution has zero constant
  coefficients.
* {forward}`MvPowerSeries.map_lagrangeSolution`: compatibility with ring homomorphisms.
* {forward}`MvPowerSeries.lagrangeSolution_unit`: in one variable, the solution is
  {name}`PowerSeries.lagrangeSolution`.

## References

* I. P. Goulden and D. M. Jackson, _Combinatorial Enumeration_, Wiley, 1983, Theorem 1.2.9, p. 21.
* I. J. Good, *Generalizations to several variables of Lagrange's expansion, with applications
  to stochastic processes*, Proc. Cambridge Philos. Soc. 56 (1960), 367–380.

Existence and uniqueness are adapted from B. Braams,
[lean-COMB](https://github.com/bjbraams/lean-COMB) ({url}`https://github.com/bjbraams/lean-COMB`),
file COMB/LagrangeInversion/MultivariateExistence.lean.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- The unique family $`f` with $`f_i = X_i \varphi_i(f)` for every $`i`, for an arbitrary family
{lean}`φ`. The coefficient of $`X^e` in $`f_i` is that of the $`(|e| + 1)`-st iterate of
$`f \mapsto (X_i \varphi_i(f))_i` from $`0`, which agrees with all later iterates in total degrees
at most $`|e|`. -/
noncomputable def lagrangeSolution (φ : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun i e ↦ coeff e
    ((fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[e.degree + 1] 0 i)

/-- The coefficient of $`X^e` in the solution is that of the $`(|e| + 1)`-st iterate of
$`f \mapsto (X_i \varphi_i(f))_i` from $`0`. -/
theorem coeff_lagrangeSolution (φ : σ → MvPowerSeries σ R) (i : σ) (e : σ →₀ ℕ) :
    coeff e (lagrangeSolution φ i) =
      coeff e ((fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[e.degree + 1]
        0 i) := by
  rw [coeff_apply, lagrangeSolution]

/-- In every iterate of $`f \mapsto (X_i \varphi_i(f))_i` from $`0`, the {lean}`i`-th component is
divisible by $`X_i`. -/
private theorem X_dvd_iterate (φ : σ → MvPowerSeries σ R) (n : ℕ) (i : σ) :
    X i ∣ (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact dvd_mul_right _ _

/-- If $`X_i` divides $`a_i` and $`b_i`, and $`a_i - b_i` has order at least {lean}`n` for every
{lean}`i`, then $`X_i \varphi_i(a) - X_i \varphi_i(b)` has order at least $`n + 1`. -/
private theorem le_order_X_mul_subst_sub (φ : σ → MvPowerSeries σ R) {a b : σ → MvPowerSeries σ R}
    (ha : ∀ i, X i ∣ a i) (hb : ∀ i, X i ∣ b i) {n : ℕ} (hab : ∀ i, (n : ℕ∞) ≤ (a i - b i).order)
    (i : σ) : ((n + 1 : ℕ) : ℕ∞) ≤ (X i * (φ i).subst a - X i * (φ i).subst b).order := by
  have ha' : HasSubst a := .of_X_dvd ha
  have hb' : HasSubst b := .of_X_dvd hb
  -- removing the constant term of `φᵢ` does not change the difference
  have h := le_order_subst_sub_subst (H := φ i - C (constantCoeff (φ i))) (k := 1)
    (by simp [one_le_order_iff_constCoeff_eq_zero]) ha' hb'
    (fun j ↦ X_dvd_iff.mp (ha j) 0 rfl) (fun j ↦ X_dvd_iff.mp (hb j) 0 rfl) hab
  rw [subst_sub ha', subst_sub hb', subst_C, subst_C, sub_sub_sub_cancel_right,
    Nat.add_sub_cancel] at h
  rw [← mul_sub, add_comm, Nat.cast_add, Nat.cast_one]
  exact (add_le_add (one_le_order_iff_constCoeff_eq_zero.mpr (constantCoeff_X i)) h).trans
    le_order_mul

/-- Consecutive iterates of $`f \mapsto (X_i \varphi_i(f))_i` from $`0` agree in total degrees below
the index of the first one. -/
private theorem le_order_iterate_succ_sub (φ : σ → MvPowerSeries σ R) (n : ℕ) (i : σ) :
    (n : ℕ∞) ≤ ((fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n + 1] 0 i -
      (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i).order := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using
      le_order_X_mul_subst_sub φ (X_dvd_iterate φ (n + 1)) (X_dvd_iterate φ n) ih i

/-- A family of series that agrees with every $`n`-th iterate in total degrees below $`n` is the
solution. -/
private theorem eq_lagrangeSolution_of_forall_le_order {φ f : σ → MvPowerSeries σ R}
    (h : ∀ (n : ℕ) i, (n : ℕ∞) ≤
      (f i - (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i).order) :
    f = lagrangeSolution φ := by
  ext i e
  rw [coeff_lagrangeSolution, ← sub_eq_zero, ← map_sub]
  exact coeff_of_lt_order ((h (e.degree + 1) i).trans_lt' (by exact_mod_cast Nat.lt_add_one _))

/-- The solution agrees with the {lean}`n`-th iterate in total degrees below {lean}`n`. -/
private theorem le_order_lagrangeSolution_sub (φ : σ → MvPowerSeries σ R) (n : ℕ) (i : σ) :
    (n : ℕ∞) ≤ (lagrangeSolution φ i -
      (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i).order := by
  choose f hf using fun i ↦ exists_forall_le_order_sub
    (f := fun n ↦ (fun f : σ → MvPowerSeries σ R ↦ fun j ↦ X j * (φ j).subst f)^[n] 0 i)
    fun n ↦ le_order_iterate_succ_sub φ n i
  rw [← eq_lagrangeSolution_of_forall_le_order fun n i ↦ hf i n]
  exact hf i n

/-- The {lean}`i`-th component of the solution is divisible by $`X_i`. -/
theorem X_dvd_lagrangeSolution (φ : σ → MvPowerSeries σ R) (i : σ) :
    X i ∣ lagrangeSolution φ i := by
  refine X_dvd_iff.mpr fun e he ↦ ?_
  rw [coeff_lagrangeSolution]
  exact X_dvd_iff.mp (X_dvd_iterate φ _ i) e he

/-- The solution has zero constant coefficients. -/
@[simp]
theorem constantCoeff_lagrangeSolution (φ : σ → MvPowerSeries σ R) (i : σ) :
    constantCoeff (lagrangeSolution φ i) = 0 :=
  X_dvd_iff.mp (X_dvd_lagrangeSolution φ i) 0 rfl

/-- The solution can be substituted into any power series, also when there are infinitely many
variables. -/
@[simp]
theorem HasSubst.lagrangeSolution (φ : σ → MvPowerSeries σ R) : HasSubst (lagrangeSolution φ) :=
  .of_X_dvd (X_dvd_lagrangeSolution φ)

/-- *Existence* (Goulden–Jackson, Theorem 1.2.9): the solution satisfies $`f_i = X_i \varphi_i(f)`.
-/
theorem lagrangeSolution_eq (φ : σ → MvPowerSeries σ R) (i : σ) :
    lagrangeSolution φ i = X i * (φ i).subst (lagrangeSolution φ) := by
  refine congrFun (Eq.symm (eq_lagrangeSolution_of_forall_le_order
    (f := fun i ↦ X i * (φ i).subst (lagrangeSolution φ)) fun n i ↦ ?_)) i
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact le_order_X_mul_subst_sub φ (X_dvd_lagrangeSolution φ) (X_dvd_iterate φ n)
      (le_order_lagrangeSolution_sub φ n) i

/-- *Uniqueness*: every family {lean}`f` with $`f_i = X_i \varphi_i(f)` for every $`i` is the
solution. Such a family has zero constant coefficients, because of the factors $`X_i`. -/
theorem eq_lagrangeSolution {φ f : σ → MvPowerSeries σ R}
    (h : ∀ i, f i = X i * (φ i).subst f) : f = lagrangeSolution φ := by
  refine eq_lagrangeSolution_of_forall_le_order fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', h i]
    exact le_order_X_mul_subst_sub φ (fun j ↦ h j ▸ dvd_mul_right _ _) (X_dvd_iterate φ n) ih i

/-- For every family {lean}`φ` of power series there is a unique family $`f` such that
$`f_i = X_i \varphi_i(f)` for every $`i`. -/
theorem existsUnique_eq_X_mul_subst (φ : σ → MvPowerSeries σ R) :
    ∃! f : σ → MvPowerSeries σ R, ∀ i, f i = X i * (φ i).subst f :=
  ⟨lagrangeSolution φ, lagrangeSolution_eq φ, fun _ h ↦ eq_lagrangeSolution h⟩

/-- The solution commutes with changes of coefficient ring. -/
theorem map_lagrangeSolution {S : Type*} [CommRing S] (g : R →+* S) (φ : σ → MvPowerSeries σ R)
    (i : σ) : map g (lagrangeSolution φ i) = lagrangeSolution (fun j ↦ map g (φ j)) i := by
  refine congrFun (eq_lagrangeSolution (f := fun i ↦ map g (lagrangeSolution φ i)) fun i ↦ ?_) i
  conv_lhs => rw [lagrangeSolution_eq φ i]
  rw [map_mul, map_X, map_subst (.lagrangeSolution φ)]

/-- In one variable, the solution is that of the single equation $`f = X \varphi(f)`. -/
@[simp]
theorem lagrangeSolution_unit (φ : Unit → PowerSeries R) (i : Unit) :
    lagrangeSolution φ i = PowerSeries.lagrangeSolution (φ i) := by
  -- `R⟦X⟧` is `MvPowerSeries Unit R`, with its variable `X ()` and its substitution
  refine PowerSeries.eq_lagrangeSolution ?_
  rw [PowerSeries.subst_def]
  exact lagrangeSolution_eq φ i

end MvPowerSeries
