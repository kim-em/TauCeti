/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Analysis.Normed.Field.Completion
public import TauCeti.Topology.Algebra.UniformMulAction
public import TauCeti.Topology.MetricSpace.IsometricSMul

import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.Data.Nat.Choose.Factorization
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.MetricSpace.Ultra.Completion
import TauCeti.Topology.MetricSpace.Ultra.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The Ax–Sen lemma and the Ax–Sen–Tate theorem

Let $`E` be an algebraically closed field of characteristic zero with an ultrametric norm, algebraic
over a subfield $`F`, such that every $`F`-automorphism of $`E` is an isometry, and let $`p` be a
prime with $`\|p\| < 1` in $`E`. The *Ax–Sen lemma* says that an element $`\alpha \in E` all of
whose $`F`-conjugates are close to $`\alpha` is close to an element of $`F`: if
$`\|\sigma \alpha - \alpha\| \le r` for every $`\sigma \in \operatorname{Gal}(E/F)`, then some
$`a \in F` satisfies

$`\|\alpha - a\| \le \|p\|^{-p / (p - 1)^2} \cdot r`.

In additive notation, with $`v(p) = 1`, this is
$`v(\alpha - a) \ge \Delta_F(\alpha) - p / (p - 1)^2` for
$`\Delta_F(\alpha) = \inf_{\sigma} v(\sigma \alpha - \alpha)`. The constant depends only on $`p`,
not on the degree of $`\alpha`.

The proof is Ax's induction on the degree $`n` of $`\alpha` over $`F`. For $`0 < d < n`, the $`d`-th
Hasse derivative $`Q` of the minimal polynomial $`P` of $`\alpha` has coefficients in $`F`, degree
$`n - d` and leading coefficient $`\binom{n}{d}`. Its value at $`\alpha` is the coefficient of
$`Y^d` in $`P(\alpha + Y) = \prod (Y - (\alpha_i - \alpha))`, a signed elementary symmetric function
of the differences $`\alpha_i - \alpha` of the conjugates $`\alpha_i` of $`\alpha`, so
$`\|Q(\alpha)\| \le r^{n - d}`. Factoring $`Q` over $`E` shows that some root $`\beta` of $`Q`, of
degree at most $`n - d` over $`F`, satisfies
$`\|\binom{n}{d}\| \cdot \|\alpha - \beta\|^{n - d} \le r^{n - d}`, and the conjugates of $`\beta`
are as close to $`\beta` as those of $`\alpha` are to $`\alpha`, up to $`\|\alpha - \beta\|`.

* If $`n` is not a power of $`p`, take $`d = p^v` for $`v` the exponent of $`p` in $`n`; then $`p`
  does not divide $`\binom{n}{d}`, which has norm one, so $`\|\alpha - \beta\| \le r` with no loss.
* If $`n = p^k` with $`k \ge 1`, take $`d = p^{k - 1}`; then $`\binom{n}{d}` is exactly divisible by
  $`p`, and $`\|\alpha - \beta\| \le \|p\|^{-1 / (p^{k - 1} (p - 1))} \cdot r`.

Along the induction the degree drops below each power $`p^k` at most once, so the total loss is
at most $`\sum_{k \ge 1} 1 / (p^{k - 1} (p - 1)) = p / (p - 1)^2`.

*The Ax–Sen–Tate theorem* follows: the elements of the completion {forward_lean}`Ê` of $`E` fixed by
$`\operatorname{Gal}(E/F)` form the closure of $`F` in {forward_lean}`Ê`. A fixed point
$`x \in \hat{E}` is approximated by some $`y \in E` with $`\|x - y\| \le \delta`; every $`\sigma` is
an isometry fixing $`x`, so $`\|\sigma y - y\| \le \delta`, and the Ax–Sen lemma gives $`a \in F`
with $`\|y - a\| \le C \delta` for a constant $`C` depending only on $`p`. Conversely the fixed
points form a closed set, by continuity of the action, which contains $`F`. By infinite Galois
theory the group $`\operatorname{Gal}(E/L)`, with $`L` the fixed field of a subgroup $`H` of
$`\operatorname{Gal}(E/F)`, is the closure of $`H`; as stabilizers are closed, $`H` and its closure
have the same fixed points, so the theorem also computes the fixed points of every subgroup. When
$`F` is finite-dimensional over a complete field, it is closed in {forward_lean}`Ê`, and the fixed
points are exactly $`F`. For $`E` an algebraic closure of $`\mathbb{Q}_p` this is the Ax–Sen–Tate
theorem for $`\mathbb{C}_p` ({module -checked}`TauCeti.NumberTheory.Padics.Complex.FixedPoints`).

## Main results

* {forward}`TauCeti.exists_norm_sub_algebraMap_le_of_forall_norm_smul_sub_le`: the Ax–Sen lemma.
* {forward}`TauCeti.fixedPoints_algEquiv_completion_eq_closure`: the fixed points of
  $`\operatorname{Gal}(E/F)` in the completion of $`E` are the closure of $`F`.
* {forward}`TauCeti.fixedPoints_completion_eq_closure_fixedField`: the fixed points of a subgroup
  $`H` of $`\operatorname{Gal}(E/F)` are the closure of the fixed field of $`H`.
* {forward}`TauCeti.completionFixedSubalgebraEquiv`: the isometric algebra equivalence between the
  completed fixed field and the fixed subalgebra in the completed ambient field.
* {forward}`TauCeti.fixedPoints_algEquiv_completion_eq_range`: for $`F` finite-dimensional over a
  complete field, the fixed points of $`\operatorname{Gal}(E/F)` are $`F`.

The estimates on Hasse derivatives near the roots of a split polynomial used in the induction are
{name}`Polynomial.Monic.norm_eval_hasseDeriv_le` and
{name}`Polynomial.Monic.exists_isRoot_hasseDeriv_norm_sub_le`, in
{module}`TauCeti.Analysis.Polynomial.Ultra`.

## References

* J. Ax, _Zeros of polynomials over local fields — the Galois action_, J. Algebra 15 (1970),
  417–428.
* J. Tate, _p-divisible groups_, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.
* J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois representations_, §4.1.1,
  Proposition 4.3 (the Ax–Sen lemma) and its proof, and §4.1.2, Proposition 4.9.
* O. Brinon and B. Conrad, _CMI summer school notes on p-adic Hodge theory_ (2009), §2.1,
  Proposition 2.1.2.
-/

public section

open Polynomial

namespace TauCeti

section Exponent

/-- The loss in the Ax–Sen lemma for elements of degree at most {lean}`n`, in additive
normalization: $`\sum_{j < \log_p n} 1 / ((p - 1) p^j)`, one term for each power $`p^{j + 1} \le n`.
-/
private noncomputable def axSenExponent (p n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.log p n), 1 / ((p - 1 : ℝ) * p ^ j)

variable {p : ℕ} (hp : p.Prime)
include hp

private theorem axSenExponent_term_nonneg (j : ℕ) : 0 ≤ 1 / ((p - 1 : ℝ) * p ^ j) := by
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  positivity

private theorem axSenExponent_nonneg (n : ℕ) : 0 ≤ axSenExponent p n :=
  Finset.sum_nonneg fun j _ ↦ axSenExponent_term_nonneg hp j

private theorem axSenExponent_mono {m n : ℕ} (h : m ≤ n) : axSenExponent p m ≤ axSenExponent p n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.log_mono_right h))
    fun j _ _ ↦ axSenExponent_term_nonneg hp j

/-- Passing below the power $`p^{k + 1} \le n` costs the term $`1 / ((p - 1) p^k)`. -/
private theorem axSenExponent_add_le {k m n : ℕ} (hm : m < p ^ (k + 1)) (hn : p ^ (k + 1) ≤ n) :
    axSenExponent p m + 1 / ((p - 1 : ℝ) * p ^ k) ≤ axSenExponent p n := by
  calc axSenExponent p m + 1 / ((p - 1 : ℝ) * p ^ k)
      ≤ axSenExponent p (p ^ k) + 1 / ((p - 1 : ℝ) * p ^ k) := by
        gcongr
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · exact axSenExponent_mono hp (Nat.zero_le _)
        · unfold axSenExponent
          rw [Nat.log_pow hp.one_lt]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hm0.ne' hm)))
            fun j _ _ ↦ axSenExponent_term_nonneg hp j
    _ = axSenExponent p (p ^ (k + 1)) := by
        simp only [axSenExponent, Nat.log_pow hp.one_lt, Finset.sum_range_succ]
    _ ≤ axSenExponent p n := axSenExponent_mono hp hn

/-- The loss never exceeds $`p / (p - 1)^2`. -/
private theorem axSenExponent_le (n : ℕ) : axSenExponent p n ≤ p / (p - 1 : ℝ) ^ 2 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hq1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := Nat.log p n) hq0 hq1
  rw [← Finset.range_eq_Ico, pow_zero] at hgeom
  calc axSenExponent p n = (p - 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (Nat.log p n), (p : ℝ)⁻¹ ^ j := by
        rw [axSenExponent, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_div, mul_inv, inv_pow]
    _ ≤ (p - 1 : ℝ)⁻¹ * (1 / (1 - (p : ℝ)⁻¹)) := by
        gcongr
    _ = p / (p - 1 : ℝ) ^ 2 := by
        field_simp

end Exponent

section AxSen

variable {F E : Type*} [Field F] [NormedField E] [Algebra F E]

/-- If {lean}`β` is within {lean}`s` of {lean}`α`, and every conjugate of {lean}`α` is within
$`r \le s` of {lean}`α`, then every conjugate of {lean}`β` is within {lean}`s` of {lean}`β`. -/
private theorem norm_smul_sub_le_of_norm_sub_le [IsUltrametricDist E]
    [IsIsometricSMul Gal(E/F) E] {α β : E} {r s : ℝ}
    (hα : ∀ σ : Gal(E/F), ‖σ • α - α‖ ≤ r) (hαβ : ‖α - β‖ ≤ s) (hrs : r ≤ s) (σ : Gal(E/F)) :
    ‖σ • β - β‖ ≤ s := by
  rw [← dist_eq_norm] at hαβ ⊢
  refine ((isometry_smul E σ).dist_apply_le_max α β).trans (max_le ?_ hαβ)
  simpa only [dist_eq_norm] using (hα σ).trans hrs

/-- *A root of a Hasse derivative of the minimal polynomial.* If every conjugate of {lean}`α` lies
within {lean}`r` of {lean}`α`, and {lean}`d` is less than the degree $`n` of {lean}`α`, then some
$`\beta` of degree at most $`n - d` satisfies
$`\|\binom{n}{d}\| \cdot \|\alpha - \beta\|^{n - d} \le r^{n - d}`: a root of the {lean}`d`-th Hasse
derivative of the minimal polynomial of {lean}`α`. -/
private theorem exists_norm_sub_pow_le_of_lt_natDegree [IsUltrametricDist E] [CharZero E]
    [IsAlgClosed E] [Algebra.IsAlgebraic F E] {α : E} {r : ℝ}
    (hα : ∀ σ : Gal(E/F), ‖σ • α - α‖ ≤ r) {d : ℕ} (hd : d < (minpoly F α).natDegree) :
    ∃ β : E, ‖((minpoly F α).natDegree.choose d : E)‖ * ‖α - β‖ ^ ((minpoly F α).natDegree - d) ≤
      r ^ ((minpoly F α).natDegree - d) ∧
      (minpoly F β).natDegree ≤ (minpoly F α).natDegree - d := by
  have hαi := Algebra.IsIntegral.isIntegral (R := F) α
  set P := (minpoly F α).map (algebraMap F E)
  have hP : P.Monic := (minpoly.monic hαi).map _
  have hPdeg : P.natDegree = (minpoly F α).natDegree := natDegree_map _
  -- The roots of `P` are the conjugates of `α`, as `E` is normal over `F`.
  have : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
  have hr : ∀ β ∈ P.roots, ‖β - α‖ ≤ r := fun β hβ ↦ by
    rw [mem_roots (map_ne_zero (minpoly.ne_zero hαi)), IsRoot, eval_map_algebraMap] at hβ
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' hαi.isAlgebraic hβ
    exact hα σ
  obtain ⟨β, hβ, hle⟩ := hP.exists_isRoot_hasseDeriv_norm_sub_le (IsAlgClosed.splits P) hr
    (hPdeg ▸ hd) (IsAlgClosed.splits _) (Nat.cast_ne_zero.mpr (Nat.choose_pos (hPdeg ▸ hd).le).ne')
  rw [hPdeg] at hle
  refine ⟨β, hle, ?_⟩
  -- The `d`-th Hasse derivative of the minimal polynomial has coefficients in `F` and is nonzero,
  -- its coefficient of degree `n - d` being `n.choose d`.
  have hmap : (hasseDeriv d (minpoly F α)).map (algebraMap F E) = hasseDeriv d P :=
    (hasseDeriv_map _ _ _).symm
  have hne : hasseDeriv d (minpoly F α) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : E[X] ↦ q.coeff ((minpoly F α).natDegree - d)) hmap
    simp only [h0, Polynomial.map_zero, coeff_zero, hasseDeriv_coeff, ← hPdeg,
      Nat.sub_add_cancel (hPdeg ▸ hd).le, hP.coeff_natDegree, mul_one] at hcoeff
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos (hPdeg ▸ hd).le).ne' hcoeff.symm
  have hroot : aeval β (hasseDeriv d (minpoly F α)) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hmap]
    exact hβ
  exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F β hne hroot)).trans
    (natDegree_hasseDeriv_le _ _)

/-- *One step of Ax's induction.* An element {lean}`α` of degree at least two whose conjugates lie
within {lean}`r` of {lean}`α` is within $`\|p\|^{-\mathcal{l}} \cdot r` of an element $`\beta` of
smaller degree, where the loss $`\mathcal{l} \ge 0` is paid for by the drop in degree. -/
private theorem exists_natDegree_minpoly_lt [IsUltrametricDist E] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic F E] {p : ℕ} (hp : p.Prime) (hpE : ‖(p : E)‖ < 1) {α : E} {r : ℝ}
    (hα : ∀ σ : Gal(E/F), ‖σ • α - α‖ ≤ r) (h2 : 2 ≤ (minpoly F α).natDegree) :
    ∃ β : E, ∃ ℓ : ℝ, 0 ≤ ℓ ∧ (minpoly F β).natDegree < (minpoly F α).natDegree ∧
      axSenExponent p (minpoly F β).natDegree + ℓ ≤ axSenExponent p (minpoly F α).natDegree ∧
      ‖α - β‖ ≤ ‖(p : E)‖ ^ (-ℓ) * r := by
  set n := (minpoly F α).natDegree
  have hαi := Algebra.IsIntegral.isIntegral (R := F) α
  have hr0 : 0 ≤ r := by simpa using hα 1
  have key (d : ℕ) (hd : d < n) : ∃ β : E,
      ‖(n.choose d : E)‖ * ‖α - β‖ ^ (n - d) ≤ r ^ (n - d) ∧ (minpoly F β).natDegree ≤ n - d :=
    exists_norm_sub_pow_le_of_lt_natDegree hα hd
  have hn0 : n ≠ 0 := (minpoly.natDegree_pos hαi).ne'
  have hvn : p ^ n.factorization p ≤ n := Nat.ordProj_le p hn0
  have hpv : 0 < p ^ n.factorization p := pow_pos hp.pos _
  rcases hvn.lt_or_eq with hlt | heq
  · -- `n` is not a power of `p`: no loss.
    obtain ⟨β, hle, hdeg⟩ := key _ hlt
    rw [IsUltrametricDist.norm_natCast_eq_one_of_coprime hpE
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_choose_pow_factorization hp hn0)), one_mul] at hle
    have hαβ : ‖α - β‖ ≤ r := (pow_le_pow_iff_left₀ (norm_nonneg _) hr0 (by omega)).mp hle
    refine ⟨β, 0, le_rfl, by omega, ?_, by simpa using hαβ⟩
    simpa using axSenExponent_mono hp (hdeg.trans (Nat.sub_le _ _))
  · -- `n = p ^ (k + 1)`: take `d = p ^ k`, losing `1 / (n - d)`.
    obtain ⟨k, hk⟩ : ∃ k, n.factorization p = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h ↦ by rw [h, pow_zero] at heq; omega
    rw [hk] at heq
    have hp1 := hp.one_lt
    have hd : p ^ k < n := heq ▸ Nat.pow_lt_pow_right hp1 (by omega)
    obtain ⟨β, hle, hdeg⟩ := key _ hd
    have hc0 : 0 < ‖(p : E)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [← heq, IsUltrametricDist.norm_choose_prime_pow_succ hp hpE, heq] at hle
    have hN : ((n - p ^ k : ℕ) : ℝ) = (p - 1 : ℝ) * p ^ k := by
      rw [Nat.cast_sub hd.le, ← heq]
      push_cast
      ring
    have hpk : 0 < p ^ k := pow_pos hp.pos k
    have hN0 : 0 < n - p ^ k := by omega
    refine ⟨β, 1 / ((p - 1 : ℝ) * p ^ k), axSenExponent_term_nonneg hp k,
      hdeg.trans_lt (by omega), axSenExponent_add_le hp (hdeg.trans_lt (by omega)) heq.le, ?_⟩
    -- From `‖p‖ * ‖α - β‖ ^ N ≤ r ^ N` with `N = n - p ^ k`.
    by_contra! hgt
    have hpow := pow_lt_pow_left₀ hgt (by positivity) hN0.ne'
    rw [mul_pow, ← Real.rpow_mul_natCast hc0.le] at hpow
    have h1 : -(1 / ((p - 1 : ℝ) * p ^ k)) * ((n - p ^ k : ℕ) : ℝ) = -1 := by
      rw [← hN]
      field_simp
    rw [h1, Real.rpow_neg_one] at hpow
    have := mul_lt_mul_of_pos_left hpow hc0
    rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul] at this
    exact (hle.trans_lt this).false

variable [IsUltrametricDist E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic F E]
  [IsIsometricSMul Gal(E/F) E] {p : ℕ} (hp : p.Prime) (hpE : ‖(p : E)‖ < 1)
include hp hpE

/-- Ax's induction on the degree: the loss for elements of degree at most {lean}`n` is at most
{lean}`axSenExponent p n`. -/
private theorem exists_norm_sub_algebraMap_le_rpow_axSenExponent (n : ℕ) :
    ∀ (α : E) (r : ℝ), (minpoly F α).natDegree ≤ n → (∀ σ : Gal(E/F), ‖σ • α - α‖ ≤ r) →
      ∃ a : F, ‖α - algebraMap F E a‖ ≤ ‖(p : E)‖ ^ (-axSenExponent p n) * r := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α r hn hα
  have hc0 : 0 < ‖(p : E)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hr0 : 0 ≤ r := by simpa using hα 1
  have hαi := Algebra.IsIntegral.isIntegral (R := F) α
  rcases lt_or_ge (minpoly F α).natDegree 2 with h1 | h2
  · -- `α` has degree one, so it lies in `F`.
    have hdeg1 : (minpoly F α).natDegree = 1 := by
      have := minpoly.natDegree_pos hαi
      omega
    obtain ⟨a, rfl⟩ := minpoly.natDegree_eq_one_iff.mp hdeg1
    exact ⟨a, by simpa using mul_nonneg (Real.rpow_nonneg hc0.le _) hr0⟩
  · obtain ⟨β, ℓ, hℓ, hdeg, hexp, hαβ⟩ := exists_natDegree_minpoly_lt hp hpE hα h2
    have hβ := norm_smul_sub_le_of_norm_sub_le hα hαβ (le_mul_of_one_le_left hr0
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc0 hpE.le (neg_nonpos.mpr hℓ)))
    obtain ⟨a, ha⟩ := ih _ (hdeg.trans_le hn) β _ le_rfl hβ
    have hexp' := hexp.trans (axSenExponent_mono hp hn)
    have hnn := axSenExponent_nonneg hp (minpoly F β).natDegree
    refine ⟨a, ?_⟩
    calc ‖α - algebraMap F E a‖ = ‖(α - β) + (β - algebraMap F E a)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ max ‖α - β‖ ‖β - algebraMap F E a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ ‖(p : E)‖ ^ (-axSenExponent p n) * r := by
          refine max_le (hαβ.trans ?_) (ha.trans ?_)
          · exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hc0 hpE.le (by linarith)) hr0
          · rw [← mul_assoc, ← Real.rpow_add hc0]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge hc0 hpE.le (by linarith)) hr0

/-- *The Ax–Sen lemma.* Let {lean}`E` be an algebraically closed ultrametric normed field of
characteristic zero, algebraic over a subfield {lean}`F`, on which every {lean}`F`-automorphism acts
by isometries, and let {lean}`p` be a prime with $`\|p\| < 1` in {lean}`E`. If every conjugate
$`\sigma \cdot \alpha` of $`\alpha \in E` over {lean}`F` lies within {lean}`r` of {lean}`α`, then
{lean}`α` lies within $`\|p\|^{-p / (p - 1)^2} \cdot r` of an element of {lean}`F`. In additive
notation with $`v(p) = 1`:
$`v(\alpha - a) \ge \inf_{\sigma} v(\sigma \alpha - \alpha) - p / (p - 1)^2`. -/
theorem exists_norm_sub_algebraMap_le_of_forall_norm_smul_sub_le {α : E} {r : ℝ}
    (hα : ∀ σ : Gal(E/F), ‖σ • α - α‖ ≤ r) :
    ∃ a : F, ‖α - algebraMap F E a‖ ≤ ‖(p : E)‖ ^ (-((p : ℝ) / (p - 1) ^ 2)) * r := by
  have hc0 : 0 < ‖(p : E)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hr0 : 0 ≤ r := by simpa using hα 1
  obtain ⟨a, ha⟩ := exists_norm_sub_algebraMap_le_rpow_axSenExponent hp hpE _ α r le_rfl hα
  exact ⟨a, ha.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hc0 hpE.le
    (neg_le_neg (axSenExponent_le hp _))) hr0)⟩

open UniformSpace.Completion in
/-- *The Ax–Sen–Tate theorem.* Let {lean}`E` be an algebraically closed ultrametric normed field of
characteristic zero, algebraic over a subfield {lean}`F`, on which every {lean}`F`-automorphism acts
by isometries, and let {lean}`p` be a prime with $`\|p\| < 1` in {lean}`E`. Then the elements of the
completion of {lean}`E` fixed by $`\operatorname{Gal}(E/F)` are the closure of {lean}`F`. -/
theorem fixedPoints_algEquiv_completion_eq_closure :
    MulAction.fixedPoints Gal(E/F) (UniformSpace.Completion E) =
      closure (Set.range fun a : F ↦ (algebraMap F E a : UniformSpace.Completion E)) := by
  refine subset_antisymm (fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_) <|
    closure_minimal ?_ ?_
  · -- Approximate `x` by some `y ∈ E`, then `y` by an element of `F` (Ax–Sen).
    set C : ℝ := ‖(p : E)‖ ^ (-((p : ℝ) / (p - 1) ^ 2))
    have hC : 1 ≤ C := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hpE.le
      (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
    set δ := ε / (2 * C)
    have hδ : 0 < δ := by positivity
    obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (denseRange_coe (α := E)) x δ hδ
    have hconj (σ : Gal(E/F)) : ‖σ • y - y‖ ≤ δ := by
      rw [← dist_eq_norm, ← UniformSpace.Completion.dist_eq, UniformSpace.Completion.coe_smul]
      refine ((isometry_smul (UniformSpace.Completion E) σ).dist_apply_le_max x _).trans
        (max_le ?_ hy.le)
      simpa only [hx σ, dist_self] using hδ.le
    obtain ⟨a, ha⟩ := exists_norm_sub_algebraMap_le_of_forall_norm_smul_sub_le hp hpE hconj
    refine ⟨_, ⟨a, rfl⟩, ?_⟩
    calc dist x (algebraMap F E a : UniformSpace.Completion E)
        ≤ max (dist x y) (dist (y : UniformSpace.Completion E) (algebraMap F E a)) :=
          dist_triangle_max _ _ _
      _ < ε := by
          rw [UniformSpace.Completion.dist_eq, dist_eq_norm y]
          refine max_lt (hy.trans_le ?_) (ha.trans_lt ?_)
          · rw [div_le_iff₀ (by positivity)]
            nlinarith
          · have hCδ : C * δ = ε / 2 := by
              simp only [δ]
              field_simp
            rw [hCδ]
            linarith
  · rintro _ ⟨a, rfl⟩ σ
    rw [algEquiv_smul_coe]
    exact congrArg _ (σ.commutes a)
  · exact isClosed_fixedPoints_of_continuousConstSMul

/-- *The Ax–Sen–Tate theorem for subgroups.* In the setting of the Ax–Sen lemma, the elements of the
completion of {lean}`E` fixed by a subgroup {lean}`H` of $`\operatorname{Gal}(E/F)` are the closure
of the fixed field of {lean}`H`. -/
theorem fixedPoints_completion_eq_closure_fixedField (H : Subgroup Gal(E/F)) :
    MulAction.fixedPoints H (UniformSpace.Completion E) =
      closure (Set.range fun a : IntermediateField.fixedField H ↦
        ((a : E) : UniformSpace.Completion E)) := by
  set L := IntermediateField.fixedField H
  have : CharZero F := (RingHom.charZero_iff (algebraMap F E).injective).mpr inferInstance
  have : IsAlgClosure F E := ⟨inferInstance, inferInstance⟩
  -- The automorphisms fixing `L` form the closure of `H`.
  have hL : L.fixingSubgroup = H.topologicalClosure :=
    IntermediateField.fixingSubgroup_fixedField_eq_topologicalClosure H
  -- An `L`-automorphism acts on `E` as the underlying `F`-automorphism.
  have hsmulE (τ : Gal(E/L)) (x : E) : τ.restrictScalars F • x = τ • x := by
    rw [AlgEquiv.smul_def, AlgEquiv.smul_def, AlgEquiv.coe_restrictScalars]
  have : IsIsometricSMul Gal(E/L) E :=
    ⟨fun τ ↦ by simpa only [← hsmulE] using isometry_smul E (τ.restrictScalars F)⟩
  have : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := F) L
  refine (?_ : _ = MulAction.fixedPoints Gal(E/L) _).trans
    (fixedPoints_algEquiv_completion_eq_closure hp hpE)
  ext x
  refine ⟨fun hx τ ↦ ?_, fun hx σ ↦ ?_⟩
  · -- The stabilizer of `x` is closed and contains `H`, hence the closure of `H`.
    have hstab : H.topologicalClosure ≤ MulAction.stabilizer Gal(E/F) x :=
      H.topologicalClosure_minimal (fun σ hσ ↦ hx ⟨σ, hσ⟩)
        (isClosed_stabilizer (by fun_prop))
    have hτ : τ.restrictScalars F ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      exact fun a ha ↦ τ.commutes ⟨a, ha⟩
    rw [← UniformSpace.Completion.algEquiv_restrictScalars_smul (R := F)]
    exact hstab (hL.le hτ)
  · have h := hx (L.fixingSubgroupEquiv ⟨σ, hL.ge (H.le_topologicalClosure σ.property)⟩)
    rwa [← UniformSpace.Completion.algEquiv_restrictScalars_smul (R := F)] at h

end AxSen

section CompletionEquiv

open UniformSpace

variable {F E : Type*} [Field F] [NormedField E] [Algebra F E]
  [IsUltrametricDist E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic F E]
  [IsIsometricSMul Gal(E/F) E]

-- An algebra over a normed field need not come with a norm on its scalar field. Multiplication
-- by the image of a scalar is uniformly continuous, which induces the canonical completion algebra.
local instance {A : Type*} [NormedField A] [Algebra F A] : UniformContinuousConstSMul F A :=
  uniformContinuousConstSMul_of_continuousConstSMul F A

variable {p : ℕ} (hp : p.Prime) (hpE : ‖(p : E)‖ < 1)
include hp hpE

/-- *The completed fixed field.* Under the Ax–Sen–Tate hypotheses, completion of the fixed field
of a subgroup gives its fixed subalgebra in the completion of the ambient field. -/
noncomputable def completionFixedSubalgebraEquiv (H : Subgroup Gal(E/F)) :
    Completion (IntermediateField.fixedField H) ≃ₐ[F] FixedPoints.subalgebra F (Completion E) H :=
  let L := IntermediateField.fixedField H
  let j := L.completionEmbedding
  have hrange : Set.range j = (FixedPoints.subalgebra F (Completion E) H : Set (Completion E)) := by
    refine L.range_completionEmbedding.trans
      ((fixedPoints_completion_eq_closure_fixedField hp hpE H).symm.trans ?_)
    ext x
    exact (FixedPoints.mem_subalgebra (A := F) (B' := Completion E) (G := H) (x := x)).symm
  j.equivOfRangeEq L.isometry_completionEmbedding.injective
    (SetLike.coe_injective (j.coe_range.trans hrange))

/-- The completed fixed-field equivalence has the canonical completion embedding as its
underlying map. -/
@[simp]
theorem coe_completionFixedSubalgebraEquiv_apply (H : Subgroup Gal(E/F))
    (x : Completion (IntermediateField.fixedField H)) :
    ((completionFixedSubalgebraEquiv hp hpE H x : FixedPoints.subalgebra F (Completion E) H) :
      Completion E) = (IntermediateField.fixedField H).completionEmbedding x := by
  dsimp only [completionFixedSubalgebraEquiv]
  exact AlgHom.coe_equivOfRangeEq_apply _ _ _ x

/-- The inverse equivalence gives the unique preimage of a fixed point under the completion
embedding. -/
@[simp]
theorem completionEmbedding_completionFixedSubalgebraEquiv_symm (H : Subgroup Gal(E/F))
    (x : FixedPoints.subalgebra F (Completion E) H) :
    (IntermediateField.fixedField H).completionEmbedding
      ((completionFixedSubalgebraEquiv hp hpE H).symm x) = (x : Completion E) := by
  rw [← coe_completionFixedSubalgebraEquiv_apply hp hpE H, AlgEquiv.apply_symm_apply]

/-- The completed fixed-field equivalence preserves distances. -/
theorem isometry_completionFixedSubalgebraEquiv (H : Subgroup Gal(E/F)) :
    Isometry (completionFixedSubalgebraEquiv hp hpE H) := by
  intro x y
  calc
    edist (completionFixedSubalgebraEquiv hp hpE H x) (completionFixedSubalgebraEquiv hp hpE H y) =
        edist ((completionFixedSubalgebraEquiv hp hpE H x : FixedPoints.subalgebra F _ H) :
          Completion E) ((completionFixedSubalgebraEquiv hp hpE H y :
            FixedPoints.subalgebra F _ H) : Completion E) :=
      (isometry_subtypeVal.edist_eq _ _).symm
    _ = edist x y := by
      rw [coe_completionFixedSubalgebraEquiv_apply, coe_completionFixedSubalgebraEquiv_apply]
      exact (IntermediateField.fixedField H).isometry_completionEmbedding.edist_eq x y

end CompletionEquiv

section Finite

variable (K : Type*) {F E : Type*} [NontriviallyNormedField K] [CompleteSpace K] [Field F]
  [NormedField E] [NormedAlgebra K E] [Algebra K F] [Algebra F E] [IsScalarTower K F E]
  [FiniteDimensional K F] [IsUltrametricDist E] [CharZero E] [IsAlgClosed E]
  [Algebra.IsAlgebraic F E] [IsIsometricSMul Gal(E/F) E]
include K

/-- *The Ax–Sen–Tate theorem for finite extensions.* In the setting of the Ax–Sen lemma, if the
field {lean}`F` is finite-dimensional over a complete nontrivially normed field {lean}`K`, then the
elements of the completion of {lean}`E` fixed by $`\operatorname{Gal}(E/F)` are the elements of
{lean}`F`. -/
theorem fixedPoints_algEquiv_completion_eq_range {p : ℕ} (hp : p.Prime) (hpE : ‖(p : E)‖ < 1) :
    MulAction.fixedPoints Gal(E/F) (UniformSpace.Completion E) =
      Set.range fun a : F ↦ (algebraMap F E a : UniformSpace.Completion E) := by
  refine (fixedPoints_algEquiv_completion_eq_closure hp hpE).trans (closure_eq_iff_isClosed.mpr ?_)
  -- The image of `F` is a finite-dimensional `K`-subspace of the completion, hence closed; the
  -- function underlying `f` is `a ↦ (algebraMap F E a : UniformSpace.Completion E)` by
  -- definition.
  let f : F →ₗ[K] UniformSpace.Completion E :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := K) (E := E)).toLinearMap ∘ₗ
      (IsScalarTower.toAlgHom K F E).toLinearMap
  have h := (LinearMap.range f).isClosed_of_finiteDimensional
  rwa [LinearMap.coe_range] at h

end Finite

end TauCeti
