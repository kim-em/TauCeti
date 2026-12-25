/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithmic height as a sum over the places

For a number field $`K` and $`x : K`, write $`\mathcal{l}_v(x) = \log \|x\|_v` for the logarithm of
the normalized absolute value of $`x` at a place $`v` of $`K`, finite or infinite. At an infinite
place $`w` this is $`\operatorname{mult}(w) \cdot \log w(x)`, the weighted logarithm, and at a
finite place it is the logarithm of the $`v`-adic absolute value. For $`x \ne 0` only finitely many
$`\mathcal{l}_v(x)` are nonzero, and:

* $`\sum_v \mathcal{l}_v(x) = 0`: the product formula in logarithmic form;
* $`\operatorname{logHeight}_1(x) = \sum_v \mathcal{l}_v(x)^+`: the logarithmic height is the sum of
  the positive parts;
* $`2 \operatorname{logHeight}_1(x) = \sum_v |\mathcal{l}_v(x)|`: since the $`\mathcal{l}_v(x)` sum
  to zero, their positive and negative parts have the same total;
* $`|\mathcal{l}_v(x)| \le \operatorname{logHeight}_1(x)` at every single place.

These identities say that the height of $`x` is half the $`\mathcal{l}^1` norm of its vector of
weighted logarithms. Applied to the units of $`\mathcal{O} K`, whose vector is supported on the
infinite places, they compare the height of a unit with its image under the logarithmic embedding of
Dirichlet's unit theorem, and applied to $`S`-units they do the same for the $`S`-logarithmic
embedding. Every statement holds for $`x = 0` as well, where all the terms vanish.

The multiplicative height of a tuple $`x` is likewise the product over all places of its largest
normalized absolute value, $`\operatorname{mulHeight}(x) = \prod_v \max_i \|x_i\|_v`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.mulHeight_eq_finprod_iSup_normalizedAbsValue`:
  $`\operatorname{mulHeight}(x) = \prod_v \sup_i \|x_i\|_v` for a nonzero tuple $`x`.
* {forward}`TauCeti.GlobalNumberFields.finsum_log_normalizedAbsValue`: the product formula,
  $`\sum_v \log \|x\|_v = 0`.
* {forward}`TauCeti.GlobalNumberFields.logHeight₁_eq_finsum_posLog_normalizedAbsValue`:
  $`\operatorname{logHeight}_1(x) = \sum_v \log^+ \|x\|_v`.
* {forward}`TauCeti.GlobalNumberFields.two_mul_logHeight₁_eq_finsum_abs_log_normalizedAbsValue`:
  $`2 \operatorname{logHeight}_1(x) = \sum_v |\log \|x\|_v|`.
* {forward}`TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁`:
  $`|\log \|x\|_v| \le \operatorname{logHeight}_1(x)`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.abs_log_valuation_mul_log_absNorm_le_logHeight₁`:
  Liouville's inequality at a finite place,
  $`|\operatorname{ord}_v(x)| \log N(v) \le \operatorname{logHeight}_1(x)`.
* {forward}`NumberField.InfinitePlace.abs_mult_mul_log_le_logHeight₁`,
  {forward}`NumberField.InfinitePlace.abs_log_le_logHeight₁` and
  {forward}`NumberField.FinitePlace.abs_log_le_logHeight₁`: the same bound at a single place, for
  the absolute value of an {forward_lean (ns := NumberField.InfinitePlace)}`InfinitePlace`, with or
  without its multiplicity as a weight, and for that of a
  {forward_lean (ns := NumberField.InfinitePlace)}`FinitePlace`.
* {forward}`TauCeti.GlobalNumberFields.finsum_comp_log_normalizedAbsValue_eq_sum`: for $`f` with
  $`f(0) = 0` and $`x` a unit outside a finite set $`S` of finite places, $`\sum_v f(\log \|x\|_v)`
  is a finite sum over $`S` and the infinite places.
* {forward}`TauCeti.GlobalNumberFields.sum_log_adicAbv_add_sum_mult_mul_log_eq_zero` and
  {forward}`TauCeti.GlobalNumberFields.two_mul_logHeight₁_eq_sum_abs_log_adicAbv_add_sum_mult_mul_abs_log`:
  the same identities as finite sums over the infinite places and a finite set $`S` of finite places
  outside which $`x` is a unit.

## References

* Y. Bugeaud and K. Győry, _Bounds for the solutions of unit equations_, Acta Arith. *74*
  (1996), 67–80, §3, formula (12).
* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, §1.5.
-/

public section

open Function IsDedekindDomain NumberField Height Real
open scoped NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The logarithms of the normalized absolute values of an element of a number field vanish at
all but finitely many places. -/
theorem hasFiniteSupport_log_normalizedAbsValue (x : K) :
    HasFiniteSupport fun v : Place K ↦ log (normalizedAbsValue v x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [HasFiniteSupport]
  · refine (hasFiniteMulSupport_normalizedAbsValue hx).subset fun v hv ↦ ?_
    contrapose hv
    simp [notMem_mulSupport.mp hv]

/-- The positive parts of the logarithms of the normalized absolute values of an element of a
number field vanish at all but finitely many places. -/
private theorem hasFiniteSupport_posLog_normalizedAbsValue (x : K) :
    HasFiniteSupport fun v : Place K ↦ log⁺ (normalizedAbsValue v x) := by
  simpa only [← posLog_apply] using
    HasFiniteSupport.fun_comp (hasFiniteSupport_log_normalizedAbsValue x) (g := max 0)
      (max_self 0)

/-- *The product formula* in logarithmic form: the logarithms of the normalized absolute values
of an element of a number field sum to zero over all places. -/
@[simp]
theorem finsum_log_normalizedAbsValue (x : K) :
    ∑ᶠ v : Place K, log (normalizedAbsValue v x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← log_finprod fun v ↦ normalizedAbsValue_pos v hx, finprod_normalizedAbsValue_eq_one hx,
      log_one]

/-- The logarithmic height of an element of a number field is the sum, over all places, of the
positive parts $`\log^+ \|x\|_v` of the logarithms of its normalized absolute values. -/
theorem logHeight₁_eq_finsum_posLog_normalizedAbsValue (x : K) :
    logHeight₁ x = ∑ᶠ v : Place K, log⁺ (normalizedAbsValue v x) := by
  rw [finsum_sum_type _ (HasFiniteSupport.comp_of_injective Sum.inl_injective
      (hasFiniteSupport_posLog_normalizedAbsValue x)) (Set.toFinite _),
    finsum_eq_sum_of_fintype (α := InfinitePlace K), NumberField.logHeight₁_eq, add_comm,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

/-- Twice the logarithmic height of an element of a number field is the sum, over all places, of the
absolute values $`|\log \|x\|_v|`. Since these logarithms sum to zero, their positive and negative
parts contribute equally. -/
theorem two_mul_logHeight₁_eq_finsum_abs_log_normalizedAbsValue (x : K) :
    2 * logHeight₁ x = ∑ᶠ v : Place K, |log (normalizedAbsValue v x)| := by
  simp_rw [abs_log_eq_posLog_add_posLog_inv, ← map_inv₀]
  rw [finsum_add_distrib (hasFiniteSupport_posLog_normalizedAbsValue x)
      (hasFiniteSupport_posLog_normalizedAbsValue x⁻¹),
    ← logHeight₁_eq_finsum_posLog_normalizedAbsValue,
    ← logHeight₁_eq_finsum_posLog_normalizedAbsValue, logHeight₁_inv, two_mul]

/-- The logarithm of the normalized absolute value of {lean}`x` at any single place is at most the
logarithmic height of {lean}`x`. -/
theorem log_normalizedAbsValue_le_logHeight₁ (v : Place K) (x : K) :
    log (normalizedAbsValue v x) ≤ logHeight₁ x := by
  rw [logHeight₁_eq_finsum_posLog_normalizedAbsValue]
  exact ((le_max_right 0 _).trans_eq posLog_apply.symm).trans <|
    single_le_finsum v (hasFiniteSupport_posLog_normalizedAbsValue x) fun _ ↦ posLog_nonneg

/-- The logarithm of the normalized absolute value of {lean}`x` at any single place is at most the
logarithmic height of {lean}`x` in absolute value. This sharpens the classical bound by
$`2 \cdot h(x)`. -/
theorem abs_log_normalizedAbsValue_le_logHeight₁ (v : Place K) (x : K) :
    |log (normalizedAbsValue v x)| ≤ logHeight₁ x := by
  refine abs_le.mpr ⟨?_, log_normalizedAbsValue_le_logHeight₁ v x⟩
  have := log_normalizedAbsValue_le_logHeight₁ v x⁻¹
  rwa [map_inv₀, log_inv, logHeight₁_inv, neg_le] at this

/-- If {lean}`x` has normalized absolute value $`1` outside a nonempty finite set {lean}`T` of
places, then at some place $`v \in T` the logarithm $`\log \|x\|_v` is at most
{lean}`-logHeight₁ x / T.card`. Indeed, by the product formula the negative parts of these
logarithms sum to {lean}`-logHeight₁ x`.
-/
theorem exists_mem_log_normalizedAbsValue_le_neg_logHeight₁_div {T : Finset (Place K)}
    (hT : T.Nonempty) {x : K} (hx : ∀ v ∉ T, normalizedAbsValue v x = 1) :
    ∃ v ∈ T, log (normalizedAbsValue v x) ≤ -logHeight₁ x / T.card := by
  have hsupp {f : ℝ → ℝ} (hf : f 1 = 0) : support (fun v ↦ f (normalizedAbsValue v x)) ⊆ T :=
    fun v hv ↦ by
      by_contra h
      exact hv (by simp [hx v h, hf])
  -- The negative parts of the logarithms sum to `-logHeight₁ x`.
  have hsum : ∑ v ∈ T, min (log (normalizedAbsValue v x)) 0 = -logHeight₁ x := by
    have h0 := finsum_log_normalizedAbsValue x
    rw [finsum_eq_sum_of_support_subset _ (hsupp (f := log) log_one)] at h0
    rw [logHeight₁_eq_finsum_posLog_normalizedAbsValue,
      finsum_eq_sum_of_support_subset _ (hsupp (f := (log⁺ ·)) posLog_one)]
    have hmin (y : ℝ) : min (log y) 0 = log y - log⁺ y := by
      rw [posLog_apply]
      rcases le_total (log y) 0 with h | h <;> simp [h]
    simp only [hmin, Finset.sum_sub_distrib, h0, zero_sub]
  obtain ⟨v, hv, hle⟩ := Finset.exists_le_of_sum_le hT
    (f := fun v ↦ min (log (normalizedAbsValue v x)) 0) (g := fun _ ↦ -logHeight₁ x / T.card)
    (le_of_eq (by rw [hsum, Finset.sum_const, nsmul_eq_mul]; field_simp [hT.card_pos.ne']))
  refine ⟨v, hv, ?_⟩
  rcases le_or_gt (log (normalizedAbsValue v x)) 0 with h | h
  · rwa [min_eq_left h] at hle
  · -- A positive logarithm forces a positive height, contradicting `0 ≤ -logHeight₁ x / #T`.
    rw [min_eq_right h.le, le_div_iff₀ (by exact_mod_cast hT.card_pos)] at hle
    linarith [log_normalizedAbsValue_le_logHeight₁ v x]

/-- The multiplicative height of a nonzero tuple of elements of a number field is the product,
over all places, of its largest normalized absolute value. -/
theorem mulHeight_eq_finprod_iSup_normalizedAbsValue {ι : Type*} [Finite ι] {x : ι → K}
    (hx : x ≠ 0) : mulHeight x = ∏ᶠ v : Place K, ⨆ i, normalizedAbsValue v (x i) := by
  have : Nonempty ι := ⟨(Function.ne_iff.mp hx).choose⟩
  rw [NumberField.mulHeight_eq hx, finprod_sum_type _ (HasFiniteMulSupport.comp_of_injective
      Sum.inl_injective (hasFiniteMulSupport_iSup_normalizedAbsValue hx)) (Set.toFinite _),
    finprod_eq_prod_of_fintype (α := InfinitePlace K), mul_comm,
    ← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  congr 1
  · simp [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp_rw [normalizedAbsValue_inr]
    exact Finite.map_iSup_of_monotoneOn (pow_left_monotoneOn (M₀ := ℝ))
      fun i ↦ Set.mem_Ici.mpr (apply_nonneg w (x i))

section Finset

variable (S : Finset (HeightOneSpectrum (𝓞 K))) {x : K}

/-- If {lean}`x` is a unit outside a finite set {lean}`S` of finite places and {lean}`f 0 = 0`, then
the sum of $`f (\log \|x\|_v)` over all places is a sum over the places of {lean}`S` plus a sum over
the infinite places. -/
theorem finsum_comp_log_normalizedAbsValue_eq_sum {f : ℝ → ℝ} (hf : f 0 = 0)
    (hS : ∀ v ∉ S, HeightOneSpectrum.adicAbv K v x = 1) :
    ∑ᶠ v : Place K, f (log (normalizedAbsValue v x)) =
      ∑ v ∈ S, f (log (HeightOneSpectrum.adicAbv K v x)) +
        ∑ w : InfinitePlace K, f (w.mult * log (w x)) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := S.disjSum Finset.univ), Finset.sum_disjSum]
  · simp [log_pow]
  · rintro (v | w) hv
    · contrapose hv
      simp [hS v (by simpa using hv), hf]
    · simp

/-- *The product formula* in logarithmic form, for an element {lean}`x` of a number field which is a
unit outside a finite set {lean}`S` of finite places: the logarithms of its absolute values at the
places of {lean}`S`, and its weighted logarithms at the infinite places, sum to zero. -/
theorem sum_log_adicAbv_add_sum_mult_mul_log_eq_zero
    (hS : ∀ v ∉ S, HeightOneSpectrum.adicAbv K v x = 1) :
    ∑ v ∈ S, log (HeightOneSpectrum.adicAbv K v x) +
      ∑ w : InfinitePlace K, w.mult * log (w x) = 0 := by
  simpa using (finsum_comp_log_normalizedAbsValue_eq_sum S (f := id) rfl hS).symm.trans
    (finsum_log_normalizedAbsValue x)

/-- Twice the logarithmic height of an element {lean}`x` of a number field which is a unit outside a
finite set {lean}`S` of finite places is the $`\mathcal{l}^1` norm of its vector of logarithms at
the places of {lean}`S` and weighted logarithms at the infinite places. -/
theorem two_mul_logHeight₁_eq_sum_abs_log_adicAbv_add_sum_mult_mul_abs_log
    (hS : ∀ v ∉ S, HeightOneSpectrum.adicAbv K v x = 1) :
    2 * logHeight₁ x = ∑ v ∈ S, |log (HeightOneSpectrum.adicAbv K v x)| +
      ∑ w : InfinitePlace K, w.mult * |log (w x)| := by
  rw [two_mul_logHeight₁_eq_finsum_abs_log_normalizedAbsValue,
    finsum_comp_log_normalizedAbsValue_eq_sum S (f := abs) abs_zero hS]
  simp [abs_mul]

end Finset

end TauCeti.GlobalNumberFields

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K]

/-- *Liouville's inequality at a finite place.* The absolute value of the order
{lean}`-WithZero.log (v.valuation K x)` of an element {lean}`x` of a number field at a finite place
{lean}`v`, weighted by the logarithm of the norm of {lean}`v`, is at most the logarithmic height of
{lean}`x`. Both sides vanish at $`x = 0`. -/
theorem abs_log_valuation_mul_log_absNorm_le_logHeight₁ (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    |WithZero.log (v.valuation K x)| * log (Ideal.absNorm v.asIdeal) ≤ logHeight₁ x := by
  rw [Int.cast_abs, ← abs_of_nonneg (log_natCast_nonneg (Ideal.absNorm v.asIdeal)), ← abs_mul,
    ← NumberField.HeightOneSpectrum.log_adicAbv,
    ← TauCeti.GlobalNumberFields.normalizedAbsValue_inl]
  exact TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁ _ x

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- *Liouville's inequality at an infinite place.* The logarithm of the absolute value of an element
{lean}`x` of a number field at an infinite place {lean}`w`, weighted by {lean}`w.mult`, is at most
the logarithmic height of {lean}`x` in absolute value. Both sides vanish at $`x = 0`. -/
theorem abs_mult_mul_log_le_logHeight₁ (w : InfinitePlace K) (x : K) :
    |w.mult * log (w x)| ≤ logHeight₁ x := by
  simpa [log_pow] using
    TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁ (Sum.inr w) x

/-- *Liouville's inequality at an infinite place*, unweighted: the logarithm of the absolute value
of an element {lean}`x` of a number field at an infinite place {lean}`w` is at most the logarithmic
height of {lean}`x` in absolute value. Both sides vanish at $`x = 0`. -/
theorem abs_log_le_logHeight₁ (w : InfinitePlace K) (x : K) : |log (w x)| ≤ logHeight₁ x := by
  refine le_trans ?_ (abs_mult_mul_log_le_logHeight₁ w x)
  rw [abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by simp [w.one_le_mult])

end NumberField.InfinitePlace

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]

/-- *Liouville's inequality at a finite place*, for the absolute value of a {name}`FinitePlace`: the
logarithm of the absolute value of an element {lean}`x` of a number field at a finite place
{lean}`v` is at most the logarithmic height of {lean}`x` in absolute value. Both sides vanish at
$`x = 0`. -/
theorem abs_log_le_logHeight₁ (v : FinitePlace K) (x : K) : |log (v x)| ≤ logHeight₁ x := by
  have h := TauCeti.GlobalNumberFields.abs_log_normalizedAbsValue_le_logHeight₁
    (Sum.inl v.maximalIdeal) x
  rwa [TauCeti.GlobalNumberFields.normalizedAbsValue_inl, ← FinitePlace.norm_embedding,
    ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h

end NumberField.FinitePlace
