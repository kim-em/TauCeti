/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Function
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Meromorphic.Identity
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Parallelogram.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.EvenFunctions
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Order
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.Topology.Codiscrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic functions are rational in {forward_lean}`℘` and {forward_lean}`℘'`

Every elliptic function $`f` for a period pair $`L` is a rational function of the Weierstrass
function {forward_lean}`℘` and its derivative {forward_lean}`℘'`: off a discrete set,
$`f = P_1(\mathcal{P}) / Q_1(\mathcal{P}) + \mathcal{P}' \cdot P_2(\mathcal{P}) / Q_2(\mathcal{P})`
for polynomials $`P_i`, $`Q_i` with $`Q_i \ne 0`
({forward}`PeriodPair.IsEllipticFunction.exists_eventuallyEq_div_add_mul_div`), and one whose germ
at $`0` is even is a rational function of {forward_lean}`℘` alone
({forward}`PeriodPair.IsEllipticFunction.exists_eventuallyEq_div_of_even`). So every elliptic
function for $`L` agrees, off a discrete set, with an element of the field generated over
$`\mathbb{C}` by {forward_lean}`℘` and {forward_lean}`℘'`.

The proof is classical. Let $`Q` be the product, over the poles $`a` of an elliptic function $`f` in
the period parallelogram, of the factors $`(X - \mathcal{P}(a))^m`, with $`m` the pole order of $`f`
at $`a`; the exponents add up when two poles have the same value of {forward_lean}`℘`. Multiplying
$`f` by $`Q(\mathcal{P})` clears every pole of $`f` off the lattice
({forward}`PeriodPair.IsEllipticFunction.exists_meromorphicOrderAt_mul_eval_weierstrassP_nonneg`),
because $`\mathcal{P} - \mathcal{P}(a)` vanishes at $`a` and every pole of $`f` is a lattice
translate of one in the parallelogram. If $`f` is even, so is $`f \cdot Q(\mathcal{P})`, which then
has poles only on the lattice and agrees with a polynomial $`P(\mathcal{P})` off a discrete set
({name}`PeriodPair.IsEllipticFunction.exists_eventuallyEq_eval_weierstrassP_of_even`, from
{name}`PeriodPair.exists_eval_weierstrassP_of_even`); the exceptional set allows for arbitrary
values of $`f` at removable singularities. In general $`f` is the sum of its even part
$`(f(z) + f(-z)) / 2` and of {forward_lean}`℘'` times the even elliptic function
$`(f(z) - f(-z)) / (2 \mathcal{P}'(z))`.

A nonzero polynomial in {forward_lean}`℘` vanishes only on a discrete set, since {forward_lean}`℘`
tends to infinity at its pole $`0`
({forward}`PeriodPair.eventually_codiscrete_eval_weierstrassP_ne_zero`), and so does
{forward_lean}`℘'`, which has a pole of order $`3` at $`0`
({forward}`PeriodPair.eventually_codiscrete_derivWeierstrassP_ne_zero`). Equalities of meromorphic
functions hold off a discrete set, as in
{name}`PeriodPair.IsEllipticFunction.exists_eventuallyEq_const`, since the values at poles are not
meaningful.

For $`R` and $`S` of type {lean}`RatFunc ℂ`, the representation
$`R(\mathcal{P}) + \mathcal{P}' S(\mathcal{P})` is unique. Evaluation by
{lean}`RatFunc.eval (RingHom.id ℂ)` divides the values of the reduced numerator and denominator.
Thus $`P / Q` evaluates to $`P(\mathcal{P}) / Q(\mathcal{P})` wherever $`Q(\mathcal{P}) \ne 0`. To
prove uniqueness, suppose $`R(\mathcal{P}) + \mathcal{P}' S(\mathcal{P})` vanishes off a discrete
set. Replacing $`z` by $`-z` reverses the sign of the second term, so both $`R(\mathcal{P})` and
$`S(\mathcal{P})` vanish off a discrete set. Hence $`R = S = 0`, since a nonzero rational function
of {forward_lean}`℘` vanishes only on a discrete set.

## Main results

* {forward}`PeriodPair.IsEllipticFunction.exists_eventuallyEq_div_of_even`: an elliptic function
  whose germ at $`0` is even is $`P(\mathcal{P}) / Q(\mathcal{P})` off a discrete set.
* {forward}`PeriodPair.IsEllipticFunction.exists_eventuallyEq_div_add_mul_div`: every elliptic
  function is
  $`P_1(\mathcal{P}) / Q_1(\mathcal{P}) + \mathcal{P}' \cdot P_2(\mathcal{P}) / Q_2(\mathcal{P})`
  off a discrete set.
* {forward}`PeriodPair.eventually_codiscrete_ratFunc_eval_weierstrassP_ne_zero`: a nonzero rational
  function of {forward_lean}`℘` vanishes only on a discrete set.
* {forward}`PeriodPair.IsEllipticFunction.exists_ratFunc_of_even`: an even elliptic function is
  $`R(\mathcal{P})`.
* {forward}`PeriodPair.IsEllipticFunction.exists_ratFunc`: every elliptic function is
  $`R(\mathcal{P}) + \mathcal{P}' S(\mathcal{P})`.
* {forward}`PeriodPair.ratFunc_eq_zero_of_eventuallyEq_zero`: the representation
  $`R(\mathcal{P}) + \mathcal{P}' S(\mathcal{P})` is unique.

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Theorem VI.3.2.
* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, 4th ed., Cambridge University
  Press, 1927, §20.51, pp. 448-449.
* E. Freitag and R. Busam, _Complex Analysis_, 2nd ed., Springer, 2009, Proposition V.3.2,
  p. 269, and Theorem V.3.3, p. 270.
* S. Lang, _Elliptic Functions_, 2nd ed., Springer GTM 112, 1987, Chapter 1, §2, Theorem 4, p. 8.
-/

open Filter Polynomial Set
open scoped Topology

public section

namespace PeriodPair

/-- A nonzero polynomial in {forward_lean}`℘` vanishes only on a discrete set: {forward_lean}`℘`
tends to infinity at its pole $`0`, so near $`0` it avoids the finitely many roots of the
polynomial. -/
theorem eventually_codiscrete_eval_weierstrassP_ne_zero (L : PeriodPair) {Q : ℂ[X]} (hQ : Q ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, Q.eval (L.weierstrassP z) ≠ 0 := by
  have hinf : Tendsto L.weierstrassP (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg (by
      rw [L.order_weierstrassP 0 (zero_mem _)]
      decide)
  exact (L.isEllipticFunction_weierstrassP.polynomial_eval Q).meromorphic
    |>.eventually_codiscrete_ne_zero
      ((hinf.mono_right (Bornology.le_cofinite ℂ)).eventually (eventually_eval_ne_zero_cofinite hQ))

/-- The derivative {forward_lean}`℘'` of the Weierstrass function vanishes only on a discrete set:
it has a pole of order $`3` at $`0`, so it does not vanish near $`0`. -/
theorem eventually_codiscrete_derivWeierstrassP_ne_zero (L : PeriodPair) :
    ∀ᶠ z in codiscrete ℂ, L.derivWeierstrassP z ≠ 0 :=
  L.meromorphic_derivWeierstrassP.eventually_codiscrete_ne_zero
    (L.eventually_derivWeierstrassP_ne_zero 0)

namespace IsEllipticFunction

variable {L : PeriodPair} {f : ℂ → ℂ}

/-- *Clearing the poles off the lattice.* For an elliptic function {lean}`f` there is a nonzero
polynomial $`Q` such that $`f \cdot Q(\mathcal{P})` has no pole off the lattice. The proof builds
$`Q` from the poles of {lean}`f` in the period parallelogram, as the product of the factors
$`X - \mathcal{P}(a)` over the poles $`a`, each to the power of the pole order. -/
theorem exists_meromorphicOrderAt_mul_eval_weierstrassP_nonneg (hf : L.IsEllipticFunction f) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ ∀ z ∉ L.lattice,
      0 ≤ meromorphicOrderAt (fun w ↦ f w * Q.eval (L.weierstrassP w)) z := by
  classical
  have hmo : MeromorphicOn f univ := meromorphicOn_univ.2 hf.meromorphic
  set S := (L.finite_support_divisor_inter_periodParallelogram f 0).toFinset
  refine ⟨∏ a ∈ S, (X - C (L.weierstrassP a)) ^ (-MeromorphicOn.divisor f univ a).toNat,
    (monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C _).pow _).ne_zero, fun z hz ↦ ?_⟩
  -- the representative `a` of `z` in the period parallelogram, with `a - z ∈ L.lattice`
  set a := 0 + ZSpan.fract L.basis (z - 0)
  have haz : a - z ∈ L.lattice := L.add_fract_sub_sub_mem_lattice 0 z
  set m := (-MeromorphicOn.divisor f univ a).toNat
  obtain ⟨R, hR⟩ : (X - C (L.weierstrassP a)) ^ m ∣
      ∏ b ∈ S, (X - C (L.weierstrassP b)) ^ (-MeromorphicOn.divisor f univ b).toNat := by
    by_cases ha : a ∈ S
    · exact Finset.dvd_prod_of_mem _ ha
    · -- `a` is not a pole of `f`, so the factor at `a` is `1`
      have : MeromorphicOn.divisor f univ a = 0 := by
        by_contra h
        exact ha ((Finite.mem_toFinset _).2 ⟨h, L.add_fract_sub_mem_periodParallelogram 0 z⟩)
      simp [m, this]
  have hpa : L.weierstrassP a = L.weierstrassP z := by
    simpa using L.weierstrassP_add_coe z ⟨a - z, haz⟩
  have hp : AnalyticAt ℂ L.weierstrassP z := L.analyticOnNhd_weierstrassP z hz
  set g₀ : ℂ → ℂ := fun w ↦ L.weierstrassP w - L.weierstrassP a
  have hg₀ : AnalyticAt ℂ g₀ z := hp.sub analyticAt_const
  have hR' : AnalyticAt ℂ (fun w ↦ R.eval (L.weierstrassP w)) z :=
    (AnalyticOnNhd.eval_polynomial R _ (mem_univ _)).comp hp
  rw [hR]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  refine AnalyticAt.meromorphicOrderAt_mul_nonneg_of_le (f := f) (m := m)
    (g := g₀ ^ m * fun w ↦ R.eval (L.weierstrassP w)) ((hg₀.pow m).mul hR') ?_ ?_
  · -- the order of `f` at `z` is its order at `a`, at least `-m`
    have hfa : meromorphicOrderAt f z = meromorphicOrderAt f a := by
      simpa using ((hf.periodic _ haz).meromorphicOrderAt_add z).symm
    rw [hfa]
    simp only [m, MeromorphicOn.divisor_apply hmo (mem_univ a)]
    cases meromorphicOrderAt f a with
    | top => exact le_top
    | coe k =>
      refine WithTop.coe_le_coe.2 ?_
      simp only [WithTop.untop₀_coe]
      omega
  · -- `℘ - ℘(a)` vanishes at `z`, so its `m`-th power has order at least `m`
    have h₁ : 1 ≤ analyticOrderAt g₀ z :=
      Order.one_le_iff_ne_zero.2 <| analyticOrderAt_ne_zero.2 ⟨hg₀, by simp [g₀, hpa]⟩
    rw [analyticOrderAt_mul (hg₀.pow m) hR', analyticOrderAt_pow hg₀]
    calc (m : ℕ∞) = m • 1 := by simp
      _ ≤ m • analyticOrderAt g₀ z := nsmul_le_nsmul_right h₁ m
      _ ≤ _ := le_self_add

/-- *Even elliptic functions are rational in {forward_lean}`℘`.* An elliptic function whose germ at
$`0` is even is $`P(\mathcal{P}) / Q(\mathcal{P})` off a discrete set, for polynomials $`P` and
$`Q \ne 0`. -/
theorem exists_eventuallyEq_div_of_even (hf : L.IsEllipticFunction f)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (-z) = f z) :
    ∃ P Q : ℂ[X], Q ≠ 0 ∧
      f =ᶠ[codiscrete ℂ] fun z ↦ P.eval (L.weierstrassP z) / Q.eval (L.weierstrassP z) := by
  obtain ⟨Q, hQ, hpole⟩ := hf.exists_meromorphicOrderAt_mul_eval_weierstrassP_nonneg
  obtain ⟨P, hP⟩ := (hf.mul (L.isEllipticFunction_weierstrassP.polynomial_eval Q))
    |>.exists_eventuallyEq_eval_weierstrassP_of_even
      (he.mono fun z hz ↦ by simp only [Pi.mul_apply, hz, weierstrassP_neg]) hpole
  refine ⟨P, Q, hQ, ?_⟩
  filter_upwards [hP, L.eventually_codiscrete_eval_weierstrassP_ne_zero hQ] with z hz hQz
  rw [eq_div_iff hQz, ← hz, Pi.mul_apply]

/-- *Elliptic functions are rational in {forward_lean}`℘` and {forward_lean}`℘'`.* Every elliptic
function is
$`P_1(\mathcal{P}) / Q_1(\mathcal{P}) + \mathcal{P}' \cdot P_2(\mathcal{P}) / Q_2(\mathcal{P})` off
a discrete set, for polynomials $`P_i` and $`Q_i \ne 0`: the first term is its even part, and the
second its odd part. -/
theorem exists_eventuallyEq_div_add_mul_div (hf : L.IsEllipticFunction f) :
    ∃ P₁ Q₁ P₂ Q₂ : ℂ[X], Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ f =ᶠ[codiscrete ℂ] fun z ↦
      P₁.eval (L.weierstrassP z) / Q₁.eval (L.weierstrassP z) +
        L.derivWeierstrassP z * (P₂.eval (L.weierstrassP z) / Q₂.eval (L.weierstrassP z)) := by
  have h₁ : L.IsEllipticFunction fun z ↦ (f z + f (-z)) / 2 := by
    convert (hf.add hf.comp_neg).div (IsEllipticFunction.const L 2) using 1
  have h₂ : L.IsEllipticFunction fun z ↦ (f z - f (-z)) / 2 / L.derivWeierstrassP z := by
    convert ((hf.sub hf.comp_neg).div (IsEllipticFunction.const L 2)).div
      L.isEllipticFunction_derivWeierstrassP using 1
  obtain ⟨P₁, Q₁, hQ₁, hP₁⟩ := h₁.exists_eventuallyEq_div_of_even <| .of_forall fun z ↦ by
    rw [neg_neg, add_comm]
  obtain ⟨P₂, Q₂, hQ₂, hP₂⟩ := h₂.exists_eventuallyEq_div_of_even <| .of_forall fun z ↦ by
    simp only [neg_neg, derivWeierstrassP_neg, div_neg]
    ring
  refine ⟨P₁, Q₁, P₂, Q₂, hQ₁, hQ₂, ?_⟩
  filter_upwards [hP₁, hP₂, L.eventually_codiscrete_derivWeierstrassP_ne_zero] with z hz₁ hz₂ hz
  rw [← hz₁, ← hz₂]
  field_simp
  ring

end IsEllipticFunction

variable (L : PeriodPair)

/-- A nonzero rational function of {forward_lean}`℘` vanishes only on a discrete set: so do its
reduced numerator and denominator, as polynomials in {forward_lean}`℘`. -/
theorem eventually_codiscrete_ratFunc_eval_weierstrassP_ne_zero {R : RatFunc ℂ} (hR : R ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, R.eval (RingHom.id ℂ) (L.weierstrassP z) ≠ 0 := by
  filter_upwards [L.eventually_codiscrete_eval_weierstrassP_ne_zero (RatFunc.num_ne_zero hR),
    L.eventually_codiscrete_eval_weierstrassP_ne_zero (RatFunc.denom_ne_zero R)] with z h₁ h₂
  rw [RatFunc.eval_id_eq_div]
  exact div_ne_zero h₁ h₂

/-- A rational function of {forward_lean}`℘` that vanishes off a discrete set is zero. -/
theorem ratFunc_eq_zero_of_eventually_eval_weierstrassP_eq_zero {R : RatFunc ℂ}
    (h : ∀ᶠ z in codiscrete ℂ, R.eval (RingHom.id ℂ) (L.weierstrassP z) = 0) : R = 0 := by
  by_contra hR
  have hne := L.eventually_codiscrete_ratFunc_eval_weierstrassP_ne_zero hR
  obtain ⟨z, hz, hz'⟩ := ((h.and hne).filter_mono (nhdsNE_le_codiscrete 0)).exists
  exact hz' hz

/-- Off a discrete set, the quotient $`P(\mathcal{P}) / Q(\mathcal{P})` is the evaluation at
{forward_lean}`℘` of the rational function $`P / Q`: for $`Q \ne 0` this holds wherever
$`Q(\mathcal{P}) \ne 0`, and for $`Q = 0` both sides are $`0`. -/
private theorem eventually_eval_div_eq_ratFunc_eval (P Q : ℂ[X]) :
    ∀ᶠ z in codiscrete ℂ, P.eval (L.weierstrassP z) / Q.eval (L.weierstrassP z) =
      (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q).eval (RingHom.id ℂ)
        (L.weierstrassP z) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  filter_upwards [L.eventually_codiscrete_eval_weierstrassP_ne_zero hQ] with z hz
  rw [(RingHom.id ℂ).eval_algebraMap_div_algebraMap (by rwa [eval₂_id]),
    eval₂_id, eval₂_id]

namespace IsEllipticFunction

variable {L} {f : ℂ → ℂ}

/-- *Even elliptic functions are rational in {forward_lean}`℘`* (Whittaker-Watson §20.51;
Freitag-Busam Proposition V.3.2). An elliptic function whose germ at $`0` is even agrees off a
discrete set with $`R(\mathcal{P})` for a rational function $`R`. -/
theorem exists_ratFunc_of_even (hf : L.IsEllipticFunction f)
    (heven : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (-z) = f z) :
    ∃ R : RatFunc ℂ, f =ᶠ[codiscrete ℂ] fun z ↦ R.eval (RingHom.id ℂ) (L.weierstrassP z) := by
  obtain ⟨P, Q, -, hPQ⟩ := hf.exists_eventuallyEq_div_of_even heven
  exact ⟨_, hPQ.trans (L.eventually_eval_div_eq_ratFunc_eval P Q)⟩

/-- *The field of elliptic functions* (Whittaker-Watson §20.51; Lang, Chapter 1, Theorem 4;
Freitag-Busam Theorem V.3.3). Every elliptic function agrees off a discrete set with
$`R(\mathcal{P}) + \mathcal{P}' S(\mathcal{P})` for rational functions $`R` and $`S`. -/
theorem exists_ratFunc (hf : L.IsEllipticFunction f) :
    ∃ R S : RatFunc ℂ, f =ᶠ[codiscrete ℂ] fun z ↦
      R.eval (RingHom.id ℂ) (L.weierstrassP z) +
        L.derivWeierstrassP z * S.eval (RingHom.id ℂ) (L.weierstrassP z) := by
  obtain ⟨P₁, Q₁, P₂, Q₂, -, -, h⟩ := hf.exists_eventuallyEq_div_add_mul_div
  refine ⟨algebraMap ℂ[X] (RatFunc ℂ) P₁ / algebraMap ℂ[X] (RatFunc ℂ) Q₁,
    algebraMap ℂ[X] (RatFunc ℂ) P₂ / algebraMap ℂ[X] (RatFunc ℂ) Q₂, ?_⟩
  filter_upwards [h, L.eventually_eval_div_eq_ratFunc_eval P₁ Q₁,
    L.eventually_eval_div_eq_ratFunc_eval P₂ Q₂] with z hz h₁ h₂
  rw [hz, h₁, h₂]

end IsEllipticFunction

/-- *Uniqueness of the representation $`R(\mathcal{P}) + \mathcal{P}' S(\mathcal{P})`.* If
$`R(\mathcal{P}) + \mathcal{P}' S(\mathcal{P})` vanishes off a discrete set, then $`R = 0` and
$`S = 0`. -/
theorem ratFunc_eq_zero_of_eventuallyEq_zero (R S : RatFunc ℂ)
    (h : (fun z ↦ R.eval (RingHom.id ℂ) (L.weierstrassP z) +
      L.derivWeierstrassP z * S.eval (RingHom.id ℂ) (L.weierstrassP z)) =ᶠ[codiscrete ℂ] 0) :
    R = 0 ∧ S = 0 := by
  -- the same relation at `-z`, where `℘` takes the same value and `℘′` the opposite one
  have hneg : ∀ᶠ z in codiscrete ℂ, R.eval (RingHom.id ℂ) (L.weierstrassP z) -
      L.derivWeierstrassP z * S.eval (RingHom.id ℂ) (L.weierstrassP z) = 0 := by
    have h' := ((Homeomorph.neg ℂ).preimage_mem_codiscreteWithin (t := univ)).2 h
    rw [preimage_univ] at h'
    filter_upwards [h'] with z hz
    simpa [weierstrassP_neg, derivWeierstrassP_neg, sub_eq_add_neg] using hz
  have hR : ∀ᶠ z in codiscrete ℂ, R.eval (RingHom.id ℂ) (L.weierstrassP z) = 0 := by
    filter_upwards [h, hneg] with z hz hz'
    rw [Pi.zero_apply] at hz
    linear_combination (hz + hz') / 2
  refine ⟨L.ratFunc_eq_zero_of_eventually_eval_weierstrassP_eq_zero hR,
    L.ratFunc_eq_zero_of_eventually_eval_weierstrassP_eq_zero ?_⟩
  filter_upwards [h, hR, L.eventually_codiscrete_derivWeierstrassP_ne_zero] with z hz hz' hd
  rw [Pi.zero_apply, hz', zero_add] at hz
  exact (mul_eq_zero.1 hz).resolve_left hd

end PeriodPair
