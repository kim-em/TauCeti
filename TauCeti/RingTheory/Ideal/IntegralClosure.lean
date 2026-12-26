/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.ReesAlgebra

import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Polynomial.IsIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral closure of an ideal

An element $`x` of a commutative ring $`R` is _integral over an ideal_ $`I` when it satisfies an
equation $`x^d + a_1 x^{d - 1} + \cdots + a_d = 0` with $`a_i \in I^i`
({forward}`Ideal.IsIntegralElem`). The integral closure {forward}`Ideal.integralClosure` of $`I`,
written $`\overline{I}` in the documentation, is the ideal spanned by these elements. This file
shows that the integral elements already form an ideal, and proves the basic closure laws:
$`I \le \overline{I} \le \sqrt{I}`, $`\overline{I}` is integrally closed, and
$`\overline{I} \cdot \overline{J} \le \overline{I \cdot J}`.

The proof goes through the Rees algebra $`R[It] \subseteq R[t]`, that is {name}`reesAlgebra` of
$`I`: an element $`x` is integral over $`I^n` exactly when $`x t^n` is integral over $`R[It]`
({forward}`Ideal.isIntegralElem_pow_iff_isIntegral_monomial`). Since the integral closure of
$`R[It]` in $`R[t]` is a subring, sums and products of such monomials are integral, which yields the
ideal property and the multiplicativity
$`\overline{I^m} \cdot \overline{I^n} \le \overline{I^{m + n}}`. Conversely, keeping homogeneous
components shows that the integral closure of $`R[It]` in $`R[t]` is
$`\bigoplus_n \overline{I^n}\, t^n` ({forward}`Ideal.mem_integralClosure_reesAlgebra_iff`).

## Main definitions

* {forward}`Ideal.IsIntegralElem` of $`I` and $`x`: $`x` is integral over the ideal $`I`.
* {forward}`Ideal.integralClosure` of $`I`: the integral closure of $`I`.

## Main results

* {forward}`Ideal.isIntegralElem_pow_iff_isIntegral_monomial`: $`x` is integral over $`I^n` if and
  only if $`x t^n` is integral over the Rees algebra $`R[It]`.
* {forward}`Ideal.mem_integralClosure_iff`: $`x \in \overline{I}` if and only if $`x` is integral
  over $`I`.
* {forward}`Ideal.integralClosure_le_iff`: $`\overline{I} \le J` if and only if every element
  integral over $`I` lies in $`J`.
* {forward}`Ideal.le_integralClosure`, {forward}`Ideal.integralClosure_le_radical`:
  $`I \le \overline{I} \le \sqrt{I}`.
* {forward}`Ideal.integralClosure_idem`: the integral closure of $`\overline{I}` is $`\overline{I}`.
* {forward}`Ideal.integralClosure_pow_mul_integralClosure_pow_le`,
  {forward}`Ideal.integralClosure_pow_le` and
  {forward}`Ideal.integralClosure_mul_integralClosure_le`: multiplicativity of integral closure.
* {forward}`Ideal.mem_integralClosure_reesAlgebra_iff`: the integral closure of $`R[It]` in $`R[t]`
  is $`\bigoplus_n \overline{I^n}\, t^n`.

## References

* I. Swanson and C. Huneke, _Integral Closure of Ideals, Rings, and Modules_, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Definition 1.1.1, Remark 1.1.3,
  Corollary 1.3.1, Remark 1.3.2 and Proposition 5.2.1.

## Related formalizations

Two earlier Lean formalizations use the same proof plan: compare integrality of $`x` over $`I` with
integrality of $`x t` over $`R[It]`, and obtain the ideal property from the integral closure of
$`R[It]` in $`R[t]`.

* PaperLib, in [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  (Apache-2.0) at commit [91adefe6461210c45db016e24d90cbff62062886][formalpapers-91adefe].
  [PaperLib/RingTheory/Filtration/IntegralClosure.lean][IntegralClosure] defines the integral
  closure of an ideal through the Rees algebra and proves its idempotence.
  [PaperLib/RingTheory/IntegralClosure/Ideal.lean][Ideal] proves the comparison of integrality over
  an ideal with integrality over the Rees algebra, the inclusion of the closure in the radical and
  [Ideal.integralClosureIdeal\_mul\_integralClosureIdeal\_le][Ideal-269]; the last is deduced, as
  here, from the inclusion with one closed factor and idempotence.
* The Resolution project,
  [CBirkbeck/resolutionOfSingularities](https://github.com/CBirkbeck/resolutionOfSingularities) at
  commit [35194a3ea0eb25d45fab281b61c0c5dab68ecfb7][resolutionOfSingularities-35194a3]. In
  [Desingularization/FunctorialResolution/][FunctorialResolution], the file
  [IntegralClosurePowers/IntegralClosureIdeal.lean][IntegralClosureIdeal] has the integral closure
  of an ideal and its membership criterion, and
  [JetTubes/ChartFittingNorms/ProductIdealNorms.lean][ProductIdealNorms] has idempotence, the
  source's lemma on the closure of a closure.

Here the closure is instead defined as the span of the solutions of integral equations, and the
comparison with the Rees algebra is proved for every power $`I^n`. Idempotence comes from scaling
the roots of an equation over $`\overline{I}`, where PaperLib uses transitivity of integrality
through $`R[\overline{I}t]`.

[formalpapers-91adefe]: https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886
[IntegralClosure]: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/RingTheory/Filtration/IntegralClosure.lean
[Ideal]: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/RingTheory/IntegralClosure/Ideal.lean
[Ideal-269]: https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/RingTheory/IntegralClosure/Ideal.lean#L269
[resolutionOfSingularities-35194a3]: https://github.com/CBirkbeck/resolutionOfSingularities/tree/35194a3ea0eb25d45fab281b61c0c5dab68ecfb7
[FunctorialResolution]: https://github.com/CBirkbeck/resolutionOfSingularities/tree/35194a3ea0eb25d45fab281b61c0c5dab68ecfb7/Desingularization/FunctorialResolution
[IntegralClosureIdeal]: https://github.com/CBirkbeck/resolutionOfSingularities/blob/35194a3ea0eb25d45fab281b61c0c5dab68ecfb7/Desingularization/FunctorialResolution/IntegralClosurePowers/IntegralClosureIdeal.lean
[ProductIdealNorms]: https://github.com/CBirkbeck/resolutionOfSingularities/blob/35194a3ea0eb25d45fab281b61c0c5dab68ecfb7/Desingularization/FunctorialResolution/JetTubes/ChartFittingNorms/ProductIdealNorms.lean
-/

public section

open Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] {I J : Ideal R} {x : R}

/-- An element {lean}`x` is _integral over the ideal_ {lean}`I` when it is a root of a monic
polynomial whose coefficient of $`X^i` lies in $`I^{\operatorname{natDegree} - i}`; equivalently
{lean}`x` satisfies an equation $`x^d + a_1 x^{d - 1} + \cdots + a_d = 0` with each $`a_i \in I^i`.
-/
def IsIntegralElem (I : Ideal R) (x : R) : Prop :=
  ∃ p : R[X], p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧ p.eval x = 0

/-- The integral closure of an ideal {lean}`I`: the ideal spanned by the elements integral over
{lean}`I`. By {forward}`Ideal.mem_integralClosure_iff` these elements already form an ideal. -/
protected def integralClosure (I : Ideal R) : Ideal R :=
  span {x | I.IsIntegralElem x}

/-- The defining equation of {name}`Ideal.integralClosure`. -/
theorem integralClosure_def : I.integralClosure = span {x | I.IsIntegralElem x} :=
  (rfl)

/-- The universal property of {name}`Ideal.integralClosure`: it is the smallest ideal containing
every element integral over {lean}`I`. -/
theorem integralClosure_le_iff : I.integralClosure ≤ J ↔ ∀ x, I.IsIntegralElem x → x ∈ J :=
  span_le

/-- Unfolding {name}`Ideal.IsIntegralElem`: {lean}`x` is a root of a monic polynomial whose
coefficient of $`X^i` lies in $`I^{\operatorname{natDegree} - i}`. -/
theorem isIntegralElem_iff : I.IsIntegralElem x ↔
    ∃ p : R[X], p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧ p.eval x = 0 :=
  Iff.rfl

/-- In the zero ring every element is integral over every ideal, through the monic polynomial
$`1`. -/
theorem isIntegralElem_of_subsingleton [Subsingleton R] (I : Ideal R) (x : R) :
    I.IsIntegralElem x :=
  ⟨1, monic_one, fun i ↦ Subsingleton.elim (0 : R) ((1 : R[X]).coeff i) ▸ zero_mem _,
    Subsingleton.elim _ _⟩

/-- If $`x t^n` is integral over the Rees algebra $`R[It]`, then {lean}`x` is integral over $`I^n`:
keep the coefficient of $`t^{n \cdot d}` in an integral equation of degree $`d`. -/
private theorem isIntegralElem_pow_of_isIntegral_monomial {n : ℕ}
    (h : IsIntegral (reesAlgebra I) (monomial n x : R[X])) : (I ^ n).IsIntegralElem x := by
  cases subsingleton_or_nontrivial R
  · exact isIntegralElem_of_subsingleton _ _
  classical
  obtain ⟨q, hq, hqx⟩ := h
  set d := q.natDegree
  -- `a i` is the coefficient of `t ^ (n * (d - i))` in the coefficient of `X ^ i` of `q`.
  set a : ℕ → R := fun i ↦ ((q.coeff i : reesAlgebra I) : R[X]).coeff (n * (d - i)) with ha
  set p : R[X] := ofFn (d + 1) fun i ↦ a i
  have hpcoeff (i : ℕ) : p.coeff i = a i := by
    rcases lt_or_ge i (d + 1) with hi | hi
    · exact ofFn_coeff_eq_val_of_lt _ hi
    · rw [ofFn_coeff_eq_zero_of_ge _ hi]
      simp [ha, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi)]
  have had : a d = 1 := by simp [ha, d, hq.coeff_natDegree]
  have hpdeg : p.natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero (Nat.lt_succ_iff.mp (ofFn_natDegree_lt d.succ_pos _))
      (by simp [hpcoeff, had])
  refine ⟨p, ?_, fun i ↦ ?_, ?_⟩
  · exact monic_of_natDegree_le_of_coeff_eq_one d hpdeg.le (by rw [hpcoeff, had])
  · rw [hpcoeff, hpdeg, ← pow_mul]
    exact (mem_reesAlgebra_iff I _).mp (q.coeff i).property _
  · -- the coefficient of `t ^ (n * d)` in `q (x tⁿ)` is `p x`
    have := congrArg (fun f : R[X] ↦ f.coeff (n * d)) hqx
    simp only [coeff_zero, eval₂_eq_sum_range, finsetSum_coeff, monomial_pow] at this
    rw [eval_eq_sum_range, hpdeg, ← this]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hpcoeff, ← Nat.sub_add_cancel hid, mul_add, coeff_mul_monomial]
    simp [ha]

/-- An element {lean}`x` is integral over $`I^n` if and only if $`x t^n` is integral over the Rees
algebra $`R[It]` (Huneke–Swanson, Proposition 5.2.1). -/
theorem isIntegralElem_pow_iff_isIntegral_monomial (I : Ideal R) (n : ℕ) (x : R) :
    (I ^ n).IsIntegralElem x ↔ IsIntegral (reesAlgebra I) (monomial n x : R[X]) := by
  refine ⟨fun ⟨p, hp, hcoeff, hx⟩ ↦ isIntegral_monomial_of_eval_eq_zero hp hx fun i ↦ ?_,
    isIntegralElem_pow_of_isIntegral_monomial⟩
  have hi : p.coeff i ∈ I ^ (n * (p.natDegree - i)) := pow_mul I n _ ▸ hcoeff i
  exact isIntegral_algebraMap (x := (⟨_, reesAlgebra.monomial_mem.mpr hi⟩ : reesAlgebra I))

/-- An element {lean}`x` is integral over {lean}`I` if and only if $`x t` is integral over the Rees
algebra $`R[It]`. -/
theorem isIntegralElem_iff_isIntegral_monomial_one (I : Ideal R) (x : R) :
    I.IsIntegralElem x ↔ IsIntegral (reesAlgebra I) (monomial 1 x : R[X]) := by
  simpa using isIntegralElem_pow_iff_isIntegral_monomial I 1 x

/-- The integral closure of an ideal consists exactly of the elements integral over it: the
integral elements already form an ideal (Huneke–Swanson, Corollary 1.3.1). -/
theorem mem_integralClosure_iff : x ∈ I.integralClosure ↔ I.IsIntegralElem x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_span hx⟩
  rw [isIntegralElem_iff_isIntegral_monomial_one]
  induction hx using Submodule.span_induction with
  | mem y hy => exact (isIntegralElem_iff_isIntegral_monomial_one I y).mp hy
  | zero => simpa using isIntegral_zero
  | add y z _ _ hy hz => simpa using hy.add hz
  | smul a y _ hy =>
    rw [smul_eq_mul, ← C_mul_monomial]
    exact (isIntegral_algebraMap (x := algebraMap R (reesAlgebra I) a)).mul hy

/-- $`x \in \overline{I^n}` if and only if $`x t^n` is integral over the Rees algebra $`R[It]`. -/
theorem mem_integralClosure_pow_iff_isIntegral_monomial {n : ℕ} :
    x ∈ (I ^ n).integralClosure ↔ IsIntegral (reesAlgebra I) (monomial n x : R[X]) := by
  rw [mem_integralClosure_iff, isIntegralElem_pow_iff_isIntegral_monomial]

/-- An ideal is contained in its integral closure. -/
theorem le_integralClosure (I : Ideal R) : I ≤ I.integralClosure := fun x hx ↦ by
  rw [← pow_one I] at hx ⊢
  exact mem_integralClosure_pow_iff_isIntegral_monomial.mpr
    (isIntegral_algebraMap (x := (⟨_, reesAlgebra.monomial_mem.mpr hx⟩ : reesAlgebra I)))

/-- Integral closure of ideals is monotone. -/
@[gcongr]
theorem integralClosure_mono (h : I ≤ J) : I.integralClosure ≤ J.integralClosure :=
  span_mono fun _ ⟨p, hp, hcoeff, hx⟩ ↦ ⟨p, hp, fun i ↦ pow_right_mono h _ (hcoeff i), hx⟩

/-- The integral closure of an ideal is contained in its radical: an equation of degree $`d` over
{lean}`I` shows $`x^d \in I`. -/
theorem integralClosure_le_radical (I : Ideal R) : I.integralClosure ≤ I.radical := by
  intro x hx
  obtain ⟨p, hp, hcoeff, hpx⟩ := mem_integralClosure_iff.mp hx
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim (0 : R) x ▸ zero_mem _
  refine ⟨p.natDegree, ?_⟩
  rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hpx
  rw [eq_neg_of_add_eq_zero_right hpx]
  refine neg_mem (Ideal.sum_mem _ fun i hi ↦ mul_mem_right _ _ (pow_le_self ?_ (hcoeff i)))
  exact Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)

/-- The integral closures of powers are multiplicative:
$`\overline{I^m} \cdot \overline{I^n} \le \overline{I^{m + n}}` (Huneke–Swanson, Remark 1.3.2 (4)).
-/
theorem integralClosure_pow_mul_integralClosure_pow_le (I : Ideal R) (m n : ℕ) :
    (I ^ m).integralClosure * (I ^ n).integralClosure ≤ (I ^ (m + n)).integralClosure := by
  refine mul_le.mpr fun a ha b hb ↦ ?_
  rw [mem_integralClosure_pow_iff_isIntegral_monomial] at ha hb ⊢
  simpa [monomial_mul_monomial] using ha.mul hb

/-- $`\overline{I}^n \le \overline{I^n}`. -/
theorem integralClosure_pow_le (I : Ideal R) (n : ℕ) :
    I.integralClosure ^ n ≤ (I ^ n).integralClosure := by
  induction n with
  | zero => simpa using le_integralClosure (⊤ : Ideal R)
  | succ n ih =>
    calc I.integralClosure ^ (n + 1) = I.integralClosure ^ n * (I ^ 1).integralClosure := by
          rw [pow_succ, pow_one]
      _ ≤ (I ^ n).integralClosure * (I ^ 1).integralClosure := mul_mono_left ih
      _ ≤ (I ^ (n + 1)).integralClosure := integralClosure_pow_mul_integralClosure_pow_le I n 1

/-- The integral closure of an ideal is integrally closed (Huneke–Swanson, Corollary 1.3.1). -/
@[simp]
theorem integralClosure_idem (I : Ideal R) :
    I.integralClosure.integralClosure = I.integralClosure := by
  refine le_antisymm (fun x hx ↦ ?_) (le_integralClosure _)
  obtain ⟨p, hp, hcoeff, hpx⟩ := mem_integralClosure_iff.mp hx
  rw [← pow_one I] at ⊢
  refine mem_integralClosure_pow_iff_isIntegral_monomial.mpr
    (isIntegral_monomial_of_eval_eq_zero hp hpx fun i ↦ ?_)
  rw [one_mul, ← mem_integralClosure_pow_iff_isIntegral_monomial]
  exact integralClosure_pow_le I _ (hcoeff i)

/-- If {lean}`a` is integral over {lean}`I` and $`b \in J`, then $`a \cdot b` is integral over
$`I \cdot J`: scale the roots of an equation of {lean}`a` by {lean}`b`. -/
theorem IsIntegralElem.mul_mem {a b : R} (ha : I.IsIntegralElem a) (hb : b ∈ J) :
    (I * J).IsIntegralElem (a * b) := by
  obtain ⟨p, hp, hcoeff, hpa⟩ := ha
  refine ⟨p.scaleRoots b, (monic_scaleRoots_iff b).mpr hp, fun i ↦ ?_, ?_⟩
  · rw [coeff_scaleRoots, natDegree_scaleRoots, mul_pow]
    exact mul_mem_mul (hcoeff i) (pow_mem_pow hb _)
  · rw [mul_comm, scaleRoots_eval_mul, hpa, mul_zero]

/-- The product of the integral closures is contained in the integral closure of the product:
$`\overline{I} \cdot \overline{J} \le \overline{I \cdot J}` (Huneke–Swanson, Remark 1.3.2 (4)). -/
theorem integralClosure_mul_integralClosure_le (I J : Ideal R) :
    I.integralClosure * J.integralClosure ≤ (I * J).integralClosure := by
  -- `I‾ * J ≤ (I * J)‾` for all `I`, `J`
  have key (I J : Ideal R) : I.integralClosure * J ≤ (I * J).integralClosure :=
    mul_le.mpr fun a ha b hb ↦
      mem_integralClosure_iff.mpr ((mem_integralClosure_iff.mp ha).mul_mem hb)
  calc I.integralClosure * J.integralClosure = J.integralClosure * I.integralClosure := mul_comm _ _
    _ ≤ (J * I.integralClosure).integralClosure := key J I.integralClosure
    _ = (I.integralClosure * J).integralClosure := by rw [mul_comm]
    _ ≤ (I * J).integralClosure.integralClosure := integralClosure_mono (key I J)
    _ = (I * J).integralClosure := integralClosure_idem _

attribute [local instance] Polynomial.algebra in
/-- The integral closure of the Rees algebra $`R[It]` in $`R[t]` is
$`\bigoplus_n \overline{I^n}\, t^n`: a polynomial is integral over $`R[It]` if and only if its
coefficient of $`t^n` lies in $`\overline{I^n}` for every $`n` (Huneke–Swanson, Proposition 5.2.1).
-/
theorem mem_integralClosure_reesAlgebra_iff (I : Ideal R) (f : R[X]) :
    f ∈ _root_.integralClosure (reesAlgebra I) R[X] ↔
      ∀ n, f.coeff n ∈ (I ^ n).integralClosure := by
  simp only [_root_.mem_integralClosure_iff, mem_integralClosure_pow_iff_isIntegral_monomial]
  refine ⟨fun hf n ↦ ?_, fun hf ↦ ?_⟩
  · -- Substitute `t ↦ t Y`: `f (t Y) = ∑ fₙ tⁿ Yⁿ` is integral over `R[It][Y]`, so each of its
    -- coefficients `fₙ tⁿ` is integral over `R[It]`.
    let φ : R[X] →ₐ[R] R[X][X] := aeval (C X * X)
    let ψ : reesAlgebra I →+* R[X][X] := (φ : R[X] →+* R[X][X]).comp (algebraMap _ _)
    have hψ (a : reesAlgebra I) : IsIntegral (reesAlgebra I)[X] (ψ a) := by
      obtain ⟨b, hb⟩ := (mem_lifts (f := algebraMap (reesAlgebra I) R[X]) _).mp <|
        (lifts_iff_coeff_lifts (ψ a)).mpr fun n ↦
          ⟨⟨_, reesAlgebra.monomial_coeff_mem a n⟩, (coeff_aeval_C_X_mul_Y _ n).symm⟩
      rw [← hb]
      exact isIntegral_algebraMap
    -- Pass `ψ.toAlgebra` explicitly: the instance on `R[X][X]` found by synthesis is through `C`.
    have hφf : IsIntegral (reesAlgebra I)[X] (φ f) :=
      @TauCeti.isIntegral_trans_common _ _ _ _ _ _ _ ψ.toAlgebra hψ _
        (RingHom.IsIntegralElem.map hf φ.toRingHom)
    simpa [φ] using isIntegral_iff_isIntegral_coeff.mp hφf n
  · rw [← f.sum_monomial_eq, Polynomial.sum_def]
    exact IsIntegral.sum _ fun n _ ↦ hf n

end Ideal

end
