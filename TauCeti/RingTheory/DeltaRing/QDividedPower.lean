/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.DeltaRing.Distinguished

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.Jacobson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The q-divided power operation on δ-rings

Fix a prime $`p`, a $`\delta`-ring $`D` and an element $`q : D`, and write
$`[p]_q = \sum_{i \in \operatorname{range}(p)} q^i`, given by {name}`TauCeti.QCrys.qInteger` applied
to $`q` and $`p` for the $`q`-analogue of $`p` (so that $`[p]_q \cdot (q - 1) = q^p - 1` and
$`[p]_1 = p`). This file develops the operation $`\gamma` underlying $`q`-divided powers and
$`q`-crystalline cohomology:

* the ideal $`N(D) = \varphi^{-1}([p]_q D)` of elements whose Frobenius is divisible by $`[p]_q`
  ({forward}`TauCeti.QCrys.frobeniusPreimageIdeal`);
* for $`x \in N(D)`, the element $`\gamma x = \varphi x / [p]_q - \delta x`
  ({forward}`TauCeti.QCrys.gamma`), characterised by
  $`[p]_q \cdot (\gamma x + \delta x) = \varphi x` ({forward}`TauCeti.QCrys.pAnalog_mul_gamma`), and
  unique when $`[p]_q` is a nonzerodivisor ({forward}`TauCeti.QCrys.gamma_eq_of_mul_eq`);
* the additivity and multiplicativity rules
  $`\gamma (x + y) = \gamma x + \gamma y + ((x + y)^p - x^p - y^p) / p` and
  $`\gamma(f \cdot x) = \varphi(f) \cdot \gamma(x) - x^p \cdot \delta(f)`
  ({forward}`TauCeti.QCrys.gamma_add`, {forward}`TauCeti.QCrys.gamma_mul`);
* for an ideal $`I`, the ideal {forward}`TauCeti.QCrys.gammaIdeal` of the $`x \in I \cap N(D)` with
  $`\gamma x \in I`. In particular the conditions $`\varphi (I) \subseteq [p]_q D` and
  $`\gamma (I) \subseteq I` defining a $`q`-PD pair may be checked on generators of $`I`
  ({forward}`TauCeti.QCrys.span_le_gammaIdeal_iff`);
* when $`\delta q = 0`: $`q - 1 \in N(D)` with $`\gamma (q - 1) = (q - 1) - \delta (q - 1)`
  ({forward}`TauCeti.QCrys.sub_one_mem_frobeniusPreimageIdeal`,
  {forward}`TauCeti.QCrys.gamma_sub_one`), where $`\delta (q - 1) \in (q - 1)`
  ({forward}`TauCeti.QCrys.delta_sub_one_mem`), so that the ideal $`(q - 1)` satisfies the
  conditions of a $`q`-PD ideal ({forward}`TauCeti.QCrys.span_sub_one_le_gammaIdeal`); and the
  congruence $`\delta [p]_q \equiv 1` modulo $`[p]_q`
  ({forward}`TauCeti.QCrys.delta_pAnalog_sub_one_mem`), which makes $`[p]_q` distinguished once it
  lies in the Jacobson radical ({forward}`TauCeti.QCrys.isDistinguished_qInteger_of_delta_eq_zero`);
* at $`q = 1`, where $`[p]_q = p`, the operation is $`x \mapsto x^p / p`: $`p \cdot \gamma(x) = x^p`
  ({forward}`TauCeti.QCrys.natCast_mul_gamma_of_eq_one`), and when $`p` is a nonzerodivisor the
  ideal $`(p)` satisfies the conditions of a $`q`-PD ideal
  ({forward}`TauCeti.QCrys.span_natCast_le_gammaIdeal`).

The congruence $`\delta [p]_q \equiv 1` is proved universally: $`\delta [p]_q` is the image under
$`X \mapsto q` of an integral polynomial $`G` with $`p \cdot G = [p]_{X^p} - [p]_X^p`, and since
$`[p]_X` is monic, $`[p]_X \mid p \cdot (G - 1)` forces $`[p]_X \mid G - 1` in $`\mathbb{Z}[X]`. No
hypothesis on $`p`-torsion in $`D` is needed.

## References

* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022),
  §16, Notation 16.1, Definition 16.2, Remark 16.6 and Corollary 16.8.
-/

public section

open Finset Polynomial

namespace TauCeti

namespace QCrys

open DeltaRing

variable (p : ℕ) [Fact p.Prime] {D : Type*} [CommRing D] [DeltaRing p D] (q : D)

/-- The ideal $`N(D) = \varphi^{-1}([p]_q D)` of a $`\delta`-ring {lean}`D` with an element
{lean}`q`: the elements whose Frobenius is divisible by $`[p]_q` = {lean}`qInteger q p` (Bhatt and
Scholze, *Prisms and prismatic cohomology*, Notation 16.1). -/
def frobeniusPreimageIdeal : Ideal D :=
  (Ideal.span {qInteger q p}).comap (frobenius p D)

variable {p q}

@[simp]
theorem mem_frobeniusPreimageIdeal {x : D} :
    x ∈ frobeniusPreimageIdeal p q ↔ qInteger q p ∣ frobenius p D x := by
  rw [frobeniusPreimageIdeal, Ideal.mem_comap, Ideal.mem_span_singleton]

open scoped Classical in
variable (p q) in
/-- The {lean}`q`-divided power operation $`\gamma x = \varphi x / [p]_q - \delta x` on
$`N(D) = \varphi^{-1}([p]_q D)`, where $`[p]_q` = {lean}`qInteger q p` (Bhatt and Scholze, _Prisms
and prismatic cohomology_, Notation 16.1). For $`x \in N(D)` it is characterised by
$`[p]_q \cdot (\gamma x + \delta x) = \varphi x` ({forward}`pAnalog_mul_gamma`), uniquely when
$`[p]_q` is a nonzerodivisor ({forward}`gamma_eq_of_mul_eq`). Outside $`N(D)` it is $`0`
({forward}`gamma_of_notMem`). -/
noncomputable def gamma (x : D) : D :=
  if h : qInteger q p ∣ frobenius p D x then h.choose - delta p x else 0

/-- The defining identity $`[p]_q \cdot (\gamma x + \delta x) = \varphi x` of the {lean}`q`-divided
power operation on $`N(D)`. -/
theorem pAnalog_mul_gamma {x : D} (hx : x ∈ frobeniusPreimageIdeal p q) :
    qInteger q p * (gamma p q x + delta p x) = frobenius p D x := by
  have h := mem_frobeniusPreimageIdeal.mp hx
  simp only [gamma, h, ↓reduceDIte, sub_add_cancel]
  exact h.choose_spec.symm

/-- Outside $`N(D)` the operation $`\gamma` takes the junk value $`0`. -/
theorem gamma_of_notMem {x : D} (hx : x ∉ frobeniusPreimageIdeal p q) : gamma p q x = 0 := by
  simp [gamma, mem_frobeniusPreimageIdeal.not.mp hx]

/-- When $`[p]_q` is a nonzerodivisor, $`\gamma x` is the unique {lean}`y` with
$`[p]_q \cdot (y + \delta x) = \varphi x`. -/
theorem gamma_eq_of_mul_eq (hq : IsRegular (qInteger q p)) {x y : D}
    (h : qInteger q p * (y + delta p x) = frobenius p D x) : gamma p q x = y := by
  have hx : x ∈ frobeniusPreimageIdeal p q := mem_frobeniusPreimageIdeal.mpr ⟨_, h.symm⟩
  exact add_right_cancel (hq.left ((pAnalog_mul_gamma hx).trans h.symm))

/-- When $`[p]_q` is a nonzerodivisor, $`\gamma x = y` if and only if
$`[p]_q \cdot (y + \delta x) = \varphi x`, for $`x \in N(D)`. -/
theorem gamma_eq_iff (hq : IsRegular (qInteger q p)) {x y : D}
    (hx : x ∈ frobeniusPreimageIdeal p q) :
    gamma p q x = y ↔ qInteger q p * (y + delta p x) = frobenius p D x :=
  ⟨fun h => h ▸ pAnalog_mul_gamma hx, gamma_eq_of_mul_eq hq⟩

@[simp]
theorem gamma_zero (hq : IsRegular (qInteger q p)) : gamma p q (0 : D) = 0 :=
  gamma_eq_of_mul_eq hq (by simp)

/-- The sum rule $`\gamma (x + y) = \gamma x + \gamma y + ((x + y)^p - x^p - y^p) / p`, where the
last quotient is the integral polynomial {lean}`-addCorrection p x y`. -/
theorem gamma_add (hq : IsRegular (qInteger q p)) {x y : D}
    (hx : x ∈ frobeniusPreimageIdeal p q) (hy : y ∈ frobeniusPreimageIdeal p q) :
    gamma p q (x + y) = gamma p q x + gamma p q y - addCorrection p x y := by
  refine gamma_eq_of_mul_eq hq ?_
  rw [map_add, ← pAnalog_mul_gamma hx, ← pAnalog_mul_gamma hy, delta_add]
  ring

/-- The product rule $`\gamma(f \cdot x) = \varphi(f) \cdot \gamma(x) - x^p \cdot \delta(f)` for
$`x \in N(D)` and any {lean}`f`. -/
theorem gamma_mul (hq : IsRegular (qInteger q p)) (f : D) {x : D}
    (hx : x ∈ frobeniusPreimageIdeal p q) :
    gamma p q (f * x) = frobenius p D f * gamma p q x - x ^ p * delta p f := by
  refine gamma_eq_of_mul_eq hq ?_
  rw [map_mul, ← pAnalog_mul_gamma hx, delta_mul, frobenius_apply]
  ring

/-- At $`q = 1`, where $`[p]_q = p`, the operation $`\gamma` is $`x \mapsto x^p / p`:
$`p \cdot \gamma(x) = x^p` for every $`x \in N(D)`. No condition on {lean}`p`-torsion in {lean}`D`
is needed. -/
theorem natCast_mul_gamma_of_eq_one (hq : q = 1) {x : D} (hx : x ∈ frobeniusPreimageIdeal p q) :
    (p : D) * gamma p q x = x ^ p := by
  subst hq
  have h := pAnalog_mul_gamma hx
  rw [qInteger_one_left, frobenius_apply] at h
  linear_combination h

section DeltaZero

variable (hq : delta p q = 0)
include hq

/-- If $`\delta q = 0`, then $`\varphi(q - 1) = [p]_q \cdot (q - 1)`. -/
theorem frobenius_sub_one_of_delta_eq_zero :
    frobenius p D (q - 1) = qInteger q p * (q - 1) := by
  rw [map_sub, map_one, frobenius_apply_of_delta_eq_zero hq, qInteger_mul_sub_one]

/-- If $`\delta q = 0`, then $`q - 1 \in N(D)`. -/
theorem sub_one_mem_frobeniusPreimageIdeal : q - 1 ∈ frobeniusPreimageIdeal p q :=
  mem_frobeniusPreimageIdeal.mpr ⟨_, frobenius_sub_one_of_delta_eq_zero hq⟩

/-- If $`\delta q = 0` and $`[p]_q` is a nonzerodivisor, then
$`\gamma (q - 1) = (q - 1) - \delta (q - 1)`. -/
theorem gamma_sub_one (hreg : IsRegular (qInteger q p)) :
    gamma p q (q - 1) = q - 1 - delta p (q - 1) :=
  gamma_eq_of_mul_eq hreg (by rw [sub_add_cancel, frobenius_sub_one_of_delta_eq_zero hq])

omit [Fact p.Prime] in
/-- If $`\delta q = 0`, then $`\delta (q - 1) \in (q - 1)`. -/
theorem delta_sub_one_mem : delta p (q - 1) ∈ Ideal.span {q - 1} := by
  -- By the sum rule `δ (q - 1) = addCorrection p q (-1) - addCorrection p 1 (-1)`, which vanishes
  -- modulo `q - 1`.
  have h : delta p (q - 1) = addCorrection p q (-1) - addCorrection p 1 (-1) := by
    rw [sub_eq_add_neg q, delta_add, hq, delta_neg, delta_one]
    ring
  have hq₁ : Ideal.Quotient.mk (Ideal.span {q - 1}) q = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [h, ← Ideal.Quotient.eq_zero_iff_mem]
  simp [map_addCorrection, hq₁]

/-- If $`\delta q = 0` and $`[p]_q` is a nonzerodivisor, then $`\gamma (q - 1) \in (q - 1)`. -/
theorem gamma_sub_one_mem (hreg : IsRegular (qInteger q p)) :
    gamma p q (q - 1) ∈ Ideal.span {q - 1} := by
  rw [gamma_sub_one hq hreg]
  exact sub_mem (Ideal.mem_span_singleton_self _) (delta_sub_one_mem hq)

omit [Fact p.Prime] in
/-- If $`\delta q = 0`, then
$`\delta [n]_q = \sum_{k < n} \operatorname{addCorrection}(p, [k]_q, q^k)`. -/
theorem delta_qInteger_of_delta_eq_zero (n : ℕ) :
    delta p (qInteger q n) = ∑ k ∈ range n, addCorrection p (qInteger q k) (q ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qInteger_succ, delta_add, ih, delta_pow_eq_zero hq, sum_range_succ, add_zero]

end DeltaZero

/-- The universal polynomial identity behind {forward}`delta_pAnalog_sub_one_mem`: in
$`\mathbb{Z}[X]`, the polynomial $`G = \sum_{k < p} \operatorname{addCorrection}(p, [k]_X, X^k)`
satisfies $`G \equiv 1` modulo $`[p]_X`. -/
private theorem qInteger_X_dvd_addCorrection_sum_sub_one :
    qInteger (X : ℤ[X]) p ∣ ∑ k ∈ range p, addCorrection p (qInteger X k) (X ^ k) - 1 := by
  simp only [qInteger_eq_sum]
  set Φ : ℤ[X] := ∑ i ∈ range p, X ^ i
  set G : ℤ[X] := ∑ k ∈ range p, addCorrection p (∑ i ∈ range k, (X : ℤ[X]) ^ i) (X ^ k)
  have hp : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- `p * G = ∑ k < p, X ^ (p * k) - Φ ^ p` by telescoping.
  have hG : (p : ℤ[X]) * G = ∑ k ∈ range p, ((X : ℤ[X]) ^ p) ^ k - Φ ^ p := by
    simp only [G, mul_sum, natCast_mul_addCorrection]
    have := sum_range_sub (fun k => (∑ i ∈ range k, (X : ℤ[X]) ^ i) ^ p) p
    simp only [sum_range_succ, sum_range_zero, zero_pow (Fact.out : p.Prime).ne_zero,
      sub_zero] at this
    rw [← this, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  -- Each `X ^ (p * k) - 1` is divisible by `X ^ p - 1 = Φ * (X - 1)`, so `Φ ∣ p * (G - 1)`.
  have hdvd : Φ ∣ (p : ℤ) • (G - 1) := by
    have h1 : Φ ∣ ∑ k ∈ range p, (((X : ℤ[X]) ^ p) ^ k - 1) := by
      refine dvd_sum fun k _ => ?_
      have := sub_dvd_pow_sub_pow ((X : ℤ[X]) ^ p) 1 k
      rw [one_pow, ← geom_sum_mul] at this
      exact (dvd_mul_right _ _).trans this
    rw [sum_sub_distrib, sum_const, card_range, nsmul_one] at h1
    rw [zsmul_eq_mul, Int.cast_natCast, mul_sub, hG, mul_one]
    convert h1.sub (dvd_pow_self Φ (Fact.out : p.Prime).ne_zero) using 1
    ring
  -- Since `Φ` is monic, the factor `p` cancels.
  have hΦ : Φ.Monic := monic_geom_sum_X (Fact.out : p.Prime).ne_zero
  rw [← modByMonic_eq_zero_iff_dvd hΦ] at hdvd ⊢
  rw [smul_modByMonic] at hdvd
  exact (smul_eq_zero.mp hdvd).resolve_left hp

/-- If $`\delta q = 0`, then $`\delta [p]_q \equiv 1` modulo $`[p]_q`, where $`[p]_q` =
{lean}`qInteger q p` (Bhatt and Scholze, _Prisms and prismatic cohomology_, Remark 16.6). This holds
in every $`\delta`-ring, with no condition on {lean}`p`-torsion. -/
theorem delta_pAnalog_sub_one_mem (hq : delta p q = 0) :
    delta p (qInteger q p) - 1 ∈ Ideal.span {qInteger q p} := by
  rw [Ideal.mem_span_singleton, delta_qInteger_of_delta_eq_zero hq]
  have := map_dvd (aeval q) (qInteger_X_dvd_addCorrection_sum_sub_one (p := p))
  simpa [map_addCorrection] using this

/-- If $`\delta q = 0` and $`[p]_q` lies in the Jacobson radical, then $`[p]_q` is distinguished. -/
theorem isDistinguished_qInteger_of_delta_eq_zero (hq : delta p q = 0)
    (hJ : qInteger q p ∈ Ring.jacobson D) : IsDistinguished p (qInteger q p) := by
  -- `δ [p]_q` is `1` modulo `[p]_q`, hence a unit.
  rw [isDistinguished_iff, ← sub_add_cancel (delta p (qInteger q p)) 1, add_comm,
    Ring.isUnit_add_iff_of_mem_jacobson
      ((Ideal.span_singleton_le_iff_mem _).2 hJ (delta_pAnalog_sub_one_mem hq))]
  exact isUnit_one

/-- For an ideal {lean}`I` of {lean}`D`, the ideal of $`x \in I` with $`\varphi x \in [p]_q D` and
$`\gamma x \in I`, where $`[p]_q` is assumed to be a nonzerodivisor. The conditions
$`\varphi (I) \subseteq [p]_q D` and $`\gamma (I) \subseteq I` say that {lean}`I ≤ gammaIdeal hq I`,
and can be checked on generators ({forward}`span_le_gammaIdeal_iff`). -/
def gammaIdeal (hq : IsRegular (qInteger q p)) (I : Ideal D) : Ideal D where
  carrier := {x | x ∈ I ∧ x ∈ frobeniusPreimageIdeal p q ∧ gamma p q x ∈ I}
  zero_mem' := ⟨I.zero_mem, Ideal.zero_mem _, by rw [gamma_zero hq]; exact I.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hxI, hxN, hxγ⟩ ⟨hyI, hyN, hyγ⟩
    refine ⟨I.add_mem hxI hyI, Ideal.add_mem _ hxN hyN, ?_⟩
    rw [gamma_add hq hxN hyN]
    exact I.sub_mem (I.add_mem hxγ hyγ) (addCorrection_mem_of_mem_left y hxI)
  smul_mem' := by
    rintro f x ⟨hxI, hxN, hxγ⟩
    refine ⟨I.mul_mem_left f hxI, Ideal.mul_mem_left _ f hxN, ?_⟩
    rw [smul_eq_mul, gamma_mul hq f hxN]
    exact I.sub_mem (I.mul_mem_left _ hxγ)
      (I.mul_mem_right _ (I.pow_mem_of_mem hxI p (Fact.out : p.Prime).pos))

@[simp]
theorem mem_gammaIdeal (hq : IsRegular (qInteger q p)) {I : Ideal D} {x : D} :
    x ∈ gammaIdeal hq I ↔ x ∈ I ∧ x ∈ frobeniusPreimageIdeal p q ∧ gamma p q x ∈ I :=
  Iff.rfl

theorem gammaIdeal_le (hq : IsRegular (qInteger q p)) (I : Ideal D) :
    gammaIdeal hq I ≤ I :=
  fun _ hx => hx.1

theorem gammaIdeal_le_frobeniusPreimageIdeal (hq : IsRegular (qInteger q p))
    (I : Ideal D) : gammaIdeal hq I ≤ frobeniusPreimageIdeal p q :=
  fun _ hx => hx.2.1

/-- Every {lean}`x ∈ gammaIdeal hq I` has $`\gamma x \in I`. -/
theorem gamma_mem_of_mem_gammaIdeal (hq : IsRegular (qInteger q p)) {I : Ideal D} {x : D}
    (hx : x ∈ gammaIdeal hq I) : gamma p q x ∈ I :=
  hx.2.2

/-- The conditions defining {lean}`gammaIdeal hq I` hold on the ideal generated by {lean}`S` as soon
as they hold on {lean}`S`. In particular $`\varphi(\operatorname{span}(S)) \subseteq [p]_q D` and
$`\gamma(\operatorname{span}(S)) \subseteq \operatorname{span}(S)` if and only if every $`s \in S`
has $`\varphi s \in [p]_q D` and $`\gamma(s) \in \operatorname{span}(S)`. -/
theorem span_le_gammaIdeal_iff (hq : IsRegular (qInteger q p)) {I : Ideal D}
    {S : Set D} :
    Ideal.span S ≤ gammaIdeal hq I ↔
      ∀ s ∈ S, s ∈ I ∧ s ∈ frobeniusPreimageIdeal p q ∧ gamma p q s ∈ I := by
  simp only [Ideal.span_le, Set.subset_def, SetLike.mem_coe, mem_gammaIdeal]

/-- If $`\delta q = 0` and $`[p]_q` is a nonzerodivisor, then the ideal $`(q - 1)` satisfies the
conditions $`\varphi (q - 1) \subseteq [p]_q D` and $`\gamma (q - 1) \subseteq (q - 1)` of a
{lean}`q`-PD ideal. -/
theorem span_sub_one_le_gammaIdeal (hq : delta p q = 0) (hreg : IsRegular (qInteger q p)) :
    Ideal.span {q - 1} ≤ gammaIdeal hreg (Ideal.span {q - 1}) :=
  (span_le_gammaIdeal_iff hreg).2 fun _ hs ↦ by
    rw [Set.mem_singleton_iff.1 hs]
    exact ⟨Ideal.mem_span_singleton_self _, sub_one_mem_frobeniusPreimageIdeal hq,
      gamma_sub_one_mem hq hreg⟩

/-- At $`q = 1`, where $`[p]_q = p`, the ideal $`(p)` of a {lean}`p`-torsion-free $`\delta`-ring
satisfies the conditions $`\varphi (p) \subseteq p D` and $`\gamma (p) \subseteq (p)` of a $`q`-PD
ideal. -/
theorem span_natCast_le_gammaIdeal (hreg : IsRegular (qInteger (1 : D) p)) :
    Ideal.span {(p : D)} ≤ gammaIdeal hreg (Ideal.span {(p : D)}) := by
  have hp : p.Prime := Fact.out
  have hB : IsRegular (p : D) := by rwa [qInteger_one_left] at hreg
  have hN : (p : D) ∈ frobeniusPreimageIdeal p (1 : D) :=
    mem_frobeniusPreimageIdeal.2 (by simp only [qInteger_one_left, map_natCast, dvd_refl])
  refine (span_le_gammaIdeal_iff hreg).2 fun _ hs ↦ ?_
  rw [Set.mem_singleton_iff.1 hs]
  refine ⟨Ideal.mem_span_singleton_self _, hN, ?_⟩
  -- `γ p = p ^ (p - 1)`.
  have h : (p : D) * gamma p 1 (p : D) = p * p ^ (p - 1) := by
    rw [natCast_mul_gamma_of_eq_one rfl hN, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  rw [hB.left h]
  exact Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (Nat.sub_pos_of_lt hp.one_lt)

end QCrys

end TauCeti
