/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.System
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.NumberTheory.NumberField.Discriminant.RootDiscr
import scripts.DocRoles

set_option doc.verso true

/-!
# Filling data

Fix a CM field $`E` with $`f` infinite places and a shape: $`\varrho` hyperbolic planes and a finite
set $`\kappa` of $`k` indices. Let $`G_1` be the unitary group of the split form of
$`\operatorname{diag}(1_{\kappa}, -1)` with $`\varrho` hyperbolic planes.

*Filling data* ({forward}`TauCeti.SecondMoment.Filling`) consist of a prime $`N \ge 5` and a finite
idele {forward (full := TauCeti.SecondMoment.Filling.π)}`π` with
$`\pi \operatorname{conj}(\pi) = N`; primes $`p_0, p_1 \ne N` and sets of $`f` chosen places above
them; a generator {forward (full := TauCeti.SecondMoment.Filling.ϖ)}`ϖ` of the different with
$`\operatorname{conj}(\varpi) = -\varpi`; a real
{forward (full := TauCeti.SecondMoment.Filling.b)}`b`; an open free subgroup $`K_X` of the
stabiliser of the standard lattice in $`U(X_0)(\mathbb{A}_f)`, $`X_0 = \mathcal{O}_E^{\kappa}`; and
a Bessel system with parameters $`(b, f)` at each infinite place.

Of the sizes relating {forward (full := TauCeti.SecondMoment.Filling.b)}`b`, $`\varrho`, $`k`, $`f`
and the root discriminant $`rd_E`, only $`(200 f k rd_E)^{1000} \le b`, $`2^{-\varrho} \le b^{-6}`,
$`1000 (2\varrho + 2)^9 \le k` and $`k \le f` are fields. The other sizes of the source, and the
integrality of {forward (full := TauCeti.SecondMoment.Filling.π)}`π`, are theorems.

## Main definitions

* {forward}`TauCeti.SecondMoment.Filling`: filling data for $`E`, $`\varrho`, $`\kappa` and the
  measures $`\mu`, $`\mu_q`.
* {forward}`TauCeti.SecondMoment.Filling.M`: the level $`M = p_0 p_1`.
* {forward}`TauCeti.SecondMoment.Filling.kappa`: the real numbers
  $`\kappa_v = M v(\varpi)/(2\pi i)`.
* {forward}`TauCeti.SecondMoment.Filling.besselDegree`: the product $`\deg = \prod_v \deg_v` of the
  degrees.

## Main results

* {forward}`TauCeti.SecondMoment.Filling.π_mem_integralAdeles`:
  {forward (full := TauCeti.SecondMoment.Filling.π)}`π` is integral.
* {forward}`TauCeti.SecondMoment.Filling.coe_kappa`: $`\kappa_v` is real.
* {forward}`TauCeti.SecondMoment.Filling.thousand_le_b`,
  {forward (full := TauCeti.SecondMoment.Filling.M_mem_Icc)}`M_mem_Icc`,
  {forward (full := TauCeti.SecondMoment.Filling.ten_pow_five_le)}`ten_pow_five_le`,
  {forward (full := TauCeti.SecondMoment.Filling.mul_finrank_le)}`mul_finrank_le`,
  {forward (full := TauCeti.SecondMoment.Filling.pow_seven_le_card)}`pow_seven_le_card` and their
  neighbours: the other size conditions.

## Implementation notes

The measures $`\mu` and $`\mu_q` on $`G_1` are parameters, as in {name}`TauCeti.BesselSystem`: they
stand for a Haar measure of $`G_1` and the measure of $`U \backslash G_1`. Freeness reads
$`\Gamma \sqcap g K_X g^{-1} = \bot` for the rational points $`\Gamma` and all $`g`
({name}`TauCeti.mackeySubgroup`), and $`t` vanishes modulo $`w` when $`|t_w| < 1`.

## References

* Adapted from the source's New.Filling, the source's New.Filling.M, the source's New.Filling.realM
  and the source's New.Filling.besselDegree in grh-lean (revision 72fead1, the file
  grh/src/New/Spanning/Unfolding/Setup.lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix MeasureTheory
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti.SecondMoment

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ϱ : ℕ)
  (κ : Type*) [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  (μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))))

/-- *Filling data* over the CM field {lean}`E`, for {lean}`ϱ` hyperbolic planes and the index set
{lean}`κ` of $`X_0`, with $`k = \#\kappa` and $`f` the number of infinite places of {lean}`E`. -/
@[ext]
structure Filling where
  /-- The prime {forward (full := TauCeti.SecondMoment.Filling.N)}`N`. -/
  N : ℕ
  /-- {name (full := TauCeti.SecondMoment.Filling.N)}`N` is prime. -/
  prime_N : N.Prime
  /-- $`5 \le N`. -/
  five_le_N : 5 ≤ N
  /-- The finite idele {forward (full := TauCeti.SecondMoment.Filling.π)}`π`. -/
  π : 𝔸ᶠ[E]ˣ
  /-- $`\pi \operatorname{conj}(\pi) = N`. -/
  π_mul_star : (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = N
  /-- At each finite place {lean}`w`, $`\pi_w` is a unit, or {lean}`w` has norm
  {name (full := TauCeti.SecondMoment.Filling.N)}`N` and $`\pi_{\operatorname{conj}(w)}` is a unit.
-/
  π_unit_or (w : HeightOneSpectrum (𝓞 E)) : Valued.v ((π : 𝔸ᶠ[E]) w) = 1 ∨
    Ideal.absNorm w.asIdeal = N ∧ Valued.v ((π : 𝔸ᶠ[E]) w.conjPlace) = 1
  /-- The primes $`p_0, p_1`. -/
  p : Fin 2 → ℕ
  /-- $`p_i` is prime. -/
  prime_p (i : Fin 2) : (p i).Prime
  /-- $`p_i \ne N`. -/
  p_ne_N (i : Fin 2) : p i ≠ N
  /-- The parameter {forward (full := TauCeti.SecondMoment.Filling.b)}`b`. -/
  b : ℝ
  /-- $`b^{10} \le p_i`. -/
  pow_ten_le_p (i : Fin 2) : b ^ 10 ≤ p i
  /-- $`p_i \le b^{11}`. -/
  p_le_pow_eleven (i : Fin 2) : (p i : ℝ) ≤ b ^ 11
  /-- The places chosen for $`p_i`. -/
  chosen : Fin 2 → Finset (HeightOneSpectrum (𝓞 E))
  /-- $`f` places are chosen for each $`p_i`. -/
  card_chosen (i : Fin 2) : (chosen i).card = Fintype.card (InfinitePlace E)
  /-- The places chosen for $`p_i` have norm $`p_i`. -/
  absNorm_of_mem_chosen {i : Fin 2} {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ chosen i → Ideal.absNorm w.asIdeal = p i
  /-- No place is chosen twice. -/
  disjoint_chosen : Disjoint (chosen 0) (chosen 1)
  /-- No conjugate of a chosen place is chosen. -/
  conjPlace_notMem_chosen {i j : Fin 2} {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ chosen i → w.conjPlace ∉ chosen j
  /-- $`M = p_0 p_1` divides an integral adele {lean}`t` exactly when {lean}`t` and {lean}`conj t`
  vanish modulo every chosen place. -/
  dvd_iff (t : FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    ((p 0 * p 1 : ℕ) : FiniteAdeleRing.integralAdeles (𝓞 E) E) ∣ t ↔
      ∀ i, ∀ w ∈ chosen i, Valued.v ((t : 𝔸ᶠ[E]) w) < 1 ∧ Valued.v (star (t : 𝔸ᶠ[E]) w) < 1
  /-- The generator {forward (full := TauCeti.SecondMoment.Filling.ϖ)}`ϖ` of the different. -/
  ϖ : 𝓞 E
  /-- {forward_lean}`conj ϖ = -ϖ`. -/
  conj_ϖ : ringOfIntegersComplexConj E ϖ = -ϖ
  /-- {name (full := TauCeti.SecondMoment.Filling.ϖ)}`ϖ` generates the different of {lean}`E`. -/
  differentIdeal_eq : differentIdeal ℤ (𝓞 E) = Ideal.span {ϖ}
  /-- $`(200 f k rd_E)^{1000} \le b`. -/
  pow_le_b : (200 * Fintype.card (InfinitePlace E) * Fintype.card κ * rootDiscr E) ^ 1000 ≤ b
  /-- $`2^{-\varrho} \le b^{-6}`. -/
  inv_two_pow_le : 2⁻¹ ^ ϱ ≤ b⁻¹ ^ 6
  /-- $`1000 (2\varrho + 2)^9 \le k`. -/
  pow_le_card : 1000 * (2 * ϱ + 2) ^ 9 ≤ Fintype.card κ
  /-- $`k \le f`. -/
  card_le : Fintype.card κ ≤ Fintype.card (InfinitePlace E)
  /-- The level $`K_X`. -/
  level : Subgroup (finiteAdelicUnitaryGroup E κ)
  /-- $`K_X` is an open subgroup of the stabiliser of the standard lattice. -/
  isUnitaryLevel : IsUnitaryLevel level
  /-- $`K_X` is free. -/
  free (g : finiteAdelicUnitaryGroup E κ) :
    mackeySubgroup g level (FramedHermitianSpace.standard E κ).finiteRationalPoints = ⊥
  /-- A Bessel system with parameters $`(b, f)` at each infinite place. -/
  besselSystem : InfinitePlace E → BesselSystem ϱ 1 μ μq b (Fintype.card (InfinitePlace E))

namespace Filling

variable {E ϱ κ μ μq} (S : Filling E ϱ κ μ μq)

/-- The level $`M = p_0 p_1`. -/
abbrev M : ℕ := S.p 0 * S.p 1

/-- The real number $`\kappa_v = M v(\varpi)/(2\pi i)`, where $`v(\varpi)`, i.e.
{lean}`Φ.embedding v S.ϖ` for a CM type {lean}`Φ`, taken as the real part
({forward}`TauCeti.SecondMoment.Filling.coe_kappa`). -/
noncomputable def kappa (Φ : CMType E) (v : InfinitePlace E) : ℝ :=
  (S.M * Φ.embedding v S.ϖ / (2 * Real.pi * Complex.I)).re

/-- The product $`\deg = \prod_v \deg_v` of the degrees of the Bessel systems. -/
noncomputable def besselDegree : ℝ := ∏ v, (S.besselSystem v).deg

/-- The defining formula of {name}`TauCeti.SecondMoment.Filling.besselDegree`. -/
theorem besselDegree_def : S.besselDegree = ∏ v, (S.besselSystem v).deg :=
  (rfl)

/-- The product of the degrees is positive. -/
theorem besselDegree_pos : 0 < S.besselDegree :=
  Finset.prod_pos fun v _ ↦ (S.besselSystem v).deg_pos

/-- The defining formula of {name}`TauCeti.SecondMoment.Filling.kappa`. -/
theorem kappa_def (Φ : CMType E) (v : InfinitePlace E) :
    S.kappa Φ v = (S.M * Φ.embedding v S.ϖ / (2 * Real.pi * Complex.I)).re :=
  (rfl)

/-- $`\kappa_v` is real: it equals $`M v(\varpi)/(2\pi i)`. -/
theorem coe_kappa (Φ : CMType E) (v : InfinitePlace E) :
    (S.kappa Φ v : ℂ) = S.M * Φ.embedding v S.ϖ / (2 * Real.pi * Complex.I) := by
  have h : conj (Φ.embedding v (S.ϖ : E)) = -Φ.embedding v (S.ϖ : E) := by
    rw [← complexEmbedding_complexConj, ← coe_ringOfIntegersComplexConj, S.conj_ϖ]
    simp
  rw [kappa, ← Complex.conj_eq_iff_re]
  simp [h, map_ofNat]

/-- {name}`π` is an integral finite adele. -/
theorem π_mem_integralAdeles : (S.π : 𝔸ᶠ[E]) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  -- `π_w` is a unit, or `|π_w| = |N|_w` since `π_{conj w}` is a unit.
  refine FiniteAdeleRing.mem_integralAdeles.mpr fun w ↦ ?_
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  obtain h | ⟨-, h⟩ := S.π_unit_or w
  · exact h.le
  have hN := congrArg (fun a : 𝔸ᶠ[E] ↦ Valued.v (a w)) S.π_mul_star
  simp only [FiniteAdeleRing.mul_apply, map_mul, FiniteAdeleRing.valued_star_apply, h,
    mul_one] at hN
  rw [hN, ← HeightOneSpectrum.mem_adicCompletionIntegers]
  exact FiniteAdeleRing.mem_integralAdeles.mp
    ((FiniteAdeleRing.integralAdeles _ E).natCast_mem _) w

include S in
/-- The factors of $`200 f k rd_E`: $`1 \le f`, $`1000 \le k` and $`1 \le rd_E`. -/
private theorem factors : (1 : ℝ) ≤ Fintype.card (InfinitePlace E) ∧
    (1000 : ℝ) ≤ Fintype.card κ ∧ 1 ≤ rootDiscr E :=
  ⟨by exact_mod_cast Fintype.card_pos, by exact_mod_cast
    (Nat.le_mul_of_pos_right _ (by positivity)).trans S.pow_le_card,
    TauCeti.NumberField.one_le_rootDiscr E⟩

/-- The sizes bounded by {name}`b`, proved together. -/
private theorem le_b : 1000 ≤ S.b ∧ (Fintype.card (InfinitePlace E) : ℝ) ≤ S.b / 1000 ∧
    (Fintype.card κ : ℝ) ≤ S.b ∧ rootDiscr E ≤ S.b ∧ (ϱ + 1 : ℝ) ≤ S.b := by
  obtain ⟨hf, hk, hrd⟩ := S.factors
  have := mul_le_mul hf hk (by norm_num) (by positivity)
  have := mul_le_mul hf hrd zero_le_one (by positivity)
  have := mul_le_mul hk hrd (by norm_num) (by positivity)
  have hb := (le_self_pow₀ (by nlinarith) (by norm_num)).trans S.pow_le_b
  have := S.pow_le_card
  have hϱ : (ϱ + 1 : ℝ) ≤ Fintype.card κ := by
    exact_mod_cast (by nlinarith [Nat.le_self_pow (by norm_num : 9 ≠ 0) (2 * ϱ + 2)] :
      ϱ + 1 ≤ Fintype.card κ)
  rw [le_div_iff₀ (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- $`1000 \le b`. -/
theorem thousand_le_b : 1000 ≤ S.b := S.le_b.1

/-- $`f \le b/1000`. -/
theorem card_infinitePlace_le_div : (Fintype.card (InfinitePlace E) : ℝ) ≤ S.b / 1000 := S.le_b.2.1

/-- $`k \le b`. -/
theorem card_le_b : (Fintype.card κ : ℝ) ≤ S.b := S.le_b.2.2.1

/-- $`rd_E \le b`. -/
theorem rootDiscr_le_b : rootDiscr E ≤ S.b := S.le_b.2.2.2.1

/-- $`\varrho + 1 \le b`. -/
theorem succ_le_b : (ϱ + 1 : ℝ) ≤ S.b := S.le_b.2.2.2.2

/-- $`b^{19} \le M \le b^{23}`. -/
theorem M_mem_Icc : (S.M : ℝ) ∈ Set.Icc (S.b ^ 19) (S.b ^ 23) := by
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  have := pow_le_pow_right₀ hb (by norm_num : 19 ≤ 20)
  have := pow_le_pow_right₀ hb (by norm_num : 22 ≤ 23)
  have := S.pow_ten_le_p 0
  have := S.p_le_pow_eleven 1
  push_cast [M]
  constructor <;> nlinarith [S.pow_ten_le_p 1, S.p_le_pow_eleven 0, (S.p 0).cast_nonneg (α := ℝ),
    pow_pos (by linarith : (0 : ℝ) < S.b) 10]

/-- $`b^6 \le 2^{\varrho}`, a restatement of $`2^{-\varrho} \le b^{-6}`. -/
theorem pow_six_le_two_pow : S.b ^ 6 ≤ 2 ^ ϱ := by
  have h := S.inv_two_pow_le
  rw [inv_pow, inv_pow] at h
  exact (inv_le_inv₀ (by positivity) (pow_pos (by linarith [S.thousand_le_b]) 6)).mp h

include S in
/-- $`10^5 \le \varrho`, a consequence of the size conditions on {name}`b`. -/
theorem ten_pow_five_le : 10 ^ 5 ≤ ϱ := by
  -- `2¹⁰²⁰⁰⁰ ≤ (200 f k rd_E)⁶⁰⁰⁰ ≤ b⁶ ≤ 2^ϱ`.
  obtain ⟨hf, hk, hrd⟩ := S.factors
  have h1 : (2 : ℝ) ^ 17 ≤
      200 * Fintype.card (InfinitePlace E) * Fintype.card κ * rootDiscr E := by
    nlinarith [mul_le_mul hf hk (by norm_num) (by positivity)]
  have h2 : (2 : ℝ) ^ (17 * 1000 * 6) ≤ 2 ^ ϱ := by
    rw [pow_mul, pow_mul]
    exact (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 _).trans S.pow_le_b) 6).trans S.pow_six_le_two_pow
  have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
  omega

include S in
/-- $`(\varrho + 1)[E : \mathbb{Q}] \le 2^{2\varrho}`. -/
theorem mul_finrank_le : (ϱ + 1) * Module.finrank ℚ E ≤ 2 ^ (2 * ϱ) := by
  have hf : Module.finrank ℚ E ≤ 2 * Fintype.card (InfinitePlace E) := by
    grind [IsTotallyComplex.finrank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  have hb : 1 ≤ S.b := by linarith [S.thousand_le_b]
  have h2f : (2 * Fintype.card (InfinitePlace E) : ℝ) ≤ 2 ^ ϱ := by
    nlinarith [S.card_infinitePlace_le_div, S.pow_six_le_two_pow,
      le_self_pow₀ hb (by norm_num : (6 : ℕ) ≠ 0)]
  have hϱ : (ϱ + 1 : ℝ) ≤ 2 ^ ϱ := by exact_mod_cast Nat.lt_two_pow_self
  rw [pow_mul', sq]
  exact (Nat.mul_le_mul_left _ hf).trans
    (by exact_mod_cast mul_le_mul hϱ h2f (by positivity) (by positivity))

include S in
/-- With $`n = \varrho + 1`: $`10^{10} n^4 \le n^6`. -/
theorem ten_pow_mul_pow_four_le : 10 ^ 10 * (ϱ + 1) ^ 4 ≤ (ϱ + 1) ^ 6 := by
  have h2 : 10 ^ 10 ≤ (ϱ + 1) ^ 2 := by nlinarith [S.ten_pow_five_le]
  nlinarith [Nat.zero_le ((ϱ + 1) ^ 4)]

include S in
/-- With $`n = \varrho + 1`: $`3 n^6 + 12 \le n^7`. -/
theorem three_mul_pow_six_add_le : 3 * (ϱ + 1) ^ 6 + 12 ≤ (ϱ + 1) ^ 7 := by
  have hϱ := S.ten_pow_five_le
  rw [pow_succ _ 6]
  nlinarith [Nat.one_le_pow 6 (ϱ + 1) (by omega)]

include S in
/-- With $`n = \varrho + 1`: $`n^7 \le k`. -/
theorem pow_seven_le_card : (ϱ + 1) ^ 7 ≤ Fintype.card κ :=
  ((Nat.pow_le_pow_right (by omega) (by norm_num : 7 ≤ 9)).trans
    ((Nat.pow_le_pow_left (by omega) 9).trans (Nat.le_mul_of_pos_left _ (by norm_num)))).trans
    S.pow_le_card

end Filling

end TauCeti.SecondMoment
