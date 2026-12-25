/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
public import TauCeti.NumberTheory.NumberField.Internal.QuadraticIntegralBasis
public import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.QuadraticAlgebra
public import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.NumberTheory.LegendreSymbol.NormForm
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.Norm.Quadratic
import TauCeti.NumberTheory.NumberField.IntegralSqrt
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The ring of integers of a quadratic field

For a quadratic number field $`K = \mathbb{Q}(\sqrt{d})` — presented by an algebraic integer
$`\theta : \mathcal{O} K` with $`\operatorname{minpoly}(\mathbb{Z}, \theta) = X^2 - d` and
$`\operatorname{Algebra.adjoin}(\mathbb{Q}, \{\theta\}) = \top` — with $`d` squarefree, the ring
of integers depends on $`d \bmod 4`:

* $`d \not\equiv 1 \pmod 4`: $`\mathcal{O} K = \mathbb{Z}[\theta]`,
  $`\mathcal{O} K \simeq_{\mathbb{Z}\text{-alg}} \operatorname{QuadraticAlgebra}(\mathbb{Z}, d, 0)`,
  and {name}`NumberField.discr` $`K = 4 \cdot d`;
* $`d \equiv 1 (\operatorname{mod}(4))`: $`\mathcal{O} K = \mathbb{Z}[\omega]` with
  $`\omega = (1+\theta)/2` = {name}`NumberField.halfGen`,
  $`\mathcal{O} K \simeq_{\mathbb{Z}\text{-alg}} \operatorname{QuadraticAlgebra}(\mathbb{Z}, (d - 1) / 4, 1)`,
  and {name}`NumberField.discr` $`K = d`.

The content is the "no more integers" step: an algebraic integer $`z` with
$`(z : K) = a + b\cdot\theta` ($`a, b : \mathbb{Q}`) has $`2a \in \mathbb{Z}` and
$`a^2 - d\cdot b^2 \in \mathbb{Z}` (its trace and norm), whence $`2a, 2b \in \mathbb{Z}` (using that
$`d` is squarefree), and the residue $`a^2 \equiv d\cdot b^2(\operatorname{mod}(4))` fixes the
coordinates: $`2a, 2b` are both even when {forward_lean}`d % 4 ≠ 1`, and are equal mod $`2` (so
$`z \in \mathbb{Z} + \mathbb{Z}\cdot\omega`) when $`d \equiv 1 (\operatorname{mod}(4))`.

The same coordinates give the *norm form* of $`K`: writing the trace as $`A` and twice the second
coordinate as $`B`, the norm of $`z` is $`(A^2 - d\cdot B^2)/4`, and the factor $`4` disappears when
$`d \not\equiv 1 \pmod 4` because the coordinates are then integers.

Reducing the norm form modulo a prime $`p \mid d` shows that an algebraic integer of norm $`-1`
makes $`-1` a square modulo $`p`. So no algebraic integer, and in particular no unit, has norm $`-1`
when some prime $`p \equiv 3 (\operatorname{mod}(4))` divides $`d`.

## Main results

* {forward}`NumberField.adjoin_gen_eq_top_of_mod_four_ne_one`: $`\mathcal{O} K = \mathbb{Z}[\theta]`
  for {forward_lean}`d % 4 ≠ 1`.
* {forward}`TauCeti.NumberField.ringOfIntegersAlgEquivGen`:
  $`\mathcal{O} K \simeq_{\mathbb{Z}\text{-alg}} \operatorname{QuadraticAlgebra}(\mathbb{Z}, d, 0)`
  for {forward_lean}`d % 4 ≠ 1`.
* {forward}`NumberField.discr_eq_four_mul_of_mod_four_ne_one`: $`\operatorname{discr}(K) = 4d` for
  {forward_lean}`d % 4 ≠ 1`.
* {forward}`NumberField.adjoin_halfGen_eq_top_of_mod_four_eq_one`:
  $`\mathcal{O} K = \mathbb{Z}[(1+\theta)/2]` for $`d \equiv 1`.
* {forward}`TauCeti.NumberField.ringOfIntegersAlgEquivHalfGen`:
  $`\mathcal{O} K \simeq_{\mathbb{Z}\text{-alg}} \operatorname{QuadraticAlgebra}(\mathbb{Z}, (d - 1) / 4, 1)`
  for $`d \equiv 1`.
* {forward}`NumberField.minpoly_halfGen`: the minimal polynomial of $`(1+\theta)/2` is
  $`X^2 - X + (1-d)/4`.
* {forward}`NumberField.adjoin_rat_halfGen_eq_top`: $`(1+\theta)/2` generates $`K` over
  $`\mathbb{Q}`.
* {forward}`NumberField.discr_eq_of_squarefree_of_mod_four_eq_one`: $`\operatorname{discr}(K) = d`
  for $`d \equiv 1`.
* {forward}`TauCeti.NumberField.prod_dvd_natAbs_of_mod_four_eq_one` and
  {forward}`TauCeti.NumberField.prod_dvd_two_mul_natAbs_of_mod_four_ne_one`: a finite set of primes
  dividing the discriminant of $`\mathbb{Q}(\sqrt{d})` has product dividing $`|d|` (for
  $`d \equiv 1`) or $`2\,|d|` (otherwise).
* {forward}`NumberField.exists_sq_sub_mul_sq_eq_four_mul_norm`: the norm form
  $`4\cdot N(z) = A^2 - d\cdot B^2`, and
  {forward}`NumberField.exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one`: $`N(z) = A^2 - d\cdot B^2`
  for $`d \not\equiv 1`.
* {forward}`TauCeti.NumberField.isSquare_neg_one_of_norm_eq_neg_one`: an algebraic integer of norm
  $`-1` makes $`-1` a square modulo every prime dividing $`d`.
* {forward}`TauCeti.NumberField.norm_ne_neg_one_of_mod_four_eq_three_of_dvd`: if a natural number
  $`p \equiv 3 (\operatorname{mod}(4))` divides $`d` (so some prime factor of $`p` is
  $`\equiv 3 (\operatorname{mod}(4))`), no algebraic integer has norm $`-1`.
-/

public section

open Polynomial NumberField Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- If {lean}`d` is squarefree and $`d \cdot B^2` is an integer for a rational {lean}`B`, then
{lean}`B` is an integer: the reduced denominator squared divides {lean}`d`, so is a unit. -/
private theorem den_eq_one_of_squarefree_mul_sq_isInt {d : ℤ} (hd : Squarefree d) {B : ℚ} {m : ℤ}
    (h : (d : ℚ) * B ^ 2 = (m : ℚ)) : B.den = 1 := by
  have hden : (B.den : ℚ) ≠ 0 := by exact_mod_cast B.den_ne_zero
  -- Clear denominators: `d * B.num² = m * B.den²` in `ℤ`.
  have hnumden : (B.num : ℚ) = B * (B.den : ℚ) := (div_eq_iff hden).mp (Rat.num_div_den B)
  have key : (d : ℚ) * (B.num : ℚ) ^ 2 = (m : ℚ) * (B.den : ℚ) ^ 2 := by
    have hsq : (B.num : ℚ) ^ 2 = B ^ 2 * (B.den : ℚ) ^ 2 := by rw [hnumden]; ring
    rw [hsq, ← mul_assoc, h]
  have keyZ : d * B.num ^ 2 = m * (B.den : ℤ) ^ 2 := by exact_mod_cast key
  -- `B.den² ∣ d`, using `gcd(B.num, B.den) = 1`.
  have hdvd : ((B.den : ℤ)) ^ 2 ∣ d * B.num ^ 2 := ⟨m, by rw [keyZ]; ring⟩
  have hcop : IsCoprime (B.num) ((B.den : ℤ)) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using B.reduced)
  have hcop2 : IsCoprime ((B.den : ℤ) ^ 2) (B.num ^ 2) := hcop.symm.pow
  have hdvdd : ((B.den : ℤ)) ^ 2 ∣ d := hcop2.dvd_of_dvd_mul_right hdvd
  have hunit : IsUnit ((B.den : ℤ)) := hd _ (by rw [← pow_two]; exact hdvdd)
  have hb1 : (B.den : ℤ) = 1 := by
    rcases Int.isUnit_iff.mp hunit with h1 | h1
    · exact h1
    · have _hpos : (0 : ℤ) < (B.den : ℤ) := by exact_mod_cast B.pos
      omega
  exact_mod_cast hb1

variable {θ : 𝓞 K} {d : ℤ}

/-- *Trace and norm of a quadratic algebraic integer are integers.* For {lean}`z : 𝓞 K` with
$`(z : K) = a + c\cdot\theta`, both $`2a` (the trace) and $`a^2 - d\cdot c^2` (the norm) are
integers. -/
private theorem exists_intCast_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {z : 𝓞 K} {a c : ℚ}
    (hz : (z : K) = algebraMap ℚ K a + algebraMap ℚ K c * (θ : K)) :
    (∃ A : ℤ, (A : ℚ) = 2 * a) ∧ (∃ N : ℤ, (N : ℚ) = a ^ 2 - (d : ℚ) * c ^ 2) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨finrank_rat_eq_two hmin hgen⟩
  -- Trace: `Tr z = 2a` since `Tr θ = 0`.
  have htr : Algebra.trace ℚ K (z : K) = 2 * a := by
    rw [hz, Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul ℚ K c a (θ : K),
      trace_gen_eq_zero hmin]
    ring
  have hAex : ∃ A : ℤ, (A : ℚ) = 2 * a :=
    ⟨Algebra.trace ℤ (𝓞 K) z, by rw [Algebra.coe_trace_int, htr]⟩
  refine ⟨hAex, ?_⟩
  obtain ⟨A, hA⟩ := hAex
  -- Norm: `z` satisfies `z² - (2a)·z + (a²-dc²) = 0`, so `a²-dc² = (2a)·z - z² ∈ 𝓞 K ∩ ℚ = ℤ`.
  have hroot : (z : K) ^ 2 - algebraMap ℚ K (2 * a) * (z : K)
      + algebraMap ℚ K (a ^ 2 - (d : ℚ) * c ^ 2) = 0 := by
    have hθ : (θ : K) ^ 2 = algebraMap ℚ K ((d : ℤ) : ℚ) := coe_gen_sq_ratCast hmin
    rw [hz]
    simp only [map_mul, map_sub, map_pow, map_ofNat]
    linear_combination (algebraMap ℚ K c) ^ 2 * hθ
  have hmem : algebraMap ℚ K (a ^ 2 - (d : ℚ) * c ^ 2) ∈ (algebraMap (𝓞 K) K).range := by
    refine ⟨algebraMap ℤ (𝓞 K) A * z - z ^ 2, ?_⟩
    have heq : algebraMap ℚ K (a ^ 2 - (d : ℚ) * c ^ 2)
        = algebraMap ℤ K A * (z : K) - (z : K) ^ 2 := by
      have : algebraMap ℚ K (2 * a) = algebraMap ℤ K A := by
        rw [← hA, IsScalarTower.algebraMap_apply ℤ ℚ K]; norm_num
      rw [this] at hroot; linear_combination hroot
    rw [heq, map_sub, map_mul, map_pow, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K,
      RingOfIntegers.coe_eq_algebraMap]
  obtain ⟨w, hw⟩ := hmem
  obtain ⟨N, rfl⟩ := RingOfIntegers.exists_intCast_eq_of_coe_mem_range (y := w) ⟨_, hw.symm⟩
  exact ⟨N, (algebraMap ℚ K).injective (by simpa using hw)⟩

/-- *Parity from the norm residue.* If $`A^2 - d\cdot B^2 = 4N` with
$`d \equiv 2, 3 (\operatorname{mod}(4))`, then {lean}`A` and {lean}`B` are both even: squares are
$`0, 1 \pmod 4`, so $`A^2 \equiv d\cdot B^2(\operatorname{mod}(4))` is impossible unless {lean}`B`
(hence {lean}`A`) is even. -/
private theorem two_dvd_of_sq_sub_mul_sq {A B N : ℤ} (hd4 : d % 4 = 2 ∨ d % 4 = 3)
    (h : A ^ 2 - d * B ^ 2 = 4 * N) : 2 ∣ A ∧ 2 ∣ B := by
  have key : ∀ x y w : ZMod 4, (w = 2 ∨ w = 3) → x ^ 2 - w * y ^ 2 = 0 →
      (x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2) := by decide
  have hw : (d : ZMod 4) = 2 ∨ (d : ZMod 4) = 3 := by
    rcases hd4 with h1 | h1
    · left
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 2) 4).mpr (by omega)
      push_cast at h0; exact sub_eq_zero.mp h0
    · right
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 3) 4).mpr (by omega)
      push_cast at h0; exact sub_eq_zero.mp h0
  have heq0 : (A : ZMod 4) ^ 2 - (d : ZMod 4) * (B : ZMod 4) ^ 2 = 0 := by
    have hc : ((A ^ 2 - d * B ^ 2 : ℤ) : ZMod 4) = ((4 * N : ℤ) : ZMod 4) := by rw [h]
    push_cast at hc
    rw [hc, (by decide : (4 : ZMod 4) = 0)]; ring
  obtain ⟨hA, hB⟩ := key _ _ _ hw heq0
  refine ⟨?_, ?_⟩
  · rcases hA with h0 | h2
    · exact dvd_trans (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd A 4).mp h0)
    · have h0 : ((A - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h2]; ring
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - 2) 4).mp h0; omega
  · rcases hB with h0 | h2
    · exact dvd_trans (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd B 4).mp h0)
    · have h0 : ((B - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h2]; ring
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (B - 2) 4).mp h0; omega

/-- *Parity from the norm residue, $`d \equiv 1 (\operatorname{mod}(4))`.* If
$`A^2 - d\cdot B^2 = 4N` then $`A \equiv B(\operatorname{mod}(2))`: in {lean}`ZMod 4`, $`A^2 = B^2`
forces $`A - B \in \{0, 2\}`. -/
private theorem two_dvd_sub_of_sq_sub_mul_sq {A B N : ℤ} (hd4 : d % 4 = 1)
    (h : A ^ 2 - d * B ^ 2 = 4 * N) : 2 ∣ (A - B) := by
  have key : ∀ x y : ZMod 4, x ^ 2 - (1 : ZMod 4) * y ^ 2 = 0 → x - y = 0 ∨ x - y = 2 := by decide
  have hd1 : (d : ZMod 4) = 1 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (d - 1) 4).mpr (by omega)
    push_cast at h0; exact sub_eq_zero.mp h0
  have heq0 : (A : ZMod 4) ^ 2 - (1 : ZMod 4) * (B : ZMod 4) ^ 2 = 0 := by
    have hc : ((A ^ 2 - d * B ^ 2 : ℤ) : ZMod 4) = ((4 * N : ℤ) : ZMod 4) := by rw [h]
    push_cast at hc
    rw [← hd1, hc, (by decide : (4 : ZMod 4) = 0)]; ring
  rcases key _ _ heq0 with h0 | h2
  · have h0' : ((A - B : ℤ) : ZMod 4) = 0 := by push_cast; exact h0
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - B) 4).mp h0'; omega
  · have h0' : ((A - B - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h2]; ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (A - B - 2) 4).mp h0'; omega

/-- *Shared half-integer coordinate/norm data.* For squarefree {lean}`d` and any {lean}`z : 𝓞 K`,
the $`\{1, \theta\}`-coordinates of {lean}`z` are half-integers:
$`z = (A/2)\cdot1 + (B/2)\cdot\theta` with $`A` its trace and $`B` twice its second coordinate, and
the norm relation $`A^2 - d\cdot B^2 = 4N` holds for some $`N : \mathbb{Z}`. Both congruence
branches read off their integral basis from this by the appropriate parity argument
({name}`two_dvd_of_sq_sub_mul_sq` for $`d \not\equiv 1`, {name}`two_dvd_sub_of_sq_sub_mul_sq` for
$`d \equiv 1 (\operatorname{mod}(4))`). -/
private theorem exists_half_int_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (z : 𝓞 K) :
    ∃ A B N : ℤ, (z : K) = algebraMap ℚ K ((A : ℚ) / 2) + algebraMap ℚ K ((B : ℚ) / 2) * (θ : K)
      ∧ A ^ 2 - d * B ^ 2 = 4 * N := by
  have hfr := finrank_rat_eq_two hmin hgen
  obtain ⟨bs, hbs, _⟩ := Internal.exists_basis_eq_one_self_of_notMem_range_of_isIntegral
    hfr (gen_notMem_range hmin) θ.isIntegral_coe
  set a := bs.repr (z : K) 0
  set c := bs.repr (z : K) 1
  have hz : (z : K) = algebraMap ℚ K a + algebraMap ℚ K c * (θ : K) := by
    have hsum := bs.sum_repr (z : K)
    rw [Fin.sum_univ_two, hbs] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    rw [← hsum, Algebra.smul_def, Algebra.smul_def, mul_one]
  obtain ⟨⟨A, hA⟩, ⟨N, hN⟩⟩ := exists_intCast_coords hmin hgen hz
  -- `2c ∈ ℤ` from squarefreeness (`d·(2c)² = A² - 4N ∈ ℤ`).
  have h2c : (d : ℚ) * (2 * c) ^ 2 = ((A ^ 2 - 4 * N : ℤ) : ℚ) := by push_cast; rw [hA, hN]; ring
  have hcden : (2 * c).den = 1 := den_eq_one_of_squarefree_mul_sq_isInt hsf h2c
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (B : ℚ) = 2 * c :=
    ⟨(2 * c).num, by rw [← Rat.num_div_den (2 * c), hcden]; simp⟩
  have hABN : A ^ 2 - d * B ^ 2 = 4 * N := by
    have : ((A ^ 2 - d * B ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by push_cast; rw [hA, hB, hN]; ring
    exact_mod_cast this
  refine ⟨A, B, N, ?_, hABN⟩
  have hAa : (A : ℚ) / 2 = a := by rw [hA]; ring
  have hBc : (B : ℚ) / 2 = c := by rw [hB]; ring
  rw [hz, hAa, hBc]

/-- *$`\mathcal{O} K = \mathbb{Z}[\theta]` for $`d \not\equiv 1 \pmod 4`: coordinates.* Every
algebraic integer of $`\mathbb{Q}(\sqrt{d})` is a $`\mathbb{Z}`-combination $`k + l\cdot\theta` —
the "no more integers" step (see the module docstring). -/
private theorem exists_int_repr (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d)
    (hd4 : d % 4 = 2 ∨ d % 4 = 3) (z : 𝓞 K) : ∃ k l : ℤ, z = k • (1 : 𝓞 K) + l • θ := by
  obtain ⟨A, B, N, hz, hABN⟩ := exists_half_int_coords hmin hgen hsf z
  -- Parity: `A, B` both even, so the half-integer coordinates `A/2, B/2` are the integers `k, l`.
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := two_dvd_of_sq_sub_mul_sq hd4 hABN
  have hAk : (A : ℚ) / 2 = (k : ℚ) := by rw [hk]; push_cast; ring
  have hBl : (B : ℚ) / 2 = (l : ℚ) := by rw [hl]; push_cast; ring
  -- The coercion `𝓞 K → K` is injective, so compare in `K`, where `algebraMap ℚ K` of an integer
  -- cast and the `ℤ`-scalar action both reduce to the integer cast `↑· : ℤ → K`.
  refine ⟨k, l, RingOfIntegers.coe_injective ?_⟩
  change (z : K) = ((k • (1 : 𝓞 K) + l • θ) : K)
  rw [hz, hAk, hBl]
  push_cast [zsmul_eq_mul, map_intCast]
  ring

/-- For $`d \equiv 1 (\operatorname{mod}(4))`, the half-integer generator
$`\omega = (1 + \theta)/2 \in \mathcal{O} K`. -/
noncomputable def halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd4 : d % 4 = 1) : 𝓞 K :=
  ⟨(1 + (θ : K)) / 2, TauCeti.isIntegral_one_add_div_two_of_sq_eq (coe_gen_sq hmin) hd4⟩

/-- The half-integer generator coerces to $`(1 + \theta)/2` in {lean}`K`. -/
@[simp] theorem coe_halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd4 : d % 4 = 1) :
    (halfGen hmin hd4 : K) = (1 + (θ : K)) / 2 := by
  unfold halfGen; rfl

/-- The half-integer generator $`(1+\theta)/2` generates {lean}`K` over $`\mathbb{Q}` whenever
{lean}`θ` does. -/
theorem adjoin_rat_halfGen_eq_top (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd4 : d % 4 = 1) :
    Algebra.adjoin ℚ {(halfGen hmin hd4 : K)} = ⊤ := by
  rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  have hθ : (θ : K) = 2 * (halfGen hmin hd4 : K) - 1 := by rw [coe_halfGen]; ring
  rw [hθ]
  exact sub_mem (mul_mem (ofNat_mem _ 2) (Algebra.subset_adjoin (Set.mem_singleton _))) (one_mem _)

/-- The minimal polynomial of the half-integer generator $`(1+\theta)/2` over $`\mathbb{Z}` is
$`X^2 - X + (1 - d)/4`. -/
theorem minpoly_halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd4 : d % 4 = 1) :
    minpoly ℤ (halfGen hmin hd4) = X ^ 2 - X + C ((1 - d) / 4) := by
  set ω := halfGen hmin hd4
  set c : ℤ := (1 - d) / 4
  have h4 : 4 * c = 1 - d := by omega
  have hmonic : (X ^ 2 - X + C c : ℤ[X]).Monic := by
    simpa using (isMonicOfDegree_sub_add_two (R := ℤ) 1 c).monic
  have hdeg : (X ^ 2 - X + C c : ℤ[X]).natDegree = 2 := by
    simpa using (isMonicOfDegree_sub_add_two (R := ℤ) 1 c).natDegree_eq
  have hint : IsIntegral ℤ ω := Algebra.IsIntegral.isIntegral ω
  -- `ω` is a root: `4(ω² - ω + c) = (1 + θ)² - 2(1 + θ) + 4c = θ² - d = 0` in `K`.
  have hroot : aeval ω (X ^ 2 - X + C c : ℤ[X]) = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_zero, ← aeval_algebraMap_apply]
    have hωK : algebraMap (𝓞 K) K ω = (1 + (θ : K)) / 2 := coe_halfGen hmin hd4
    have hθ : ((θ : K)) ^ 2 = (d : K) := coe_gen_sq hmin
    have h4K : (4 : K) * (c : K) = 1 - (d : K) := by exact_mod_cast h4
    rw [map_add, map_sub, map_pow, aeval_X, aeval_C, hωK, algebraMap_int_eq, eq_intCast]
    linear_combination (1 / 4 : K) * hθ + (1 / 4 : K) * h4K
  -- `ω` is not a rational integer, so its minimal polynomial has degree at least `2` and hence
  -- coincides with the monic quadratic it divides.
  have hnotmem : ω ∉ (algebraMap ℤ (𝓞 K)).range := by
    rintro ⟨n, hn⟩
    apply gen_notMem_range hmin
    refine ⟨2 * n - 1, ?_⟩
    have hωK : (ω : K) = (1 + (θ : K)) / 2 := coe_halfGen hmin hd4
    have hnK : (ω : K) = (n : K) := by
      rw [← hn]; simp [algebraMap_int_eq, eq_intCast]
    rw [hωK] at hnK
    rw [map_sub, map_mul, map_one, map_ofNat, map_intCast]
    linear_combination -2 * hnK
  have h2le : 2 ≤ (minpoly ℤ ω).natDegree := (minpoly.two_le_natDegree_iff hint).mpr hnotmem
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic
    (minpoly.isIntegrallyClosed_dvd hint hroot) (by rw [hdeg]; exact h2le)).symm

/-- *$`\mathcal{O} K = \mathbb{Z}[\omega]` for $`d \equiv 1 (\operatorname{mod}(4))`: coordinates.*
Every algebraic integer is a $`\mathbb{Z}`-combination $`k + l\cdot\omega` with
$`\omega = (1+\theta)/2`. Since $`\theta = 2\omega - 1`, the half-integer coordinates $`A/2, B/2`
give $`z = (A-B)/2 \cdot 1 + B \cdot \omega`, and $`A \equiv B(\operatorname{mod}(2))`
($`d \equiv 1`) makes $`(A-B)/2` an integer. -/
private theorem exists_int_repr_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) (z : 𝓞 K) :
    ∃ k l : ℤ, z = k • (1 : 𝓞 K) + l • halfGen hmin hd4 := by
  obtain ⟨A, B, N, hz, hABN⟩ := exists_half_int_coords hmin hgen hsf z
  obtain ⟨m, hm⟩ := two_dvd_sub_of_sq_sub_mul_sq hd4 hABN
  have hmABK : (A : K) - (B : K) = 2 * (m : K) := by exact_mod_cast hm
  -- Compare in `K` (the coercion `𝓞 K → K` is injective); `ω = (1+θ)/2`, so `θ = 2ω - 1` and the
  -- half-integer coordinates combine to `(A-B)/2 · 1 + B · ω = m · 1 + B · ω`.
  refine ⟨m, B, RingOfIntegers.coe_injective ?_⟩
  change (z : K) = ((m • (1 : 𝓞 K) + B • halfGen hmin hd4) : K)
  rw [hz]
  push_cast [zsmul_eq_mul, map_intCast, map_div₀, map_ofNat, coe_halfGen]
  field_simp
  linear_combination hmABK

/-- *Spanning from a coordinate representation.* If {lean}`(bs : Fin 2 → K) = ![1, (g : K)]` is a
$`\mathbb{Q}`-basis of {lean}`K` whose entries are algebraic integers and every $`z : \mathcal{O} K`
is an integer combination $`k\cdot1 + l\cdot g`, then the integral lifts
$`\langle \mathit{bs}(i), \_\rangle` span {lean}`𝓞 K` over $`\mathbb{Z}`. -/
private theorem span_eq_top_of_int_repr {g : 𝓞 K} {bs : Basis (Fin 2) ℚ K}
    (hbs : (bs : Fin 2 → K) = ![1, (g : K)]) (hb : ∀ i, IsIntegral ℤ (bs i))
    (hrepr : ∀ z : 𝓞 K, ∃ k l : ℤ, z = k • (1 : 𝓞 K) + l • g) :
    Submodule.span ℤ (Set.range fun i => (⟨bs i, hb i⟩ : 𝓞 K)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨k, l, hkl⟩ := hrepr z
  -- The integral lifts `⟨bs 0, _⟩, ⟨bs 1, _⟩` are `1` and `g`; check on the injective coercion to
  -- `K`, where `⟨bs i, _⟩` reduces definitionally to `bs i`.
  have e0 : (⟨bs 0, hb 0⟩ : 𝓞 K) = 1 := by
    apply RingOfIntegers.coe_injective; change bs 0 = (1 : K); rw [hbs]; rfl
  have e1 : (⟨bs 1, hb 1⟩ : 𝓞 K) = g := by
    apply RingOfIntegers.coe_injective; change bs 1 = (g : K); rw [hbs]; rfl
  have h1 : (1 : 𝓞 K) ∈ Submodule.span ℤ (Set.range fun i => (⟨bs i, hb i⟩ : 𝓞 K)) :=
    e0 ▸ Submodule.subset_span (Set.mem_range_self 0)
  have hg : g ∈ Submodule.span ℤ (Set.range fun i => (⟨bs i, hb i⟩ : 𝓞 K)) :=
    e1 ▸ Submodule.subset_span (Set.mem_range_self 1)
  rw [hkl]
  exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hg)

/-- *The ring of integers is $`\mathbb{Z}[(1+\theta)/2]` when
$`d \equiv 1 (\operatorname{mod}(4))`.* For squarefree {lean}`d` with {lean}`d % 4 = 1`, the ring of
integers of $`\mathbb{Q}(\sqrt{d})` is generated over $`\mathbb{Z}` by $`\omega = (1+\theta)/2`. -/
theorem adjoin_halfGen_eq_top_of_mod_four_eq_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    Algebra.adjoin ℤ {halfGen hmin hd4} = (⊤ : Subalgebra ℤ (𝓞 K)) := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨k, l, hkl⟩ := exists_int_repr_one hmin hgen hsf hd4 z
  rw [hkl]
  exact add_mem (zsmul_mem (one_mem _) k)
    (zsmul_mem (Algebra.subset_adjoin (Set.mem_singleton _)) l)

end NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- *Quadratic-algebra presentation of {lean}`𝓞 K` when $`d \equiv 1 (\operatorname{mod}(4))`*: for
squarefree {lean}`d` with {lean}`d % 4 = 1`, {lean}`𝓞 K` is isomorphic over $`\mathbb{Z}` to
{lean}`QuadraticAlgebra ℤ ((d - 1) / 4) 1`, sending {lean}`halfGen hmin hd4` to
{name}`QuadraticAlgebra.omega`. -/
noncomputable def ringOfIntegersAlgEquivHalfGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ ((d - 1) / 4) 1 :=
  ringOfIntegersAlgEquivOfAdjoin
    (by
      have haeval := minpoly.aeval ℤ (halfGen hmin hd4)
      rw [minpoly_halfGen hmin hd4, show (1 - d) / 4 = -((d - 1) / 4) by omega] at haeval
      simp only [map_add, map_sub, map_pow, map_neg, map_intCast, aeval_X, zsmul_eq_mul,
        eq_intCast, Int.cast_one, one_mul] at haeval ⊢
      linear_combination haeval)
    (adjoin_halfGen_eq_top_of_mod_four_eq_one hmin hgen hsf hd4)
    (fun ⟨q, hq⟩ ↦ gen_notMem_range hmin ⟨2 * q - 1, by
      rw [coe_halfGen] at hq; rw [map_sub, map_mul, map_one, map_ofNat, hq]; ring⟩)

/-- The inverse of {name}`ringOfIntegersAlgEquivHalfGen` sends {lean}`z` to
{lean}`z.re • 1 + z.im • halfGen hmin hd4`. -/
@[simp]
theorem ringOfIntegersAlgEquivHalfGen_symm_apply (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1)
    (z : QuadraticAlgebra ℤ ((d - 1) / 4) 1) :
    (ringOfIntegersAlgEquivHalfGen hmin hgen hsf hd4).symm z =
      z.re • 1 + z.im • halfGen hmin hd4 := by
  simp [ringOfIntegersAlgEquivHalfGen]

/-- {name}`ringOfIntegersAlgEquivHalfGen` sends {lean}`halfGen hmin hd4` to
{name}`QuadraticAlgebra.omega`. -/
@[simp]
theorem ringOfIntegersAlgEquivHalfGen_apply_halfGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    ringOfIntegersAlgEquivHalfGen hmin hgen hsf hd4 (halfGen hmin hd4) =
      QuadraticAlgebra.omega := by
  simp [ringOfIntegersAlgEquivHalfGen]

end TauCeti.NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- *The discriminant of $`\mathbb{Q}(\sqrt{d})` when $`d \equiv 1 (\operatorname{mod}(4))`.* For
squarefree {lean}`d` with {lean}`d % 4 = 1`, the field discriminant is $`\operatorname{disc}(K) = d`
(the ring of integers is $`\mathbb{Z}[(1+\theta)/2]`, whose $`\{1, \omega\}` basis has discriminant
{lean}`d`). -/
theorem discr_eq_of_squarefree_of_mod_four_eq_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 = 1) :
    NumberField.discr K = d := by
  have hfr := finrank_rat_eq_two hmin hgen
  have hωnotmem : ((1 + (θ : K)) / 2) ∉ (algebraMap ℚ K).range := by
    rintro ⟨q, hq⟩
    exact gen_notMem_range hmin ⟨2 * q - 1, by rw [map_sub, map_mul, map_one, map_ofNat, hq]; ring⟩
  obtain ⟨bs, hbs, hb⟩ := Internal.exists_basis_eq_one_self_of_notMem_range_of_isIntegral
    hfr hωnotmem (TauCeti.isIntegral_one_add_div_two_of_sq_eq (coe_gen_sq hmin) hd4)
  have hdd : Algebra.discr ℚ (bs : Fin 2 → K) = ((d : ℤ) : ℚ) := by
    rw [hbs]; exact discr_one_halfGen hmin hgen
  have hbs' : (bs : Fin 2 → K) = ![1, (halfGen hmin hd4 : K)] := by rw [coe_halfGen]; exact hbs
  have hspan := span_eq_top_of_int_repr hbs' hb (exists_int_repr_one hmin hgen hsf hd4)
  exact_mod_cast discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int bs hb hspan hdd

/-- The norm of $`z = a + c\cdot\theta` in the $`\{1, \theta\}`-coordinates is $`a^2 - d\cdot c^2`.
-/
private theorem norm_eq_of_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {z : 𝓞 K} {a c : ℚ}
    (hz : (z : K) = algebraMap ℚ K a + algebraMap ℚ K c * (θ : K)) :
    Algebra.norm ℚ (z : K) = a ^ 2 - ((d : ℤ) : ℚ) * c ^ 2 := by
  rw [hz, eq_ratCast (algebraMap ℚ K) a, eq_ratCast (algebraMap ℚ K) c]
  exact norm_add_mul_gen hmin hgen c a

/-- *The norm form of a quadratic field.* For squarefree {lean}`d`, every algebraic integer
{lean}`z` of $`K = \mathbb{Q}(\sqrt{d})` has $`4\cdot N(z) = A^2 - d\cdot B^2` for integers $`A`
(its trace) and $`B`: the $`\{1, \theta\}`-coordinates of {lean}`z` are the half-integers $`A/2` and
$`B/2` ({name}`exists_half_int_coords`), and the norm of $`a + c\cdot\theta` is $`a^2 - d\cdot c^2`.

This is the shape in which the norm of a quadratic integer is used arithmetically; when
$`d \not\equiv 1 \pmod 4` the factor $`4` can be removed, see
{forward}`exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one`. -/
theorem exists_sq_sub_mul_sq_eq_four_mul_norm (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (z : 𝓞 K) :
    ∃ A B : ℤ, A ^ 2 - d * B ^ 2 = 4 * Algebra.norm ℤ z := by
  obtain ⟨A, B, -, hz, -⟩ := exists_half_int_coords hmin hgen hsf z
  refine ⟨A, B, ?_⟩
  have hQ : Algebra.norm ℚ (z : K) = ((A : ℚ) / 2) ^ 2 - ((d : ℤ) : ℚ) * ((B : ℚ) / 2) ^ 2 :=
    norm_eq_of_coords hmin hgen hz
  have hcast : ((A ^ 2 - d * B ^ 2 : ℤ) : ℚ) = ((4 * Algebra.norm ℤ z : ℤ) : ℚ) := by
    push_cast
    rw [Algebra.coe_norm_int, hQ]
    ring
  exact_mod_cast hcast

/-- *The norm form of a quadratic field when $`d \not\equiv 1 \pmod 4`.* There the ring of integers
is $`\mathbb{Z}[\theta]`, so every algebraic integer is $`A + B\cdot\theta` and its norm is exactly
$`A^2 - d\cdot B^2`. -/
theorem exists_sq_sub_mul_sq_eq_norm_of_mod_four_ne_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) (z : 𝓞 K) :
    ∃ A B : ℤ, A ^ 2 - d * B ^ 2 = Algebra.norm ℤ z := by
  obtain ⟨A, B, hz⟩ := exists_int_repr hmin hgen hsf
    (TauCeti.Int.emod_four_eq_two_or_three_of_squarefree hsf hd4) z
  refine ⟨A, B, ?_⟩
  have hzK : (z : K) = algebraMap ℚ K (A : ℚ) + algebraMap ℚ K (B : ℚ) * (θ : K) := by
    rw [hz]
    push_cast [zsmul_eq_mul]
    simp
  have hQ : Algebra.norm ℚ (z : K) = (A : ℚ) ^ 2 - ((d : ℤ) : ℚ) * (B : ℚ) ^ 2 :=
    norm_eq_of_coords hmin hgen hzK
  have hcast : ((A ^ 2 - d * B ^ 2 : ℤ) : ℚ) = ((Algebra.norm ℤ z : ℤ) : ℚ) := by
    push_cast
    rw [Algebra.coe_norm_int, hQ]
  exact_mod_cast hcast

variable (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
  (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)

include hmin hgen hsf hd4 in
/-- *The ring of integers is $`\mathbb{Z}[\theta]` when $`d \not\equiv 1 \pmod 4`.* For squarefree
{lean}`d` with {lean}`d % 4 ≠ 1`, the ring of integers of $`\mathbb{Q}(\sqrt{d})` is generated over
$`\mathbb{Z}` by {lean}`θ`. -/
theorem adjoin_gen_eq_top_of_mod_four_ne_one :
    Algebra.adjoin ℤ {θ} = (⊤ : Subalgebra ℤ (𝓞 K)) := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨k, l, hkl⟩ := exists_int_repr hmin hgen hsf
    (TauCeti.Int.emod_four_eq_two_or_three_of_squarefree hsf hd4) z
  rw [hkl]
  exact add_mem (zsmul_mem (one_mem _) k)
    (zsmul_mem (Algebra.subset_adjoin (Set.mem_singleton θ)) l)

include hmin hgen hsf hd4 in
/-- *The discriminant of $`\mathbb{Q}(\sqrt{d})` when $`d \not\equiv 1 \pmod 4`.* For squarefree
{lean}`d` with {lean}`d % 4 ≠ 1` (equivalently $`d \equiv 2, 3 (\operatorname{mod}(4))`), the field
discriminant is $`\operatorname{disc}(K) = 4d`. The ring of integers is $`\mathbb{Z}[\theta]` — see
{name}`adjoin_gen_eq_top_of_mod_four_ne_one`. -/
theorem discr_eq_four_mul_of_mod_four_ne_one : NumberField.discr K = 4 * d := by
  have hfr := finrank_rat_eq_two hmin hgen
  have hd4' := TauCeti.Int.emod_four_eq_two_or_three_of_squarefree hsf hd4
  obtain ⟨bs, hbs, hb⟩ := Internal.exists_basis_eq_one_self_of_notMem_range_of_isIntegral
    hfr (gen_notMem_range hmin) θ.isIntegral_coe
  -- Discriminant of `{1, θ}` is `4d` (`discr_one_gen`); `{1, θ}` spans `𝓞 K` over `ℤ`.
  have hdd : Algebra.discr ℚ (bs : Fin 2 → K) = ((4 * d : ℤ) : ℚ) := by
    rw [hbs]; exact discr_one_gen hmin hgen
  have hspan := span_eq_top_of_int_repr hbs hb (exists_int_repr hmin hgen hsf hd4')
  exact discr_eq_of_basis_isIntegral_of_span_eq_top_of_discr_eq_int bs hb hspan hdd

end NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- *Quadratic-algebra presentation of {lean}`𝓞 K` when $`d \not\equiv 1 \pmod 4`*: for squarefree
{lean}`d` with {lean}`d % 4 ≠ 1`, {lean}`𝓞 K` is isomorphic over $`\mathbb{Z}` to
{lean}`QuadraticAlgebra ℤ d 0`, sending {lean}`θ` to {name}`QuadraticAlgebra.omega`. -/
noncomputable def ringOfIntegersAlgEquivGen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) :
    𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ d 0 :=
  ringOfIntegersAlgEquivOfAdjoin
    (by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      simpa [sq, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap] using coe_gen_sq hmin)
    (adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hsf hd4)
    (gen_notMem_range hmin)

/-- The inverse of {name}`ringOfIntegersAlgEquivGen` sends {lean}`z` to {lean}`z.re • 1 + z.im • θ`.
-/
@[simp]
theorem ringOfIntegersAlgEquivGen_symm_apply (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1)
    (z : QuadraticAlgebra ℤ d 0) :
    (ringOfIntegersAlgEquivGen hmin hgen hsf hd4).symm z = z.re • 1 + z.im • θ := by
  simp [ringOfIntegersAlgEquivGen]

/-- {name}`ringOfIntegersAlgEquivGen` sends {lean}`θ` to {name}`QuadraticAlgebra.omega`. -/
@[simp]
theorem ringOfIntegersAlgEquivGen_apply_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) :
    ringOfIntegersAlgEquivGen hmin hgen hsf hd4 θ = QuadraticAlgebra.omega := by
  simp [ringOfIntegersAlgEquivGen]

/-- If $`d \equiv 1 (\operatorname{mod}(4))`, then a finite set of primes dividing the discriminant
of $`\mathbb{Q}(\sqrt{d})` has product dividing $`|d|`. -/
theorem prod_dvd_natAbs_of_mod_four_eq_one
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd4 : d % 4 = 1) {s : Finset ℕ}
    (hpprime : ∀ p ∈ s, p.Prime) (hdvddiscr : ∀ p ∈ s, (p : ℤ) ∣ NumberField.discr K) :
    (∏ p ∈ s, p) ∣ d.natAbs := by
  have hdisc : NumberField.discr K = d :=
    NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hmin hgen hsf hd4
  exact Finset.prod_primes_dvd d.natAbs (fun p hp => (hpprime p hp).prime) fun p hp => by
    simpa [hdisc] using Int.natAbs_dvd_natAbs.mpr (hdvddiscr p hp)

/-- If $`d \not\equiv 1 \pmod 4`, then a finite set of primes dividing the discriminant of
$`\mathbb{Q}(\sqrt{d})` has product dividing $`2 \cdot |d|`. -/
theorem prod_dvd_two_mul_natAbs_of_mod_four_ne_one
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) {s : Finset ℕ}
    (hpprime : ∀ p ∈ s, p.Prime) (hdvddiscr : ∀ p ∈ s, (p : ℤ) ∣ NumberField.discr K) :
    (∏ p ∈ s, p) ∣ 2 * d.natAbs := by
  have hdisc : NumberField.discr K = 4 * d :=
    NumberField.discr_eq_four_mul_of_mod_four_ne_one hmin hgen hsf hd4
  exact Finset.prod_primes_dvd (2 * d.natAbs) (fun p hp => (hpprime p hp).prime)
    fun p hp => by
      have h4 : p ∣ 4 * d.natAbs := by
        simpa [hdisc, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (hdvddiscr p hp)
      rcases ((hpprime p hp).dvd_mul).mp h4 with h' | h'
      · -- `4 = 2 ^ 2` exposes the power that `dvd_of_dvd_pow` needs to conclude `p ∣ 2`
        have h22 : p ∣ 2 ^ 2 := by simpa using h'
        exact ((hpprime p hp).dvd_of_dvd_pow h22).mul_right _
      · exact h'.mul_left 2

/-- *An algebraic integer of norm $`-1` makes $`-1` a square modulo every prime dividing the
radicand.* For $`p \mid d`, the norm $`(A^2 - d B^2) / 4` of an algebraic integer is congruent to
the square $`(A / 2)^2` modulo an odd prime {lean}`p`. -/
theorem isSquare_neg_one_of_norm_eq_neg_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {p : ℕ} [Fact p.Prime]
    (hpd : (p : ℤ) ∣ d) {z : 𝓞 K} (hz : Algebra.norm ℚ (z : K) = -1) :
    IsSquare (-1 : ZMod p) := by
  obtain ⟨A, B, hAB⟩ := exists_sq_sub_mul_sq_eq_four_mul_norm hmin hgen hsf z
  have hzℤ : Algebra.norm ℤ z = -1 := by exact_mod_cast (Algebra.coe_norm_int z).trans hz
  have h := jacobiSym_eq_one_of_dvd_of_four_mul_eq_sq_sub_mul_sq (n := -1) hpd (by simp)
    (by rw [hAB, hzℤ])
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff p (by simp)] at h
  exact_mod_cast h

/-- *No algebraic integer has norm $`-1` when a natural number $`p \equiv 3 (\operatorname{mod}(4))`
divides the radicand*: such a {lean}`p` is squarefree, so it has a prime factor
$`q \equiv 3 (\operatorname{mod}(4))`, and $`-1` is not a square modulo $`q`. In particular no unit
of {lean}`𝓞 K` has norm $`-1`. -/
theorem norm_ne_neg_one_of_mod_four_eq_three_of_dvd (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) {p : ℕ}
    (hp : p % 4 = 3) (hpd : (p : ℤ) ∣ d) (z : 𝓞 K) : Algebra.norm ℚ (z : K) ≠ -1 := fun hz => by
  have hsqf : Squarefree p := Int.squarefree_natCast.mp (hsf.squarefree_of_dvd hpd)
  obtain ⟨q, hq, hq3⟩ : ∃ q ∈ p.primeFactors, q % 4 = 3 := by
    by_contra h
    push Not at h
    exact (ZMod.isSquare_neg_one_iff' hsqf).mp
      ((ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three hsqf).mpr h) dvd_rfl hp
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  have hqd : (q : ℤ) ∣ d :=
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hq)).trans hpd
  exact ZMod.exists_sq_eq_neg_one_iff.mp (isSquare_neg_one_of_norm_eq_neg_one hmin hgen hsf hqd hz)
    hq3

end TauCeti.NumberField
