/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime
import TauCeti.Analysis.Normed.Ring.IteratedPower
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.QuadraticFrobenius
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import scripts.DocRoles

set_option doc.verso true

/-!
# Roots of unity as limits of pairs $`(\alpha, \alpha \cdot \operatorname{conj}(\alpha))` at a prime

Let $`d` be a prime with $`-d \equiv 0, 1 (\operatorname{mod}(4))`, that is
$`d \equiv 3 (\operatorname{mod}(4))`, let $`\mathcal{O} = \operatorname{complexOrder}(-d)` be the
ring of integers of $`K = \mathbb{Q}(\sqrt{-}d)` embedded in $`\mathbb{C}`, $`p` a prime,
$`q = \operatorname{primeNorm}(d, p)` the norm of a prime of $`K` above $`p`, and $`\iota` from
$`\mathbb{C}` to $`R` a ring homomorphism to an ultrametric normed field in which $`\|p\| < 1`, such
as $`\mathbb{C}_p`. This file shows that for every $`\zeta \in R` with $`\zeta^q = \zeta`, in
particular for every root of unity of order dividing $`q - 1`, the pair $`(\zeta, \zeta^{p + 1})`
lies in the closure of
$`\{(\iota(\alpha), \iota(\alpha \cdot \operatorname{conj}(\alpha))) \mid \alpha \in \mathcal{O}\}`
in $`R \times R`
({forward}`TauCeti.ComplexMultiplication.mem_closure_image_of_pow_primeNorm_eq_self`,
{forward}`TauCeti.ComplexMultiplication.mem_closure_image_of_pow_primeNorm_sub_one_eq_one`).

So a continuous function on $`R \times R` that vanishes, or has norm at most one, on all pairs
$`(\iota(\alpha), \iota(\alpha \cdot \operatorname{conj}(\alpha)))` with $`\alpha \in \mathcal{O}`
has the same property at $`(\zeta, \zeta^{p + 1})`. This is how identities and integrality
statements for the multiplication-by-$`\alpha` maps of an elliptic curve with complex multiplication
by $`\mathcal{O}`, whose coefficients are polynomial in $`\alpha` and
$`\alpha \cdot \operatorname{conj}(\alpha)`, are transferred to the multiplication by roots of unity
on its formal group at $`p`.

## References

Adapted from Tau Ceti PR #53827 by ajirving. The statement and its proof follow the source's main
lemma in the module
[Lib.General.NumberTheory.PadicLimitsValuation](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/Lib/General/NumberTheory/PadicLimitsValuation.lean)
of the folder grh of the formalization https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Copyright 2026 Anthropic, PBC, released
under the Apache 2.0 license.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace TauCeti.ComplexMultiplication

open Filter QuadraticOrder

variable {d p : ℕ} [Fact d.Prime] [Fact p.Prime]

section Lift

variable {R : Type*} [NormedField R] [IsUltrametricDist R]

/-- *The reduction of $`(1 + \sqrt{-}d) / 2` at an inert prime.* In a domain {lean}`L` of
characteristic {lean}`p`, where {lean}`p` is inert in $`\mathbb{Q}(\sqrt{-}d)` for a prime
$`d \equiv 3 (\operatorname{mod}(4))`, a root {lean}`e` of $`X^2 - X + (d + 1) / 4` is not fixed by
the Frobenius, which maps it to the other root $`1 - e`. -/
private theorem pow_ne_self_and_pow_eq_one_sub {L : Type*} [CommRing L] [IsDomain L] [CharP L p]
    (hd : d % 4 = 3) (h : legendreSym d p = -1) {e : L}
    (he : e ^ 2 - e + ((d + 1) / 4 : ℕ) = 0) : e ^ p ≠ e ∧ e ^ p = 1 - e := by
  let _ : Algebra (ZMod p) L := ZMod.algebra L p
  set c := (d + 1) / 4
  -- `X² - X + c` has no root in `𝔽_p`.
  have hno : ¬ ∃ t : ZMod p, t ^ 2 + -1 * t + (c : ZMod p) = 0 := by
    rintro ⟨t, ht⟩
    refine not_dvd_sq_sub_self_add_of_legendreSym_eq_neg_one hd h t.val ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
    linear_combination ht
  have he' : e ^ 2 + algebraMap (ZMod p) L (-1) * e + algebraMap (ZMod p) L c = 0 := by
    rw [map_neg, map_one, map_natCast]; linear_combination he
  refine ⟨fun hep ↦ ?_, ?_⟩
  · obtain ⟨t, rfl⟩ :=
      (FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := ZMod p) e).1
        (by rwa [ZMod.card])
    refine hno ⟨t, (algebraMap (ZMod p) L).injective ?_⟩
    simpa only [map_add, map_mul, map_pow, map_zero] using he'
  · simpa [ZMod.card, sub_eq_neg_add] using
      FiniteField.pow_card_eq_neg_sub_of_not_exists_root hno he'

omit [IsUltrametricDist R] in
/-- A fixed point of {lean}`fun x : R => x ^ primeNorm d p` in a normed field has norm at most one.
-/
private theorem norm_le_one_of_pow_primeNorm_eq_self {ζ : R} (hζ : ζ ^ primeNorm d p = ζ) :
    ‖ζ‖ ≤ 1 := by
  by_contra! h
  have := lt_self_pow₀ h (one_lt_primeNorm (d := d) (Fact.out : p.Prime).one_lt)
  rw [← norm_pow, hζ] at this
  exact this.false

/-- *Lifting a $`q_p`-power fixed point to the integers of $`\mathbb{Q}(\sqrt{-}d)`.* Let {lean}`d`
be a prime with $`-d \equiv 0, 1 (\operatorname{mod}(4))`, {lean}`p` a prime, and
{lean}`ι : ℂ →+* R` a ring homomorphism to an ultrametric normed field with $`\|p\| < 1`. If
{lean}`ζ ^ primeNorm d p = ζ`, then some $`\alpha` in the integers {lean}`complexOrder (-d)` of
$`\mathbb{Q}(\sqrt{-}d)` satisfies $`\iota \alpha \equiv \zeta` and
$`\iota(\operatorname{conj}(\alpha)) \equiv \zeta^p` modulo the open unit ball. -/
theorem exists_mem_complexOrder_norm_sub_lt_one
    (hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1) (hp : ‖(p : R)‖ < 1) (ι : ℂ →+* R) {ζ : R}
    (hζ : ζ ^ primeNorm d p = ζ) :
    ∃ α ∈ complexOrder (-d) (by simp) hD,
      ‖ι α - ζ‖ < 1 ∧ ‖ι (starRingEnd ℂ α) - ζ ^ p‖ < 1 := by
  have hd : d % 4 = 3 := by rcases (Fact.out : d.Prime).eq_two_or_odd with rfl | hd <;> omega
  -- Reduce from the unit ball `O` of `R` to its residue field, of characteristic `p`.
  let O := Subring.unitClosedBall R
  let red : O →+* O ⧸ unitBallIdeal R := Ideal.Quotient.mk _
  have := charP_quotient_unitBallIdeal Fact.out hp
  let z : O := ⟨ζ, Subring.mem_unitClosedBall.mpr (norm_le_one_of_pow_primeNorm_eq_self hζ)⟩
  have hz : red z ^ primeNorm d p = red z := by
    rw [← map_pow]; exact congrArg red (Subtype.ext (by rw [Subring.coe_pow]; exact hζ))
  obtain hinert | hinert := ne_or_eq (legendreSym d p) (-1)
  · -- `q = p`: `ζ` reduces into `𝔽_p`, so it lifts to a natural number.
    rw [primeNorm_of_legendreSym_ne_neg_one hinert] at hz
    obtain ⟨m, -, hm⟩ :=
      FiniteField.exists_natCast_eq_of_pow_eq_self (Fact.out : p.Prime).ne_zero hz
    have h1 := (mk_unitBallIdeal_eq_mk_iff (x := m) (y := z)).mp (by rw [map_natCast, hm])
    have h2 := (mk_unitBallIdeal_eq_mk_iff (x := m) (y := z ^ p)).mp
      (by rw [map_natCast, hm, map_pow, hz])
    exact ⟨m, natCast_mem _ m, by simpa using h1, by simpa using h2⟩
  -- `p` is inert: `ω = (1 + √-d) / 2` reduces to a generator `e` of `𝔽_{p²}`, and
  -- `conj ω = 1 - ω` reduces to its Frobenius conjugate `e ^ p = 1 - e`.
  rw [primeNorm_of_legendreSym_eq_neg_one hinert] at hz
  have hω := cmOmega_mem_complexOrder (d := d) hd (hD := hD)
  let w : O := ⟨ι (cmOmega d),
    Subring.mem_unitClosedBall.mpr
      (ι.norm_le_one_of_mem_complexOrder (fun _ _ _ ↦ norm_pow _ _) hω)⟩
  have hconj : starRingEnd ℂ (cmOmega d) = 1 - cmOmega d := eq_sub_of_add_eq' cmOmega_add_conj
  set e := red w with he_def
  have he : e ^ 2 - e + ((d + 1) / 4 : ℕ) = 0 := by
    have hC : cmOmega d * (1 - cmOmega d) = ((d + 1) / 4 : ℕ) := by
      rw [← hconj, cmOmega_mul_conj, Nat.cast_div_charZero (by omega : 4 ∣ d + 1), Nat.cast_add,
        Nat.cast_one, Nat.cast_ofNat]
    have key : ι (cmOmega d) * (1 - ι (cmOmega d)) = ι ((d + 1) / 4 : ℕ) := by
      simpa only [map_mul, map_sub, map_one] using congrArg ι hC
    have hw : w * (1 - w) = ((d + 1) / 4 : ℕ) := Subtype.ext (by simpa [w] using key)
    have : e * (1 - e) = ((d + 1) / 4 : ℕ) := by
      simpa only [map_mul, map_sub, map_one, map_natCast] using congrArg red hw
    linear_combination -this
  obtain ⟨he_ne, hep⟩ := pow_ne_self_and_pow_eq_one_sub hd hinert he
  have he2 : e ^ p ^ 2 = e := by
    rw [sq, pow_mul, hep]
    simp [sub_pow_char, hep]
  obtain ⟨m, n, -, -, h1, h2⟩ :=
    FiniteField.exists_natCast_add_natCast_mul_eq_of_pow_pow_eq_self he2 he_ne hz
  have h1' := (mk_unitBallIdeal_eq_mk_iff (R := R) (x := m + n * w) (y := z)).mp <| by
    rw [map_add, map_mul, map_natCast, map_natCast]; exact h1
  have h2' := (mk_unitBallIdeal_eq_mk_iff (R := R) (x := m + n * (1 - w)) (y := z ^ p)).mp <| by
    rw [map_add, map_mul, map_sub, map_one, map_natCast, map_natCast, ← he_def, ← hep, h2, map_pow]
  refine ⟨m + n * cmOmega d, add_mem (natCast_mem _ m) (mul_mem (natCast_mem _ n) hω), ?_, ?_⟩
  · simpa [w] using h1'
  · simpa [w, hconj] using h2'

/-- *Roots of unity at {lean}`p` as limits of pairs
$`(\alpha, \alpha \cdot \operatorname{conj}(\alpha))`.* Let {lean}`d` be a prime with
$`-d \equiv 0, 1 (\operatorname{mod}(4))`, {lean}`p` a prime, and {lean}`ι : ℂ →+* R` a ring
homomorphism to an ultrametric normed field with $`\|p\| < 1`. If $`\zeta^q = \zeta` for
$`q = \operatorname{primeNorm}(d, p)`, then $`(\zeta, \zeta^{p + 1})` lies in the closure of the
pairs $`(\iota(\alpha), \iota(\alpha \cdot \operatorname{conj}(\alpha)))` with $`\alpha` in the
integers {lean}`complexOrder (-d)` of $`\mathbb{Q}(\sqrt{-}d)`. -/
theorem mem_closure_image_of_pow_primeNorm_eq_self
    (hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1) (hp : ‖(p : R)‖ < 1) (ι : ℂ →+* R) {ζ : R}
    (hζ : ζ ^ primeNorm d p = ζ) :
    (ζ, ζ ^ (p + 1)) ∈ closure ((fun α : ℂ ↦ (ι α, ι (α * starRingEnd ℂ α))) ''
      (complexOrder (-d) (by simp) hD : Set ℂ)) := by
  obtain ⟨α, hα, h1, h2⟩ := exists_mem_complexOrder_norm_sub_lt_one hD hp ι hζ
  obtain ⟨k, hk, hq⟩ := exists_primeNorm_eq_pow (d := d) (p := p)
  have hqR : ‖(primeNorm d p : R)‖ < 1 := by
    rw [hq, Nat.cast_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp hk.ne'
  have hζ1 := norm_le_one_of_pow_primeNorm_eq_self hζ
  have hζp : ‖ζ ^ p‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ1
  -- `ι α · ι (conj α) ≡ ζ · ζ ^ p`, and `ζ ^ (p + 1)` is again fixed by `x ↦ x ^ q`.
  have h12 : ‖ι α * ι (starRingEnd ℂ α) - ζ ^ (p + 1)‖ < 1 := by
    have : ι α * ι (starRingEnd ℂ α) - ζ ^ (p + 1) =
        ι α * (ι (starRingEnd ℂ α) - ζ ^ p) + (ι α - ζ) * ζ ^ p := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _)
        (ι.norm_le_one_of_mem_complexOrder (fun _ _ _ ↦ norm_pow _ _) hα)).trans_lt h2
    · exact (mul_le_of_le_one_right (norm_nonneg _) hζp).trans_lt h1
  have hpow : (ζ ^ (p + 1)) ^ primeNorm d p = ζ ^ (p + 1) := by
    rw [← pow_mul, mul_comm, pow_mul, hζ]
  have hζp1 : ‖ζ ^ (p + 1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ1
  refine mem_closure_of_tendsto
    ((tendsto_pow_pow_of_norm_sub_lt_one (Commute.all _ _) hζ1 h1 hqR hζ).prodMk_nhds
      (tendsto_pow_pow_of_norm_sub_lt_one (Commute.all _ _) hζp1 h12 hqR hpow))
    (Eventually.of_forall fun n ↦ ⟨α ^ primeNorm d p ^ n, pow_mem hα _, ?_⟩)
  simp [mul_pow]

/-- *Roots of unity of order dividing $`q - 1` as limits of pairs
$`(\alpha, \alpha \cdot \operatorname{conj}(\alpha))`.* Let {lean}`d` be a prime with
$`-d \equiv 0, 1 (\operatorname{mod}(4))`, {lean}`p` a prime, and {lean}`ι : ℂ →+* R` a ring
homomorphism to an ultrametric normed field with $`\|p\| < 1`. If $`\zeta^{q - 1} = 1` for
$`q = \operatorname{primeNorm}(d, p)`, then $`(\zeta, \zeta^{p + 1})` lies in the closure of the
pairs $`(\iota(\alpha), \iota(\alpha \cdot \operatorname{conj}(\alpha)))` with $`\alpha` in the
integers {lean}`complexOrder (-d)` of $`\mathbb{Q}(\sqrt{-}d)`
({name}`mem_closure_image_of_pow_primeNorm_eq_self`). -/
theorem mem_closure_image_of_pow_primeNorm_sub_one_eq_one
    (hD : (-d : ℤ) % 4 = 0 ∨ (-d : ℤ) % 4 = 1) (hp : ‖(p : R)‖ < 1) (ι : ℂ →+* R) {ζ : R}
    (hζ : ζ ^ (primeNorm d p - 1) = 1) :
    (ζ, ζ ^ (p + 1)) ∈ closure ((fun α : ℂ ↦ (ι α, ι (α * starRingEnd ℂ α))) ''
      (complexOrder (-d) (by simp) hD : Set ℂ)) := by
  refine mem_closure_image_of_pow_primeNorm_eq_self hD hp ι ?_
  rw [← Nat.sub_add_cancel (one_lt_primeNorm (d := d) (Fact.out : p.Prime).one_lt).le, pow_succ,
    hζ, one_mul]

end Lift

end TauCeti.ComplexMultiplication
