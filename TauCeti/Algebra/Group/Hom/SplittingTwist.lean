/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted base-change identities for homomorphisms into a group

In the theory of splitting characters and Weil representations of unitary groups, characters of a
rank-$`k` space are parametrized by twisting a base-change monoid homomorphism
$`b \colon U \to G` by powers of a distinguished character $`\upsilon : G` whose square lifts
to $`b u = \upsilon^2`. This file factors out the pure group-homomorphism algebra of the rank-$`k`
twisted image $`b(\nu) \cdot {\upsilon^{-1}}^k`.

When $`b` is injective and its range is cut out by $`\operatorname{res}(g) = 1` for a monoid
homomorphism $`\operatorname{res} \colon G \to K` with $`\operatorname{res}(\upsilon)^2 = 1`, an
element $`\chi : G` admits a unique $`\nu : U` with $`b(\nu) \cdot {\upsilon^{-1}}^k = \chi` if and
only if
$`\operatorname{res}(\chi) = \operatorname{res}(\upsilon)^k`
({forward}`MonoidHom.existsUnique_mul_inv_pow_eq_iff_map_eq_map_pow`). When $`b u = \upsilon^2`,
shifting $`\nu` by $`u^l` changes the rank by $`2 \cdot l`
({forward}`MonoidHom.map_mul_pow_mul_inv_pow_add_two_mul`), $`u^m` at rank $`n + m` yields
$`\upsilon^{(m : \mathbb{Z}) - n}` ({forward}`MonoidHom.map_pow_mul_inv_pow_add`), twisting by
$`u^{n / 2}` reduces rank $`n` to parity
({forward}`MonoidHom.map_mul_pow_div_two_mul_inv_pow_eq_ite`), and in a commutative target $`G` the
twisted images are multiplicative and invert via $`\nu \mapsto \nu^{-1} \cdot u^k`
({forward}`MonoidHom.map_mul_mul_inv_pow_add`,
{forward}`MonoidHom.map_inv_mul_pow_mul_inv_pow_eq_inv`,
{forward}`MonoidHom.inv_map_inv_mul_pow_div_two_mul_inv_pow_eq_ite`).

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean][SplittingCharacters]:
New.AutChar.spaceChar\_eq\_iff, New.HeckeChar.isSplitting\_iff, New.AutChar.spaceChar\_mul,
New.AutChar.spaceChar\_inv\_mul\_upsilonU1\_pow, New.AutChar.spaceChar\_add\_two\_mul,
New.AutChar.spaceChar\_stdChar, New.AutChar.spaceChar\_rankTwist\_eq\_ite, and
New.AutChar.inv\_spaceChar\_rankTwist\_inv.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[SplittingCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/SplittingCharacters.lean
-/

public section

namespace MonoidHom

section GroupTarget

variable {U G : Type*} [MulOneClass U] [Group G] (b : U →* G)

/-- For an injective homomorphism {lean}`b : U →* G` into a group, $`\chi : G` is of the form
$`b(\nu) \cdot {\upsilon^{-1}}^k` for a unique $`\nu : U` iff $`\chi \cdot \upsilon^k` lies in
{lean}`Set.range b`. -/
theorem existsUnique_mul_inv_pow_eq_iff (hb : Function.Injective b) (υ χ : G) (k : ℕ) :
    (∃! ν : U, b ν * υ⁻¹ ^ k = χ) ↔ χ * υ ^ k ∈ Set.range b := by
  have hiff (ν : U) : b ν * υ⁻¹ ^ k = χ ↔ b ν = χ * υ ^ k := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul]
  simp only [hiff]
  exact hb.mem_range_iff_existsUnique.symm

/-- *Splitting-character criterion.* Let {lean}`b : U →* G` be injective with range cut out by
$`\operatorname{res}(g) = 1` for a homomorphism {lean}`res : G →* K` such that
{lean}`res υ ^ 2 = 1`. Then $`\chi : G` equals $`b(\nu) \cdot {\upsilon^{-1}}^k` for a unique
$`\nu : U` iff {lean}`res χ = res υ ^ k`. -/
theorem existsUnique_mul_inv_pow_eq_iff_map_eq_map_pow {K : Type*} [Monoid K]
    (hb : Function.Injective b) (res : G →* K) (hrange : ∀ g : G, g ∈ Set.range b ↔ res g = 1)
    {υ : G} (hυ : res υ ^ 2 = 1) (χ : G) (k : ℕ) :
    (∃! ν : U, b ν * υ⁻¹ ^ k = χ) ↔ res χ = res υ ^ k := by
  rw [existsUnique_mul_inv_pow_eq_iff b hb υ χ k, hrange, map_mul, map_pow]
  have hsq : res υ ^ k * res υ ^ k = 1 := by
    rw [← pow_add, ← mul_two, pow_mul', hυ, one_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hsq]⟩
  calc
    res χ = res χ * (res υ ^ k * res υ ^ k) := by rw [hsq, mul_one]
    _ = (res χ * res υ ^ k) * res υ ^ k := (mul_assoc _ _ _).symm
    _ = res υ ^ k := by rw [h, one_mul]

end GroupTarget

section MonoidSource

variable {U G : Type*} [Monoid U] [Group G] (b : U →* G)

/-- Adding $`2 \cdot l` to the rank while multiplying {lean}`ν` by $`u^l` leaves
{lean}`b ν * υ⁻¹ ^ k` unchanged whenever {lean}`b u = υ ^ 2`. -/
theorem map_mul_pow_mul_inv_pow_add_two_mul {u : U} {υ : G} (hu : b u = υ ^ 2) (ν : U) (k l : ℕ) :
    b (ν * u ^ l) * υ⁻¹ ^ (k + 2 * l) = b ν * υ⁻¹ ^ k := by
  simp only [map_mul, map_pow, hu, ← pow_mul, Nat.add_comm k (2 * l), pow_add]
  group

/-- Evaluating {lean}`b (u ^ m) * υ⁻¹ ^ (n + m)` when {lean}`b u = υ ^ 2` gives
$`\upsilon^{(m : \mathbb{Z}) - n}`. -/
theorem map_pow_mul_inv_pow_add {u : U} {υ : G} (hu : b u = υ ^ 2) (n m : ℕ) :
    b (u ^ m) * υ⁻¹ ^ (n + m) = υ ^ ((m : ℤ) - n) := by
  simp only [map_pow, hu, zpow_sub, zpow_natCast]
  group

/-- Twisting {lean}`ν` by $`u^{n / 2}` reduces the rank-{lean}`n` twisted image to its parity:
{lean}`b ν` when {lean}`n` is even and {lean}`b ν * υ⁻¹` when {lean}`n` is odd. -/
theorem map_mul_pow_div_two_mul_inv_pow_eq_ite {u : U} {υ : G} (hu : b u = υ ^ 2) (ν : U)
    (n : ℕ) :
    b (ν * u ^ (n / 2)) * υ⁻¹ ^ n = if Even n then b ν else b ν * υ⁻¹ := by
  have hmod : b (ν * u ^ (n / 2)) * υ⁻¹ ^ n = b ν * υ⁻¹ ^ (n % 2) := by
    simpa only [Nat.mod_add_div] using
      map_mul_pow_mul_inv_pow_add_two_mul b hu ν (n % 2) (n / 2)
  rw [hmod]
  split_ifs with hn
  · rw [Nat.even_iff.mp hn, pow_zero, mul_one]
  · rw [Nat.not_even_iff.mp hn, pow_one]

end MonoidSource

section CommGroupTarget

/-- Multiplicativity of rank-twisted images: multiplying $`\nu, \nu'` adds the ranks $`k, l`. -/
theorem map_mul_mul_inv_pow_add {U G : Type*} [MulOneClass U] [CommGroup G] (b : U →* G) (υ : G)
    (ν ν' : U) (k l : ℕ) :
    b (ν * ν') * υ⁻¹ ^ (k + l) = (b ν * υ⁻¹ ^ k) * (b ν' * υ⁻¹ ^ l) := by
  rw [map_mul, pow_add, mul_mul_mul_comm]

variable {U G : Type*} [Group U] [CommGroup G] (b : U →* G)

/-- Replacing {lean}`ν` by $`\nu^{-1} \cdot u^k` when {lean}`b u = υ ^ 2` inverts the rank-{lean}`k`
twisted image {lean}`b ν * υ⁻¹ ^ k`. -/
theorem map_inv_mul_pow_mul_inv_pow_eq_inv {u : U} {υ : G} (hu : b u = υ ^ 2) (ν : U) (k : ℕ) :
    b (ν⁻¹ * u ^ k) * υ⁻¹ ^ k = (b ν * υ⁻¹ ^ k)⁻¹ := by
  simp only [map_mul, map_inv, map_pow, hu, mul_inv]
  group

/-- Inverting the parity-twisted image of $`\nu^{-1}` gives {lean}`b ν` when {lean}`n` is even and
{lean}`b ν * υ` when {lean}`n` is odd. -/
theorem inv_map_inv_mul_pow_div_two_mul_inv_pow_eq_ite {u : U} {υ : G} (hu : b u = υ ^ 2) (ν : U)
    (n : ℕ) :
    (b (ν⁻¹ * u ^ (n / 2)) * υ⁻¹ ^ n)⁻¹ = if Even n then b ν else b ν * υ := by
  rw [map_mul_pow_div_two_mul_inv_pow_eq_ite b hu ν⁻¹ n, map_inv]
  split_ifs
  · rw [inv_inv]
  · rw [mul_inv, inv_inv, inv_inv]

end CommGroupTarget

end MonoidHom
