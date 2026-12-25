/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import Mathlib.Data.ZMod.Coprime
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic Dirichlet characters at an odd prime-power level

For an odd prime $`p` and every $`k`, the quadratic Dirichlet characters modulo $`p^k` are the
principal character and, when $`k \ge 1`, the lift by {name}`DirichletCharacter.changeLevel` of the
Legendre character {name}`quadraticChar` of $`\operatorname{ZMod}(p)`.

The route avoids the primitive character. A character $`\chi` with $`\chi^2 = 1` is trivial on
squares of units, and for odd $`p` every unit of {forward_lean}`ZMod (p ^ (k + 1))` that reduces to
$`1` modulo $`p` is a square ({name}`ZMod.isSquare_of_unitsMap_eq_one`), so $`\chi` factors through
$`p`. At the prime level $`p`, a nonprincipal quadratic character takes the value $`-1` at some
unit, which is then a nonsquare; since the product of two nonsquares is a square, it takes the value
$`-1` at every nonsquare, and so it is the Legendre character.

The descent is proved for characters of order dividing two with values in any commutative monoid
with zero, and the classification for values in any commutative ring. Every result in this file
assumes that $`p` is an odd prime, and none of them holds for all powers of $`2`: there are four
quadratic characters modulo $`8`.

## Main results

* {forward}`DirichletCharacter.factorsThrough_prime_of_sq_eq_one`: for an odd prime $`p`, a
  character of order dividing two at level $`p^k`, $`k \ne 0`, factors through $`p`.
* {forward}`DirichletCharacter.conductor_eq_one_or_eq_prime_of_sq_eq_one`: for an odd prime $`p`,
  its conductor is $`1` or $`p`.
* {forward}`DirichletCharacter.isQuadratic_iff_eq_one_or_eq_changeLevel_quadraticChar`: the
  classification at level $`p^k` for an odd prime $`p`.
* {forward}`MulChar.IsQuadratic.apply_intCast_eq_legendreSym`: for an odd prime $`p`, a nonprincipal
  quadratic character at level $`p^k` takes the value $`\operatorname{legendreSym}(p, n)` at every
  integer $`n`.
* {forward}`DirichletCharacter.natCard_isQuadratic_prime_pow`: for an odd prime $`p`, with values in
  a nontrivial ring of characteristic other than $`2`, there are two quadratic characters at level
  $`p^k` for $`k \ne 0` and one at level $`1`. They form a group under multiplication by
  {name}`MulChar.IsQuadratic.mul`.

The prime-level classification is the finite-field classification
{name}`MulChar.isQuadratic_iff_eq_one_or_eq_quadraticChar` of
{module}`TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic` at {forward_lean}`F = ZMod p`. The
conductor $`p` of the lifted Legendre character,
{name}`DirichletCharacter.conductor_changeLevel_quadraticChar` (for odd $`p` and a nontrivial
coefficient ring of characteristic other than $`2`), is in
{module}`TauCeti.NumberTheory.DirichletCharacter.Quadratic`.

## References

H. L. Montgomery and R. C. Vaughan, _Multiplicative Number Theory I. Classical Theory_,
Cambridge University Press, 2007, §9.3, pp. 295–296.
-/

public section

namespace DirichletCharacter

variable {R : Type*}

section Descent

variable [CommMonoidWithZero R] {p k : ℕ}

/-- *Descent to the prime.* For an odd prime {lean}`p` and $`k \ne 0`, a character of level $`p^k`
whose square is trivial factors through {lean}`p`: it is trivial on the units reducing to $`1`
modulo {lean}`p`, which are squares. -/
theorem factorsThrough_prime_of_sq_eq_one (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≠ 0)
    (χ : DirichletCharacter R (p ^ k)) (hχ : χ ^ 2 = 1) : χ.FactorsThrough p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine (factorsThrough_iff_ker_unitsMap (dvd_pow_self p k.succ_ne_zero)).mpr fun u hu ↦ ?_
  obtain ⟨v, rfl⟩ := ZMod.isSquare_of_unitsMap_eq_one hp hp2 (MonoidHom.mem_ker.mp hu)
  refine MonoidHom.mem_ker.mpr (Units.ext ?_)
  rw [MulChar.coe_toUnitHom, Units.val_one, Units.val_mul, map_mul, ← sq,
    ← MulChar.pow_apply' χ two_ne_zero, hχ, MulChar.one_apply_coe]

/-- The conductor of a character of order dividing two at level $`p^k`, for an odd prime {lean}`p`,
divides {lean}`p`. -/
theorem conductor_dvd_prime_of_sq_eq_one (hp : p.Prime) (hp2 : p ≠ 2)
    (χ : DirichletCharacter R (p ^ k)) (hχ : χ ^ 2 = 1) : χ.conductor ∣ p := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact χ.conductor_dvd_level.trans (by simp)
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact conductor_dvd_of_mem_conductorSet χ (factorsThrough_prime_of_sq_eq_one hp hp2 hk χ hχ)

/-- The conductor of a character of order dividing two at level $`p^k`, for an odd prime {lean}`p`,
is $`1` or {lean}`p`. -/
theorem conductor_eq_one_or_eq_prime_of_sq_eq_one (hp : p.Prime) (hp2 : p ≠ 2)
    (χ : DirichletCharacter R (p ^ k)) (hχ : χ ^ 2 = 1) : χ.conductor = 1 ∨ χ.conductor = p :=
  (Nat.dvd_prime hp).mp (conductor_dvd_prime_of_sq_eq_one hp hp2 χ hχ)

end Descent

section Classification

variable [CommRing R] {p : ℕ} [Fact p.Prime]

/-- *The quadratic characters at an odd prime-power level.* For an odd prime {lean}`p` and every
{lean}`k`, a Dirichlet character modulo $`p^k` is quadratic exactly when it is principal or the lift
by {name}`changeLevel` of the Legendre character {lean}`quadraticChar (ZMod p)`. The lift exists
only for $`k \ge 1`; at $`k = 0` the level is $`1` and the only character is principal
(Montgomery–Vaughan, §9.3, pp. 295–296). -/
theorem isQuadratic_iff_eq_one_or_eq_changeLevel_quadraticChar (hp2 : p ≠ 2) (k : ℕ)
    (χ : DirichletCharacter R (p ^ k)) :
    χ.IsQuadratic ↔ χ = 1 ∨ ∃ h : p ∣ p ^ k,
      χ = changeLevel h ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨fun hχ ↦ ?_, ?_⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · exact Or.inl (level_one' χ (pow_zero p))
    obtain ⟨hd, ψ, rfl⟩ := factorsThrough_prime_of_sq_eq_one hp hp2 hk χ hχ.sq_eq_one
    rcases (MulChar.isQuadratic_iff_eq_one_or_eq_quadraticChar ψ).mp
      ((isQuadratic_changeLevel_iff hd).mp hχ) with rfl | rfl
    · exact Or.inl (changeLevel_one hd)
    · exact Or.inr ⟨hd, rfl⟩
  · rintro (rfl | ⟨h, rfl⟩)
    · exact MulChar.isQuadratic_one
    · exact (quadraticChar_isQuadratic _ |>.comp _).changeLevel h

/-- For an odd prime {lean}`p`, the value of a nonprincipal quadratic character at level $`p^k` at
an integer {lean}`n` is the Legendre symbol {lean}`legendreSym p n`, including the value $`0` when
$`p \mid n`. (A nonprincipal character exists only for $`k \ne 0`.) -/
theorem _root_.MulChar.IsQuadratic.apply_intCast_eq_legendreSym (hp2 : p ≠ 2) {k : ℕ}
    {χ : DirichletCharacter R (p ^ k)} (hχ : χ.IsQuadratic) (h1 : χ ≠ 1) (n : ℤ) :
    χ n = legendreSym p n := by
  have hp : p.Prime := Fact.out
  obtain ⟨h, rfl⟩ :=
    ((isQuadratic_iff_eq_one_or_eq_changeLevel_quadraticChar hp2 k χ).mp hχ).resolve_left h1
  by_cases hn : (n : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p n).mpr hn, Int.cast_zero]
    refine MulChar.map_nonunit _ fun hu ↦ ?_
    have := hu.map (ZMod.castHom h (ZMod p))
    rw [map_intCast, hn] at this
    exact not_isUnit_zero this
  · have hcop : IsCoprime n p :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by_contra fun hg ↦ hn (ZMod.eq_zero_of_gcd_ne_one hp hg))
    rw [changeLevel_eq_cast_of_dvd' _ h (by simpa using hcop.pow_right (n := k)),
      MulChar.ringHomComp_apply, eq_intCast, legendreSym]

/-- *The number of quadratic characters at an odd prime-power level.* For an odd prime {lean}`p`,
with values in a nontrivial ring of characteristic other than $`2`, there are two quadratic
characters modulo $`p^k` for $`k \ne 0`, and one modulo $`p^0 = 1`. -/
theorem natCard_isQuadratic_prime_pow [Nontrivial R] (hR : ringChar R ≠ 2) (hp2 : p ≠ 2)
    (k : ℕ) :
    Nat.card {χ : DirichletCharacter R (p ^ k) // χ.IsQuadratic} = if k = 0 then 1 else 2 := by
  split_ifs with hk
  · subst hk
    exact Nat.card_eq_one_iff_exists.mpr
      ⟨⟨1, MulChar.isQuadratic_one⟩, fun χ ↦ Subtype.ext (level_one' χ.val (pow_zero p))⟩
  · have h : p ∣ p ^ k := dvd_pow_self p hk
    have hset : {χ : DirichletCharacter R (p ^ k) | χ.IsQuadratic} =
        {1, changeLevel h ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R))} := by
      ext χ
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        isQuadratic_iff_eq_one_or_eq_changeLevel_quadraticChar hp2 k χ, exists_prop_of_true h]
    have hne : (1 : DirichletCharacter R (p ^ k)) ≠
        changeLevel h ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom R)) := by
      rw [← changeLevel_one h]
      exact fun h' ↦ TauCeti.quadraticChar_ringHomComp_ne_one (by rwa [ZMod.ringChar_zmod_n]) hR
        (changeLevel_injective h h').symm
    rw [← Set.coe_ofPred, Nat.card_coe_set_eq, hset, Set.ncard_pair hne]

end Classification

end DirichletCharacter
