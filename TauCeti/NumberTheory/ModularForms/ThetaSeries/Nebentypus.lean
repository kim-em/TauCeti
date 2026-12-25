/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.GaussSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The nebentypus of an even lattice

Let $`L` be an even full lattice of even rank $`2k` and level $`N` in a real inner product space,
with signed discriminant $`D_L = (-1)^k \det L` ({name}`ZLattice.signedDiscr` of $`L`). The
Kronecker character $`(D_L / \cdot)` is a Dirichlet character of modulus $`|D_L|`, and its conductor
divides $`N` ({name}`ZLattice.IsEven.conductor_kroneckerChar_signedDiscr_dvd_level`), even though
$`N` need not divide $`|D_L|`. Inducing its primitive character up to modulus $`N` gives the
*nebentypus*

$`\chi_L`, a {name}`DirichletCharacter` with values in $`R` and modulus $`N`,

the character that appears in the Hecke–Schoeneberg transformation law
$`\Theta_L \mid[k] A = \chi_L(d) \Theta_L` of the theta series of $`L` under $`\Gamma_0(N)` (proved
in {module -checked}`TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel`). The nebentypus is
characterized by its values on integers coprime to $`N`, where it is the Kronecker symbol:
$`\chi_L a = (D_L / a)`, which is the Jacobi symbol when $`a` is odd
({forward}`ZLattice.IsEven.nebentypus_intCast`,
{forward}`ZLattice.IsEven.nebentypus_natCast_eq_jacobiSym`). It is quadratic, it takes the value
$`(-1)^k` at $`-1`, it has the same conductor as $`(D_L / \cdot)`, and it is trivial if and only if
$`D_L` is a square ({forward}`ZLattice.IsEven.nebentypus_eq_one_iff_isSquare`), in particular when
$`L` is unimodular.

The coefficient ring $`R` only needs $`2 \ne 0`, the hypothesis under which the conductor of
$`(D_L / \cdot)` is known to divide $`N`. The unit-homomorphism form of $`\chi_L`, used for spaces
of modular forms with character, is {name}`MulChar.equivToUnitHom` applied to
{forward}`ZLattice.IsEven.nebentypus` (written hL.nebentypus R hE, for the evenness proof hL, the
ring $`R` and the rank hypothesis hE).

## Main definitions

* {forward}`ZLattice.IsEven.nebentypus`: the nebentypus $`\chi_L`, a {name}`DirichletCharacter` with
  values in $`R` and modulus $`\operatorname{level}(L)` of an even full lattice $`L` of even rank.

## Main statements

* {forward}`ZLattice.IsEven.nebentypus_def`: $`\chi_L` is the induction of the primitive character
  of $`(D_L / \cdot)` to $`\operatorname{level}(L)`.
* {forward}`ZLattice.IsEven.nebentypus_intCast`, {forward}`ZLattice.IsEven.nebentypus_natCast`,
  {forward}`ZLattice.IsEven.nebentypus_natCast_eq_jacobiSym`: $`\chi_L a = (D_L / a)` for every
  integer $`a` coprime to the level, and $`\chi_L a = J(D_L | a)` when $`a` is odd.
* {forward}`ZLattice.IsEven.nebentypus_isQuadratic`, {forward}`ZLattice.IsEven.nebentypus_neg_one`:
  $`\chi_L` is quadratic and $`\chi_L (-1) = (-1)^k`.
* {forward}`ZLattice.IsEven.conductor_nebentypus`: $`\chi_L` and $`(D_L / \cdot)` have the same
  conductor.
* {forward}`ZLattice.IsEven.nebentypus_eq_one_iff_isSquare`,
  {forward}`ZLattice.IsEven.nebentypus_eq_one_of_isUnimodular`: $`\chi_L` is trivial if and only if
  $`D_L` is a square, and in particular when $`L` is unimodular.

## References

* E. Hecke, _Analytische Arithmetik der positiven quadratischen Formen_, Kgl. Danske Vid. Selsk.
  Math.-fys. Medd. XVII, 12 (1940).
* B. Schoeneberg, _Elliptic Modular Functions_, Springer, 1974, Chapter IX.
* W. Ebeling, _Lattices and Codes_, 3rd ed., Springer, 2013, Chapter 3.
-/

public section

open Module

namespace ZLattice.IsEven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  (R : Type*) [CommRing R] [NeZero (2 : R)] (hL : IsEven L) (hE : Even (finrank ℝ E))

/-- The *nebentypus* $`\chi_L` of an even full lattice {lean}`L` of even rank: the primitive
character of the Kronecker character $`(D_L / \cdot)` of the signed discriminant
$`D_L = \operatorname{signedDiscr}(L)`, induced up to modulus {lean}`level L`. This is legitimate
because the conductor of $`(D_L / \cdot)` divides the level
({name}`ZLattice.IsEven.conductor_kroneckerChar_signedDiscr_dvd_level`). On integers $`a` coprime to
the level, $`\chi_L a = (D_L / a)` ({forward}`ZLattice.IsEven.nebentypus_intCast`). -/
noncomputable def nebentypus : DirichletCharacter R (level L) :=
  DirichletCharacter.changeLevel (hL.conductor_kroneckerChar_signedDiscr_dvd_level R hE)
    (TauCeti.kroneckerChar R (signedDiscr L) (hL.signedDiscr_modEq_zero_or_one hE)
      hL.isIntegral.signedDiscr_ne_zero).primitiveCharacter

variable {R}

/-- The nebentypus is the induction of the primitive discriminant character to the level. -/
theorem nebentypus_def :
    hL.nebentypus R hE =
      DirichletCharacter.changeLevel (hL.conductor_kroneckerChar_signedDiscr_dvd_level R hE)
        (TauCeti.kroneckerChar R (signedDiscr L) (hL.signedDiscr_modEq_zero_or_one hE)
          hL.isIntegral.signedDiscr_ne_zero).primitiveCharacter := (rfl)

/-- *The values of the nebentypus.* On an integer {lean}`a` coprime to the level, $`\chi_L a` is the
Kronecker symbol $`(D_L / a)` of the signed discriminant. -/
@[simp]
theorem nebentypus_intCast {a : ℤ} (ha : IsCoprime a (level L)) :
    hL.nebentypus R hE a = TauCeti.kroneckerSym (signedDiscr L) a := by
  rw [nebentypus_def, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ha,
    DirichletCharacter.primitiveCharacter_apply_of_isCoprime _ ?_, TauCeti.kroneckerChar_intCast]
  rw [Int.natCast_natAbs, IsCoprime.abs_right_iff]
  exact isCoprime_signedDiscr_of_isCoprime_level ha

/-- On a natural number {lean}`a` coprime to the level, $`\chi_L a` is the Kronecker symbol
$`(D_L / a)`. -/
theorem nebentypus_natCast {a : ℕ} (ha : a.Coprime (level L)) :
    hL.nebentypus R hE a = TauCeti.kroneckerSym (signedDiscr L) a := by
  rw [← Int.cast_natCast, hL.nebentypus_intCast hE (Nat.isCoprime_iff_coprime.mpr ha)]

/-- On an odd natural number {lean}`a` coprime to the level, $`\chi_L a` is the Jacobi symbol
$`J(D_L | a)`. -/
theorem nebentypus_natCast_eq_jacobiSym {a : ℕ} (hodd : Odd a) (ha : a.Coprime (level L)) :
    hL.nebentypus R hE a = jacobiSym (signedDiscr L) a := by
  rw [hL.nebentypus_natCast hE ha, TauCeti.kroneckerSym_eq_jacobiSym _ hodd]

/-- The nebentypus is quadratic: it takes only the values $`0`, $`1` and $`-1`. -/
theorem nebentypus_isQuadratic : (hL.nebentypus R hE).IsQuadratic := by
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  by_cases ha : IsCoprime a (level L)
  · rw [hL.nebentypus_intCast hE ha]
    rcases TauCeti.kroneckerSym_trichotomy (signedDiscr L) a with h | h | h <;> simp [h]
  · exact Or.inl (MulChar.map_nonunit _
      (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]))

/-- *Parity of the nebentypus.* For an even full lattice of rank $`2k`, $`\chi_L (-1) = (-1)^k`. -/
theorem nebentypus_neg_one {k : ℕ} (hk : finrank ℝ E = 2 * k) :
    hL.nebentypus R hE (-1) = (-1) ^ k := by
  have h := hL.nebentypus_intCast (R := R) hE (a := -1) isCoprime_one_left.neg_left
  rw [Int.cast_neg, Int.cast_one] at h
  rw [h, ← TauCeti.kroneckerChar_intCast (hL.signedDiscr_modEq_zero_or_one hE)
    hL.isIntegral.signedDiscr_ne_zero, Int.cast_neg, Int.cast_one,
    hL.kroneckerChar_signedDiscr_neg_one R hk]

/-- The nebentypus has the same conductor as the Kronecker character $`(D_L / \cdot)`. -/
theorem conductor_nebentypus :
    (hL.nebentypus R hE).conductor =
      (TauCeti.kroneckerChar R (signedDiscr L) (hL.signedDiscr_modEq_zero_or_one hE)
        hL.isIntegral.signedDiscr_ne_zero).conductor := by
  have : NeZero (level L) := ⟨hL.isIntegral.level_pos.ne'⟩
  rw [nebentypus_def, DirichletCharacter.conductor_changeLevel]
  exact (DirichletCharacter.isPrimitive_def _).mp
    (DirichletCharacter.primitiveCharacter_isPrimitive _)

/-- *The nebentypus is trivial exactly when the signed discriminant is a square.* -/
@[simp]
theorem nebentypus_eq_one_iff_isSquare :
    hL.nebentypus R hE = 1 ↔ IsSquare (signedDiscr L) := by
  have : NeZero (level L) := ⟨hL.isIntegral.level_pos.ne'⟩
  have : NeZero (signedDiscr L).natAbs :=
    ⟨Int.natAbs_ne_zero.mpr hL.isIntegral.signedDiscr_ne_zero⟩
  rw [DirichletCharacter.eq_one_iff_conductor_eq_one, conductor_nebentypus,
    ← DirichletCharacter.eq_one_iff_conductor_eq_one, TauCeti.kroneckerChar_eq_one_iff_isSquare]

/-- The nebentypus of an even unimodular full lattice is trivial, since its signed discriminant is
$`1`. -/
@[simp]
theorem nebentypus_eq_one_of_isUnimodular (hU : IsUnimodular L) : hL.nebentypus R hE = 1 :=
  (hL.nebentypus_eq_one_iff_isSquare hE).mpr
    (hL.signedDiscr_eq_one_of_isUnimodular hU ▸ IsSquare.one)

end ZLattice.IsEven
