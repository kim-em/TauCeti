/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.Algebra.Group.Even
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational representatives of the square classes of $`\mathbb{Q}_2`

Every nonzero $`2`-adic number is, up to a square, exactly one of the eight rational numbers

$`(-1)^e \cdot 2^a \cdot 5^b`,  $`e, a, b \in \{0, 1\}`.

Here $`a` is the parity of the valuation, and $`e`, $`b` are Serre's signs $`\varepsilon(u)`,
$`\omega(u)` of the unit part $`u`, which are read off the residue of $`u` modulo $`8`. This file
records these representatives as rational numbers,
{forward_lean}`TauCeti.dyadicRepresentative e a b`, and proves that they classify the square classes
of $`\mathbb{Q}_2` with explicit exponents.

The four numbers $`(-1)^e \cdot 2^a`, {forward_lean}`TauCeti.dyadicGlobalTwist e a`, are the units
$`1, -1, 2, -2` of $`\mathbb{Z}[1/2]`, one in each square class of those units. They account for the
sign and the valuation bit of a representative:
$`(-1)^e 2^a 5^b \cdot (-1)^e 2^a = 5^b (2^a)^2`. So for every $`c \in \mathbb{Q}_2^x`
exactly one of the four global units $`u` moves $`c` into the class of $`1` or of $`5`, which are
the classes of $`\mathbb{Q}_2` that become squares in the unramified quadratic extension. This is
how a quadratic twist over $`\mathbb{Q}_2` is matched by a twist defined over $`\mathbb{Z}[1/2]` up
to an unramified local twist, as in Schröer's comparison of the canonical double covers of an
Enriques family over $`\mathbb{Z}`.

The classification itself is the basis $`-1`, $`2`, $`5` of the square-class group
$`\mathbb{Q}_2^x/(\mathbb{Q}_2^x)^2`, {name}`TauCeti.padicTwoSquareClassBasis`; this file reads it
on rational representatives and on elements of $`\mathbb{Q}_2`, not of $`\mathbb{Q}_2^x`.

## Main definitions

* {forward_lean}`TauCeti.dyadicRepresentative e a b`: the rational number
  $`(-1)^e \cdot 2^a \cdot 5^b`.
* {forward_lean}`TauCeti.dyadicGlobalTwist e a`: the rational number $`(-1)^e \cdot 2^a`.

## Main results

* {forward}`TauCeti.isSquare_div_dyadicRepresentative_iff`: for $`x = 2^n u` with
  $`u \in \mathbb{Z}_2^x`, the quotient $`x / ((-1)^e 2^a 5^b)` is a square exactly when
  $`e = \varepsilon(u)`, $`a \equiv n` and $`b = \omega(u)` modulo $`2`.
* {forward}`TauCeti.existsUnique_isSquare_div_dyadicRepresentative`: every nonzero
  $`x \in \mathbb{Q}_2` has exactly one triple $`(e, a, b)` for which $`x / ((-1)^e 2^a 5^b)` is a
  square.
* {forward}`TauCeti.dyadicRepresentative_mul_dyadicGlobalTwist`:
  $`(-1)^e 2^a 5^b \cdot (-1)^e 2^a = 5^b (2^a)^2`.
* {forward}`TauCeti.existsUnique_exists_isSquare_mul_dyadicGlobalTwist_div_five_pow`: for every
  nonzero $`c \in \mathbb{Q}_2` exactly one $`u \in \{1, -1, 2, -2\}` makes $`c u` a square or $`5`
  times a square.

## References

* J.-P. Serre, _A Course in Arithmetic_, Chapter II, §3.3, Theorem 4.
* S. Schröer, _There is no Enriques surface over the integers_, Annals of Mathematics 197 (2023),
  Proposition 5.5.
-/

public section

namespace TauCeti

/-- The rational number $`(-1)^e \cdot 2^a \cdot 5^b` for exponents $`e, a, b \in \{0, 1\}`. Read in
$`\mathbb{Q}_2`, these eight numbers represent the eight square classes
({forward}`TauCeti.existsUnique_isSquare_div_dyadicRepresentative`). -/
def dyadicRepresentative (e a b : Fin 2) : ℚ :=
  (-1) ^ e.val * 2 ^ a.val * 5 ^ b.val

/-- The rational number $`(-1)^e \cdot 2^a` for exponents $`e, a \in \{0, 1\}`. These are the units
$`1, -1, 2, -2` of $`\mathbb{Z}[1/2]`, and they remove the sign and valuation bits of
{forward_lean}`TauCeti.dyadicRepresentative e a b`
({forward}`TauCeti.dyadicRepresentative_mul_dyadicGlobalTwist`). -/
def dyadicGlobalTwist (e a : Fin 2) : ℚ :=
  (-1) ^ e.val * 2 ^ a.val

theorem dyadicRepresentative_def (e a b : Fin 2) :
    dyadicRepresentative e a b = (-1) ^ e.val * 2 ^ a.val * 5 ^ b.val :=
  (rfl)

theorem dyadicGlobalTwist_def (e a : Fin 2) :
    dyadicGlobalTwist e a = (-1) ^ e.val * 2 ^ a.val :=
  (rfl)

/-- The image of {lean}`TauCeti.dyadicRepresentative e a b` in a division ring of characteristic
zero. -/
@[simp]
theorem cast_dyadicRepresentative {K : Type*} [DivisionRing K] [CharZero K] (e a b : Fin 2) :
    ((dyadicRepresentative e a b : ℚ) : K) = (-1) ^ e.val * 2 ^ a.val * 5 ^ b.val := by
  simp [dyadicRepresentative_def]

/-- The image of {lean}`TauCeti.dyadicGlobalTwist e a` in a division ring of characteristic zero. -/
@[simp]
theorem cast_dyadicGlobalTwist {K : Type*} [DivisionRing K] [CharZero K] (e a : Fin 2) :
    ((dyadicGlobalTwist e a : ℚ) : K) = (-1) ^ e.val * 2 ^ a.val := by
  simp [dyadicGlobalTwist_def]

theorem dyadicRepresentative_ne_zero (e a b : Fin 2) : dyadicRepresentative e a b ≠ 0 := by
  simp [dyadicRepresentative_def]

theorem dyadicGlobalTwist_ne_zero (e a : Fin 2) : dyadicGlobalTwist e a ≠ 0 := by
  simp [dyadicGlobalTwist_def]

/-- A representative is its global twist times $`5^b`. -/
theorem dyadicRepresentative_eq_dyadicGlobalTwist_mul (e a b : Fin 2) :
    dyadicRepresentative e a b = dyadicGlobalTwist e a * 5 ^ b.val :=
  (rfl)

/-- *Removing the sign and valuation bits.* Multiplying $`(-1)^e 2^a 5^b` by the global twist
$`(-1)^e 2^a` leaves $`5^b` times the square $`(2^a)^2`. -/
theorem dyadicRepresentative_mul_dyadicGlobalTwist (e a b : Fin 2) :
    dyadicRepresentative e a b * dyadicGlobalTwist e a = 5 ^ b.val * (2 ^ a.val) ^ 2 := by
  have h : ((-1 : ℚ) ^ e.val) ^ 2 = 1 := by rw [pow_right_comm, neg_one_sq, one_pow]
  rw [dyadicRepresentative_def, dyadicGlobalTwist_def]
  linear_combination (5 ^ b.val * (2 ^ a.val) ^ 2 : ℚ) * h

/-! ### The square classes of $`\mathbb{Q}_2` -/

/-- *The square class of $`x / ((-1)^e 2^a 5^b)` in $`\mathbb{Q}_2`.* For $`x = 2^n u` with
{lean}`u` a unit of $`\mathbb{Z}_2`, the quotient $`x / ((-1)^e 2^a 5^b)` is a square exactly when
{lean}`e` is Serre's sign $`\varepsilon(u)`, $`a \equiv n`, and {lean}`b` is Serre's sign
$`\omega(u)`, all modulo $`2`. -/
theorem isSquare_div_dyadicRepresentative_iff {x : ℚ_[2]} {n : ℤ} {u : ℤ_[2]ˣ}
    (hx : x = 2 ^ n * u) (e a b : Fin 2) :
    IsSquare (x / dyadicRepresentative e a b) ↔
      (e.val : ZMod 2) = serreEps u ∧ (a.val : ZMod 2) = n ∧ (b.val : ZMod 2) = serreOmega u := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact mul_ne_zero (zpow_ne_zero _ two_ne_zero) (PadicInt.coe_ne_zero.mpr u.ne_zero)
  have hr0 : ((dyadicRepresentative e a b : ℚ) : ℚ_[2]) ≠ 0 :=
    Rat.cast_ne_zero.mpr (dyadicRepresentative_ne_zero e a b)
  -- Both `x` and the representative have explicit coordinates in the basis `-1`, `2`, `5`.
  have hX : squareClass (Units.mk0 x hx0) =
      padicTwoSquareClassBasis.equivFun.symm ![serreEps u, (n : ZMod 2), serreOmega u] :=
    squareClass_eq_padicTwoSquareClassBasis_equivFun_symm (by rw [Units.val_mk0, hx])
  have hR : squareClass (Units.mk0 _ hr0) = padicTwoSquareClassBasis.equivFun.symm
      ![((e.val : ℤ) : ZMod 2), ((a.val : ℤ) : ZMod 2), ((b.val : ℤ) : ZMod 2)] := by
    rw [← squareClass_neg_one_zpow_mul_two_zpow_mul_five_zpow_padicTwo]
    congr 1
    ext
    simp
  rw [isSquare_div_iff_squareClass_eq hx0 hr0, eq_comm, hX, hR,
    padicTwoSquareClassBasis.equivFun.symm.injective.eq_iff]
  simp only [Int.cast_natCast, funext_iff, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]

/-- *The eight square classes of $`\mathbb{Q}_2`.* Every nonzero $`x \in \mathbb{Q}_2` has exactly
one triple $`(e, a, b) \in \{0, 1\}^3` for which $`x / ((-1)^e 2^a 5^b)` is a square. The
nonvanishing of {lean}`x` is needed: for $`x = 0` all eight quotients are the square $`0`. -/
theorem existsUnique_isSquare_div_dyadicRepresentative {x : ℚ_[2]} (hx : x ≠ 0) :
    ∃! t : Fin 2 × Fin 2 × Fin 2, IsSquare (x / dyadicRepresentative t.1 t.2.1 t.2.2) := by
  obtain ⟨u, hu⟩ := Padic.exists_eq_zpow_valuation_mul hx
  have hx' : x = 2 ^ x.valuation * u := by exact_mod_cast hu
  -- Distinct exponents in `{0, 1}` stay distinct modulo `2`.
  have hinj : ∀ i j : Fin 2, (i.val : ZMod 2) = j.val → i = j := by decide
  refine ⟨(⟨(serreEps u).val, ZMod.val_lt _⟩, ⟨(x.valuation : ZMod 2).val, ZMod.val_lt _⟩,
    ⟨(serreOmega u).val, ZMod.val_lt _⟩), ?_, ?_⟩
  · exact (isSquare_div_dyadicRepresentative_iff hx' _ _ _).mpr (by simp)
  · rintro ⟨e, a, b⟩ h
    obtain ⟨he, ha, hb⟩ := (isSquare_div_dyadicRepresentative_iff hx' e a b).mp h
    simp only [Prod.mk.injEq]
    refine ⟨hinj _ _ ?_, hinj _ _ ?_, hinj _ _ ?_⟩ <;> simpa

/-- *Matching a dyadic class by a global unit.* For every nonzero $`c \in \mathbb{Q}_2` exactly one
of the four units $`(-1)^e 2^a \in \{1, -1, 2, -2\}` of $`\mathbb{Z}[1/2]` moves {lean}`c` into the
square class of $`1` or of $`5`: $`c (-1)^e 2^a / 5^b` is a square for some $`b \in \{0, 1\}`. If
{lean}`c` lies in the class of $`(-1)^e 2^a 5^b`, the unit is $`(-1)^e 2^a` and the remaining class
is that of $`5^b`. -/
theorem existsUnique_exists_isSquare_mul_dyadicGlobalTwist_div_five_pow {c : ℚ_[2]} (hc : c ≠ 0) :
    ∃! s : Fin 2 × Fin 2, ∃ b : Fin 2,
      IsSquare (c * dyadicGlobalTwist s.1 s.2 / 5 ^ b.val) := by
  -- `c u / 5 ^ b` is `c / ((-1) ^ e 2 ^ a 5 ^ b)` times the nonzero square `u²`.
  have key (e a b : Fin 2) : IsSquare (c * dyadicGlobalTwist e a / 5 ^ b.val) ↔
      IsSquare (c / dyadicRepresentative e a b) := by
    have hu : ((dyadicGlobalTwist e a : ℚ) : ℚ_[2]) ≠ 0 :=
      Rat.cast_ne_zero.mpr (dyadicGlobalTwist_ne_zero e a)
    have h : c * dyadicGlobalTwist e a / 5 ^ b.val =
        c / dyadicRepresentative e a b * (dyadicGlobalTwist e a : ℚ_[2]) ^ 2 := by
      rw [dyadicRepresentative_eq_dyadicGlobalTwist_mul]
      push_cast
      field_simp
    rw [h, hu.isUnit.isSquare_mul_sq_iff]
  obtain ⟨⟨e, a, b⟩, ht, huniq⟩ := existsUnique_isSquare_div_dyadicRepresentative hc
  refine ⟨(e, a), ⟨b, (key e a b).mpr ht⟩, ?_⟩
  rintro ⟨e', a'⟩ ⟨b', h'⟩
  have := huniq (e', a', b') ((key e' a' b').mp h')
  simp only [Prod.mk.injEq] at this ⊢
  exact ⟨this.1, this.2.1⟩

end TauCeti
