/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Symbol
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Formula
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.LocalField.Henselian
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert symbols over $`\mathbb{Q}_p` for odd $`p`

Let $`p` be an odd prime. The prime $`p` is a uniformizer of $`\mathbb{Q}_p` and the residue field
of $`\mathbb{Q}_p` is $`\mathbb{F}_p`, so the odd-residue formulas for the Hilbert symbol become
formulas in terms of residues modulo $`p`.

* The residue sign of a unit $`u` of $`\mathbb{Z}_p` is the quadratic character $`(u / p)` of its
  reduction modulo $`p`. Hence the odd-residue formula
  {name}`TauCeti.hilbertSymbol_oddResidue_formula`, read at the uniformizer $`p`, is Serre's closed
  formula: for $`a = p^{\alpha} u` and $`b = p^{\beta} v` with $`u, v` units of $`\mathbb{Z}_p`,
  $`(a, b)_p = (-1)^{\alpha \beta (p - 1)/2} \cdot (u / p)^{\beta} \cdot (v / p)^{\alpha}`. Every
  element of $`\mathbb{Q}_p^x` has this form, so the formula computes the symbol on all of
  $`\mathbb{Q}_p^x`; for integers it reads in Legendre symbols.
* Two integers prime to $`p` are units of $`\mathbb{Z}_p`, and their symbol is $`1`.
* For an integer $`n` prime to $`p`, the symbol $`(n, p)_p` is the Legendre symbol $`(n / p)`: it is
  $`1` exactly when $`n` is a square modulo $`p`. Together with the dyadic value
  {name (scope := "TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo")}`TauCeti.hilbertSymbol_natCast_natCast_padicTwo`,
  these are the local factors of the product formula behind quadratic reciprocity. As the symbol of
  a unit with the uniformizer detects squares, such an $`n` is a square in $`\mathbb{Q}_p` exactly
  when it is a square modulo $`p`.
* For $`p \equiv 3 (\operatorname{mod}(4))` the unit $`-1` has nonsquare residue in $`\mathbb{F}_p`,
  so $`(-1, p)_p = -1`: the prime $`p` is not of the form $`x^2 + y^2` in $`\mathbb{Q}_p`.
  Equivalently, by {name}`TauCeti.hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares`, the
  ternary form $`\langle1, 1, -p\rangle` is anisotropic over $`\mathbb{Q}_p`. For $`p = 3` this is
  the local obstruction carried by the form $`\langle1, 1, -3\rangle` over $`\mathbb{Q}`, which is
  isotropic over $`\mathbb{R}` but anisotropic over $`\mathbb{Q}_3`.

## Main results

* {forward}`Units.oddResidueSign_map_integerRingEquiv_symm_eq_quadraticChar`: the residue sign of a
  unit of $`\mathbb{Z}_p` is the quadratic character of its reduction modulo $`p`.
* {forward}`TauCeti.Padic.hilbertSymbol_formula_of_ne_two`: Serre's formula for the Hilbert symbol
  over $`\mathbb{Q}_p`.
* {forward}`TauCeti.Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast`: the same formula for
  $`p^{\alpha} m` and $`p^{\beta} n` with integers $`m, n` prime to $`p`, in Legendre symbols.
* {forward}`TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one`: $`(m, n)_p = 1` for integers
  $`m, n` prime to $`p`.
* {forward}`TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym`: $`(n, p)_p = (n / p)` for an
  integer $`n` prime to $`p`.
* {forward}`TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one`: an integer prime to $`p` is a
  square in $`\mathbb{Q}_p` exactly when it is a square modulo $`p`.
* {forward}`Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three`: $`(-1, p)_p = -1` when
  $`p \equiv 3 (\operatorname{mod}(4))`.

## References

* J.-P. Serre, _A Course in Arithmetic_, Chapter III, §1, Theorem 1.
-/

public section

open TauCeti ValuativeRel IsLocalRing

namespace Units

variable {p : ℕ} [Fact p.Prime]

open _root_.TauCeti.Units

/-- *The residue sign over $`\mathbb{Q}_p` is the Legendre character.* For a unit {lean}`u` of
$`\mathbb{Z}_p`, the residue sign of {lean}`u`, read in the integer ring of $`\mathbb{Q}_p`, is the
quadratic character of the reduction of {lean}`u` modulo {lean}`p`; for {lean}`u` the image of an
integer $`n`, this is $`\operatorname{legendreSym}(p, n)`. -/
theorem oddResidueSign_map_integerRingEquiv_symm_eq_quadraticChar (u : ℤ_[p]ˣ) :
    oddResidueSign (Units.map ((_root_.Padic.integerRingEquiv p).symm : ℤ_[p] →* 𝒪[ℚ_[p]]) u) =
      (quadraticChar (ZMod p)).toUnitHom
        (Units.map (PadicInt.toZMod (p := p) : ℤ_[p] →* ZMod p) u) := by
  classical
  -- The residue field of `ℚ_[p]` is `𝔽_p`, the residue of `u` going to `u mod p`.
  let E : 𝓀[ℚ_[p]] ≃+* ZMod p :=
    (ResidueField.mapEquiv (_root_.Padic.integerRingEquiv p)).trans PadicInt.residueField
  let : Fintype 𝓀[ℚ_[p]] := Fintype.ofFinite _
  -- The ring isomorphism `E` preserves squares, hence the quadratic character.
  have hχ (x : 𝓀[ℚ_[p]]) : quadraticChar (ZMod p) (E x) = quadraticChar 𝓀[ℚ_[p]] x := by
    have hsq : IsSquare (E x) ↔ IsSquare x :=
      ⟨fun h ↦ by simpa using h.map E.symm, fun h ↦ h.map E⟩
    simp only [quadraticChar_apply, quadraticCharFun, map_eq_zero_iff E E.injective, hsq]
  apply Units.ext
  rw [oddResidueSign_int, MulChar.coe_toUnitHom, Units.coe_map, MonoidHom.coe_ofClass, ← hχ]
  simp [E, PadicInt.toZMod_eq_residueField_comp_residue]

end Units

namespace TauCeti.Padic

variable (p : ℕ) [Fact p.Prime]

variable {p} in
/-- *Serre's formula for the Hilbert symbol over $`\mathbb{Q}_p`, for {lean}`p` odd.* For
$`a = p^{\alpha} u` and $`b = p^{\beta} v` with $`u, v` units of $`\mathbb{Z}_p`,

$`(a, b) = ((-1)^{(p - 1)/2})^{\alpha \beta} \cdot (u / p)^{\beta} \cdot (v / p)^{\alpha}`,

where $`(u / p)` is the quadratic character of the reduction of {lean}`u` modulo {lean}`p`, as a
sign. -/
theorem hilbertSymbol_formula_of_ne_two (hp : p ≠ 2) {a b : ℚ_[p]ˣ} {α β : ℤ} {u v : ℤ_[p]ˣ}
    (ha : (a : ℚ_[p]) = (p : ℚ_[p]) ^ α * u) (hb : (b : ℚ_[p]) = (p : ℚ_[p]) ^ β * v) :
    hilbertSymbol a b = ((-1 : ℤˣ) ^ ((p - 1) / 2)) ^ (α * β) *
      (quadraticChar (ZMod p)).toUnitHom
        (Units.map (PadicInt.toZMod (p := p) : ℤ_[p] →* ZMod p) u) ^ β *
      (quadraticChar (ZMod p)).toUnitHom
        (Units.map (PadicInt.toZMod (p := p) : ℤ_[p] →* ZMod p) v) ^ α := by
  let ι : ℤ_[p]ˣ → 𝒪[ℚ_[p]]ˣ :=
    Units.map ((_root_.Padic.integerRingEquiv p).symm : ℤ_[p] →* 𝒪[ℚ_[p]])
  let π : ℚ_[p]ˣ := padicPrimeUnit p
  have hdecomp {c : ℚ_[p]ˣ} {γ : ℤ} {w : ℤ_[p]ˣ} (hc : (c : ℚ_[p]) = (p : ℚ_[p]) ^ γ * w) :
      c = π ^ γ * Units.map (Subring.subtype 𝒪[ℚ_[p]] : 𝒪[ℚ_[p]] →* ℚ_[p]) (ι w) :=
    Units.ext (by simp [hc, π, ι])
  rw [hdecomp ha, hdecomp hb,
    hilbertSymbol_oddResidue_formula (_root_.Padic.isUnit_two_integerRing hp)
      (isUniformizer_padicPrimeUnit p), Fintype.card_eq_nat_card, _root_.Padic.natCard_residueField,
    Units.oddResidueSign_map_integerRingEquiv_symm_eq_quadraticChar,
    Units.oddResidueSign_map_integerRingEquiv_symm_eq_quadraticChar]

variable {p} in
/-- *Serre's formula over $`\mathbb{Q}_p` for integers, with Legendre symbols.* For an odd prime
{lean}`p`, integers $`m, n` prime to {lean}`p` and natural numbers $`\alpha, \beta`,

$`(p^{\alpha} m, p^{\beta} n) = (-1)^{\alpha \beta (p - 1)/2} \cdot (m / p)^{\beta} \cdot (n / p)^{\alpha}`.
-/
theorem coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast (hp : p ≠ 2) (α β : ℕ) {m n : ℤ}
    (hm : ¬ (p : ℤ) ∣ m) (hn : ¬ (p : ℤ) ∣ n) :
    ((hilbertSymbol
        (Units.mk0 ((p : ℚ_[p]) ^ α * m) (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2
          (Fact.out : p.Prime).ne_zero)) (Int.cast_ne_zero.2 fun h ↦ hm (h ▸ dvd_zero _))))
        (Units.mk0 ((p : ℚ_[p]) ^ β * n) (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2
          (Fact.out : p.Prime).ne_zero)) (Int.cast_ne_zero.2 fun h ↦ hn (h ▸ dvd_zero _)))) :
        ℤˣ) : ℤ) =
      (-1) ^ (α * β * ((p - 1) / 2)) * legendreSym p m ^ β * legendreSym p n ^ α := by
  have hum := PadicInt.isUnit_intCast_iff.2 hm
  have hun := PadicInt.isUnit_intCast_iff.2 hn
  rw [hilbertSymbol_formula_of_ne_two hp (α := α) (β := β) (u := hum.unit) (v := hun.unit)
    (by simp) (by simp)]
  simp only [← Nat.cast_mul, zpow_natCast, ← pow_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, MulChar.coe_toUnitHom, Units.coe_map, MonoidHom.coe_ofClass,
    IsUnit.unit_spec, map_intCast, legendreSym]
  ring

variable {p} in
/-- *The Hilbert symbol of two {lean}`p`-adic units.* For an odd prime {lean}`p` and integers
{lean}`m` and {lean}`n` prime to {lean}`p`, the Hilbert symbol $`(m, n)` over $`\mathbb{Q}_p` is
$`1`. -/
theorem hilbertSymbol_intCast_intCast_eq_one (hp : p ≠ 2) {m n : ℤ} (hm : ¬ (p : ℤ) ∣ m)
    (hn : ¬ (p : ℤ) ∣ n) :
    hilbertSymbol (Units.mk0 (m : ℚ_[p]) (Int.cast_ne_zero.2 fun h ↦ hm (h ▸ dvd_zero _)))
      (Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.2 fun h ↦ hn (h ▸ dvd_zero _))) = 1 := by
  have h := hilbertSymbol_units_map_eq_one (K := ℚ_[p]) (_root_.Padic.isUnit_two_integerRing hp)
    (_root_.Padic.isUnit_intCast_integerRing hm).unit
    (_root_.Padic.isUnit_intCast_integerRing hn).unit
  convert h using 2 <;> ext <;> simp

variable {p} in
/-- *The Hilbert symbol $`(n, p)` over $`\mathbb{Q}_p` is the Legendre symbol $`(n / p)`*, for an
odd prime {lean}`p` and an integer {lean}`n` prime to {lean}`p`: the integral unit {lean}`n` pairs
with the uniformizer {lean}`p` to $`1` exactly when its residue is a square in $`\mathbb{F}_p`. -/
theorem hilbertSymbol_intCast_self_eq_legendreSym (hp : p ≠ 2) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    ((hilbertSymbol (Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.2 fun h ↦ hn (h ▸ dvd_zero _)))
      (padicPrimeUnit p) : ℤˣ) : ℤ) =
      legendreSym p n := by
  have h1 : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast (Fact.out : p.Prime).not_dvd_one
  simpa [padicPrimeUnit_eq_mk0] using
    coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast hp 0 1 hn h1

variable {p} in
/-- *Squares in $`\mathbb{Q}_p` of integers prime to {lean}`p`.* For an odd prime {lean}`p` and an
integer {lean}`n` prime to {lean}`p`, the image of {lean}`n` in $`\mathbb{Q}_p` is a square exactly
when {lean}`n` is a square modulo {lean}`p`, that is $`(n / p) = 1`. -/
theorem isSquare_intCast_iff_legendreSym_eq_one (hp : p ≠ 2) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    IsSquare (n : ℚ_[p]) ↔ legendreSym p n = 1 := by
  have hval := _root_.Padic.toAdd_normalizedValuation_eq_zero_of_coe_eq
    (a := Units.mk0 (n : ℚ_[p]) (Int.cast_ne_zero.2 fun h ↦ hn (h ▸ dvd_zero _)))
    (u := (PadicInt.isUnit_intCast_iff.2 hn).unit) (by simp)
  have h := hilbertSymbol_eq_one_iff_isSquare_of_valuation_zero_of_isUniformizer
    (_root_.Padic.isUnit_two_integerRing hp) hval (isUniformizer_padicPrimeUnit p)
  rw [← Units.val_eq_one, hilbertSymbol_intCast_self_eq_legendreSym hp hn] at h
  rw [h, ← Units.isSquare_coe_iff, Units.val_mk0]

end TauCeti.Padic

namespace Padic

variable (p : ℕ) [Fact p.Prime]

/-- If $`p \equiv 3 (\operatorname{mod}(4))`, then the Hilbert symbol $`(-1, p)` over
$`\mathbb{Q}_p` is $`-1`: the prime {lean}`p` is not a sum of two squares in $`\mathbb{Q}_p`. -/
theorem hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three (hp : p % 4 = 3) :
    hilbertSymbol (-1 : ℚ_[p]ˣ) (TauCeti.padicPrimeUnit p) = -1 := by
  have h2 := isUnit_two_integerRing (p := p) (by omega)
  have hu : (normalizedValuation ℚ_[p] (-1 : ℚ_[p]ˣ)).toAdd = 0 := by
    rw [toAdd_normalizedValuation_eq_valuation]
    simpa [padicValInt] using valuation_intCast (p := p) (-1)
  rcases Int.units_eq_one_or (hilbertSymbol (-1 : ℚ_[p]ˣ) _) with h | h
  · have hsq := (hilbertSymbol_eq_one_iff_isSquare_of_valuation_zero_of_isUniformizer h2 hu
      (TauCeti.isUniformizer_padicPrimeUnit p)).mp h
    exact absurd (Units.isSquare_coe_iff.mpr hsq)
      (by simpa using not_isSquare_neg_one_of_mod_four_ne_one p (by omega))
  · exact h

end Padic
