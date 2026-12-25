/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import TauCeti.NumberTheory.AddCharacter.FiniteField
public import TauCeti.NumberTheory.KloostermanSum.Basic
public import TauCeti.NumberTheory.LucasSequence.Basic
import TauCeti.NumberTheory.KloostermanSum.Moment
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric-power moments of Kloosterman sums

Let $`F` be a finite field with $`q` elements and $`\psi` an additive character of $`F`. For
$`a \in F^x` write
$`\operatorname{Kl}_2(a) = K(1, \psi; 1, a) = \sum_{x \in F^\times} \psi(x + a x^{-1})` for the
Kloosterman sum. Its negative is the trace $`\alpha + \beta` of the geometric Frobenius at $`a` on
the rank-two Kloosterman sheaf, whose determinant is $`\alpha \beta = q`, and the trace of Frobenius
on the $`k`-th symmetric power is
$`h_k(\alpha + \beta, \alpha \beta) = \sum_{i \le k} \alpha^i \beta^{k - i}`. In Tau Ceti
$`h_k(t, d)` is the Lucas sequence {name}`TauCeti.lucasU` applied to $`t`, $`d` and $`k + 1`, which
is the trace of $`\operatorname{Sym}^k f` for an endomorphism $`f` of a free module of rank two with
trace $`t` and determinant $`d`
({name (scope := "TauCeti.LinearAlgebra.SymmetricPower.Trace")}`LinearMap.trace_symmetricPower_map_eq_lucasU`).
The $`k`-th symmetric-power moment is

  $`m_k(\psi) = \sum_{a \in F^x} h_k(-\operatorname{Kl}_2(a), q)`.

Over $`F = \mathbb{F}_{p^m}` with its canonical character {name}`TauCeti.FiniteField.stdAddChar`
these are the moments $`m_2^k(p^m)` of Fresán, Sabbah and Yu, whose generating series in $`m` is the
reciprocal characteristic polynomial of Frobenius on the cohomology of
$`\operatorname{Sym}^k \operatorname{Kl}_2`.

Replacing $`\psi` by $`\psi(c \cdot)` for $`c \in F^x` replaces $`\operatorname{Kl}_2(a)` by
$`\operatorname{Kl}_2(c^2 a)`, and the sum over $`a \in F^x` is unchanged. For characters with
values in an {name}`RCLike` field every nontrivial character of $`F` is such a shift of any other,
so there the moments depend on $`\psi` only through its triviality. Likewise a field isomorphism
carrying $`\psi` to $`\psi'` preserves the moments, and a ring homomorphism of the coefficients
commutes with them, so over $`\mathbb{C}` the moments are real. Both laws come from the
corresponding laws for the rank-two hyper-Kloosterman sums, which agree with $`\operatorname{Kl}_2`
at unit parameters.

The first three moments are explicit. As $`h_0 = 1` the zeroth moment is $`\# F^\times = q - 1`. For
$`\psi \ne 1`, $`h_1(t, q) = t` and $`\sum_{a \in F^x} \operatorname{Kl}_2(a) = 1` give the first
moment $`-1`, and $`h_2(t, q) = t^2 - q` together with
$`\sum_{a \in F^x} \operatorname{Kl}_2(a)^2 = q (q - 1) - 1` give the second moment $`-1`. These are
the identities $`Z_1(p; T) = Z_2(p; T) = 1 - T` of \[FSY, §1.1\].

## Main definitions

* {forward_lean (ns := TauCeti)}`symPowerKloostermanMoment ψ k`: the $`k`-th symmetric-power moment
  $`\sum_{a \in F^\times} h_k(-K(1, \psi; 1, a), q)`.
* {forward}`TauCeti.symPowerKloostermanMomentAt` applied to $`p`, $`k` and $`m`: the $`k`-th
  symmetric-power moment over $`\mathbb{F}_{p^m}` with its canonical additive character.

## Main results

* {forward}`TauCeti.symPowerKloostermanMoment_eq_sum_hyperKloosterman`: the moment through the
  rank-two hyper-Kloosterman sums.
* {forward}`TauCeti.symPowerKloostermanMoment_mulShift`: the moments of $`\psi` and of
  $`\psi(c \cdot)` agree for $`c \in F^x`.
* {forward}`TauCeti.symPowerKloostermanMoment_eq_of_ne_one`: two nontrivial characters with values
  in an {name}`RCLike` field have the same moments.
* {forward}`TauCeti.symPowerKloostermanMoment_ringEquiv`: a field isomorphism preserves the moments.
* {forward}`TauCeti.map_symPowerKloostermanMoment`: a ring homomorphism of the coefficients commutes
  with the moments; {forward}`TauCeti.star_symPowerKloostermanMoment`: complex moments are real.
* {forward}`TauCeti.symPowerKloostermanMoment_zero`,
  {forward}`TauCeti.symPowerKloostermanMoment_one`,
  {forward}`TauCeti.symPowerKloostermanMoment_two`: the moments $`q - 1`, $`-1` and $`-1` for
  $`k = 0, 1, 2`, the last two for $`\psi \ne 1`.
* {forward}`TauCeti.symPowerKloostermanMomentAt_zero`,
  {forward}`TauCeti.symPowerKloostermanMomentAt_one`,
  {forward}`TauCeti.symPowerKloostermanMomentAt_two`: the extension moments $`p^m - 1`, $`-1` and
  $`-1`. The zeroth evaluation requires $`m \ne 0`; the first and second hold for every $`m` because
  the canonical character is nontrivial ({name}`TauCeti.FiniteField.stdAddChar_ne_one`).

## References

* \[FSY\] J. Fresán, C. Sabbah and J.-D. Yu, _Hodge theory of Kloosterman connections_, Duke Math.
  J. 171 (2022), 1649–1747, §1.1: the symmetric-power moments and their generating series.
* N. M. Katz, _Gauss sums, Kloosterman sums, and monodromy groups_, Annals of Mathematics Studies
  116, Princeton University Press, 1988: the Kloosterman sheaf and its Frobenius traces.
-/

public section

open Finset

namespace TauCeti

variable {F R : Type*} [Field F] [Finite F] [CommRing R]

/-- The {lean}`k`-th *symmetric-power moment* of the Kloosterman sums of an additive character
{lean}`ψ` of a finite field {lean}`F` with $`q` elements:
$`\sum_{a \in F^\times} h_k(-K(1, \psi; 1, a), q)`, where
$`h_k(t, d) = \operatorname{lucasU}(t, d, k + 1)` is the trace on $`\operatorname{Sym}^k` of a
rank-two endomorphism with trace $`t` and determinant $`d`. For the canonical character of
$`\mathbb{F}_{p^m}` it is the moment $`m_2^k(p^m)` of Fresán, Sabbah and Yu. -/
noncomputable def symPowerKloostermanMoment (ψ : AddChar F R) (k : ℕ) : R := by
  classical
  letI := Fintype.ofFinite F
  exact ∑ a : Fˣ, lucasU (-kloostermanSum 1 ψ 1 a) (Nat.card F) (k + 1)

/-- The defining sum of {name}`symPowerKloostermanMoment`, for any {name}`Fintype` instance on
$`F^x`. -/
theorem symPowerKloostermanMoment_def [Fintype Fˣ] (ψ : AddChar F R) (k : ℕ) :
    symPowerKloostermanMoment ψ k =
      ∑ a : Fˣ, lucasU (-kloostermanSum 1 ψ 1 a) (Nat.card F) (k + 1) := by
  unfold symPowerKloostermanMoment
  congr!

/-- The moment through the rank-two hyper-Kloosterman sums: at a unit $`a`, $`K(1, \psi; 1, a)` is
the hyper-Kloosterman sum $`\operatorname{Kl}_2(\psi; a)`. -/
theorem symPowerKloostermanMoment_eq_sum_hyperKloosterman [Fintype Fˣ] (ψ : AddChar F R) (k : ℕ) :
    symPowerKloostermanMoment ψ k =
      ∑ a : Fˣ, lucasU (-hyperKloosterman F 2 ψ a) (Nat.card F) (k + 1) := by
  rw [symPowerKloostermanMoment_def]
  refine sum_congr rfl fun a _ ↦ ?_
  have h := kloostermanSum_one_eq_hyperKloosterman ψ 1 a
  rw [Units.val_one, one_mul] at h
  rw [h]

/-- *Scaling the character.* Replacing {lean}`ψ` by $`\psi(c \cdot)` for a unit {lean}`c` replaces
$`K(1, \psi; 1, a)` by $`K(1, \psi; 1, c^2 a)`, so the moments are unchanged. -/
@[simp]
theorem symPowerKloostermanMoment_mulShift (ψ : AddChar F R) (c : Fˣ) (k : ℕ) :
    symPowerKloostermanMoment (ψ.mulShift c) k = symPowerKloostermanMoment ψ k := by
  classical
  have := Fintype.ofFinite F
  simp only [symPowerKloostermanMoment_eq_sum_hyperKloosterman, hyperKloosterman_mulShift]
  exact Fintype.sum_equiv (Equiv.mulLeft (c ^ 2)) _ _ fun a ↦ by simp

/-- *Independence of the character.* Two nontrivial additive characters of a finite field with
values in an {name}`RCLike` field have the same symmetric-power moments. -/
theorem symPowerKloostermanMoment_eq_of_ne_one {K : Type*} [RCLike K] {ψ ψ' : AddChar F K}
    (hψ : ψ ≠ 1) (hψ' : ψ' ≠ 1) (k : ℕ) :
    symPowerKloostermanMoment ψ' k = symPowerKloostermanMoment ψ k := by
  obtain ⟨c, rfl, -⟩ := (AddChar.IsPrimitive.of_ne_one hψ).existsUnique_mulShift_eq ψ'
  have hc : c ≠ 0 := by
    rintro rfl
    exact hψ' (AddChar.mulShift_zero ψ)
  exact symPowerKloostermanMoment_mulShift ψ (Units.mk0 c hc) k

/-- *Transport along a field isomorphism.* For an isomorphism {lean}`e : F ≃+* F'` of finite fields
and a character {lean}`ψ` of {lean}`F'`, the moments of $`\psi \circ e` are those of {lean}`ψ`. -/
theorem symPowerKloostermanMoment_ringEquiv {F' : Type*} [Field F'] [Finite F'] (e : F ≃+* F')
    (ψ : AddChar F' R) (k : ℕ) :
    symPowerKloostermanMoment (ψ.compAddMonoidHom e.toAddMonoidHom) k =
      symPowerKloostermanMoment ψ k := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite F'
  have he (a : Fˣ) : Units.map (e : F →* F') a = Units.mapEquiv e.toMulEquiv a :=
    Units.ext (by simp)
  simp only [symPowerKloostermanMoment_eq_sum_hyperKloosterman, ← hyperKloosterman_ringEquiv, he,
    Nat.card_congr e.toEquiv]
  exact Fintype.sum_equiv (Units.mapEquiv e.toMulEquiv) _ _ fun a ↦ rfl

/-- A ring homomorphism {lean}`f` of the coefficients carries the moments of {lean}`ψ` to those of
$`f \circ \psi`. -/
theorem map_symPowerKloostermanMoment {R' : Type*} [CommRing R'] (f : R →+* R') (ψ : AddChar F R)
    (k : ℕ) :
    f (symPowerKloostermanMoment ψ k) =
      symPowerKloostermanMoment (f.toMonoidHom.compAddChar ψ) k := by
  classical
  have := Fintype.ofFinite F
  simp only [symPowerKloostermanMoment_eq_sum_hyperKloosterman, map_sum, map_lucasU, map_neg,
    map_natCast, hyperKloosterman_ringHomComp]

/-- The symmetric-power moments of a complex additive character are real. -/
@[simp]
theorem star_symPowerKloostermanMoment (ψ : AddChar F ℂ) (k : ℕ) :
    star (symPowerKloostermanMoment ψ k) = symPowerKloostermanMoment ψ k := by
  classical
  have := Fintype.ofFinite F
  simp only [symPowerKloostermanMoment_def, star_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← starRingEnd_apply, map_lucasU, map_neg, map_natCast, starRingEnd_apply,
    star_kloostermanSum_one]

/-- *The zeroth moment.* As $`h_0 = 1`, the zeroth moment counts the units: it is $`q - 1`. -/
@[simp]
theorem symPowerKloostermanMoment_zero (ψ : AddChar F R) :
    symPowerKloostermanMoment ψ 0 = Nat.card Fˣ := by
  classical
  have := Fintype.ofFinite F
  simp [symPowerKloostermanMoment_def, Nat.card_eq_fintype_card]

/-- *The first moment.* For a nontrivial {lean}`ψ` with values in a domain, $`h_1(t, q) = t` and
$`\sum_{a \in F^\times} K(1, \psi; 1, a) = 1`, so the first moment is $`-1`. -/
theorem symPowerKloostermanMoment_one [IsDomain R] {ψ : AddChar F R} (hψ : ψ ≠ 1) :
    symPowerKloostermanMoment ψ 1 = -1 := by
  classical
  have := Fintype.ofFinite F
  simp [symPowerKloostermanMoment_def, sum_neg_distrib, sum_kloostermanSum_one_units hψ one_ne_zero]

/-- *The second moment.* For a nontrivial {lean}`ψ` with values in a domain, $`h_2(t, q) = t^2 - q`
and $`\sum_{a \in F^\times} K(1, \psi; 1, a)^2 = q (q - 1) - 1`, so the second moment is $`-1`. -/
theorem symPowerKloostermanMoment_two [IsDomain R] {ψ : AddChar F R} (hψ : ψ ≠ 1) :
    symPowerKloostermanMoment ψ 2 = -1 := by
  classical
  have := Fintype.ofFinite F
  have h := sum_sq_kloostermanSum_one_units hψ 1
  rw [Units.val_one] at h
  rw [symPowerKloostermanMoment_def]
  simp only [Nat.reduceAdd, lucasU_three, neg_sq, sum_sub_distrib, h, sum_const, card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]
  ring

variable (p : ℕ) [Fact p.Prime]

/-- The {lean}`k`-th symmetric-power Kloosterman moment over $`\mathbb{F}_{p^m}`, using its
canonical additive character. At $`m = 0` this uses Mathlib's {lean}`GaloisField p 0`; only positive
extension degrees enter the generating series. -/
noncomputable def symPowerKloostermanMomentAt (k m : ℕ) : ℂ :=
  symPowerKloostermanMoment (FiniteField.stdAddChar (GaloisField p m)) k

/-- The extension moment is the moment of the existing canonical character of the Galois
field, with no additional choice of additive character. -/
theorem symPowerKloostermanMomentAt_def (k m : ℕ) :
    symPowerKloostermanMomentAt p k m =
      symPowerKloostermanMoment (FiniteField.stdAddChar (GaloisField p m)) k := (rfl)

/-- The zeroth symmetric-power moment counts the nonzero elements of $`\mathbb{F}_{p^m}`. -/
theorem symPowerKloostermanMomentAt_zero {m : ℕ} (hm : m ≠ 0) :
    symPowerKloostermanMomentAt p 0 m = (p : ℂ) ^ m - 1 := by
  rw [symPowerKloostermanMomentAt_def, symPowerKloostermanMoment_zero, Nat.card_units,
    GaloisField.card p m hm]
  simp [Nat.cast_sub (Nat.one_le_pow m p (Fact.out : p.Prime).pos)]

/-- The first symmetric-power moment is $`-1` in every extension. -/
@[simp]
theorem symPowerKloostermanMomentAt_one (m : ℕ) :
    symPowerKloostermanMomentAt p 1 m = -1 := by
  rw [symPowerKloostermanMomentAt_def]
  exact symPowerKloostermanMoment_one (FiniteField.stdAddChar_ne_one _)

/-- The second symmetric-power moment is $`-1` in every extension. -/
@[simp]
theorem symPowerKloostermanMomentAt_two (m : ℕ) :
    symPowerKloostermanMomentAt p 2 m = -1 := by
  rw [symPowerKloostermanMomentAt_def]
  exact symPowerKloostermanMoment_two (FiniteField.stdAddChar_ne_one _)

end TauCeti
