/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Index
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruence subgroup indices over local rings

Let $`A` be a commutative local ring with residue field of size $`q`. Counting unimodular rows and
units of $`A / I` gives the following indices for $`I \ne A` and finite $`A / I`.

* $`q^2 \cdot [\operatorname{GL}_2(A) : K_1(I)] = \#(A / I)^2 \cdot (q^2 - 1)`,
* $`q \cdot [\operatorname{GL}_2(A) : K_0(I)] = \#(A / I) \cdot (q + 1)`, and
* $`q \cdot [K_0(I) : K_1(I)] = \#(A / I) \cdot (q - 1)`.

For a discrete valuation ring with finite residue field and $`e \ge 1`, where
$`\#(A / \mathfrak{p}^e) = q^e`, these read
$`[\operatorname{GL}_2(A) : K_0(\mathfrak{p}^e)] = q^{e-1} (q + 1)`,
$`[\operatorname{GL}_2(A) : K_1(\mathfrak{p}^e)] = q^{2e-2} (q^2 - 1)` and
$`[K_0(\mathfrak{p}^e) : K_1(\mathfrak{p}^e)] = q^{e-1} (q - 1)`.

The projective line of $`A / I` is not the projective line of a field with $`\#(A / I)` elements:
$`\mathbb{P}^1(\mathbb{Z}/4)` has six points, the four $`(1 : t)` together with $`(0 : 1)` and
$`(2 : 1)`, and the formula for $`K_0` gives $`[\operatorname{GL}_2(\mathbb{Z}_2) : K_0(4)] = 6`,
not five.

## Main results

* {forward}`TauCeti.GL2K1.card_residueField_sq_mul_index`,
  {forward}`TauCeti.GL2K0.card_residueField_mul_index`,
  {forward}`TauCeti.GL2K1.card_residueField_mul_relIndex`: the three indices over a local ring.
* {forward}`TauCeti.GL2K0.index_maximalIdeal_pow`, {forward}`TauCeti.GL2K1.index_maximalIdeal_pow`,
  {forward}`TauCeti.GL2K1.relIndex_maximalIdeal_pow`: the indices at $`\mathfrak{p}^e` over a
  discrete valuation ring.

## References

* J. Voight, _Quaternion Algebras_, GTM 288, Lemma 26.4.1 and 26.4.3 (pp. 438–440), for the
  projective line of a commutative ring and
  $`\#\mathbb{P}^1(O_v / \mathfrak{p}_v^e) = q_v^e + q_v^{e-1}`.
-/

public section

namespace TauCeti

variable {A : Type*} [CommRing A] (I : Ideal A)

/-! ### The indices over a local ring with finite quotient -/

section IsLocalRing

variable [IsLocalRing A]

open _root_.IsLocalRing

variable [Finite (A ⧸ I)] {I}

/-- *The index of $`K_1(I)`* over a local ring with finite quotient $`A / I \ne 0`:
$`q^2 \cdot [\operatorname{GL}_2(A) : K_1(I)] = \#(A / I)^2 \cdot (q^2 - 1)`, where $`q` is the size
of the residue field. -/
theorem GL2K1.card_residueField_sq_mul_index (hI : I ≠ ⊤) :
    Nat.card (ResidueField A) ^ 2 * (GL2K1 I).index =
      Nat.card (A ⧸ I) ^ 2 * (Nat.card (ResidueField A) ^ 2 - 1) := by
  have := isLocalRing_quotient hI
  have hq := card_residueField_of_surjective (Ideal.Quotient.mk_surjective (I := I))
  rw [GL2K1.index_eq_card I, ← hq]
  exact TauCeti.IsLocalRing.card_residueField_pow_mul_card_isUnimodular (A ⧸ I) (Fin 2)

/-- *The index of $`K_1(I)` in $`K_0(I)`* over a local ring with finite quotient $`A / I \ne 0`:
$`q \cdot [K_0(I) : K_1(I)] = \#(A / I) \cdot (q - 1)`, the number of units of $`A / I` multiplied
by $`q`. -/
theorem GL2K1.card_residueField_mul_relIndex (hI : I ≠ ⊤) :
    Nat.card (ResidueField A) * (GL2K1 I).relIndex (GL2K0 I) =
      Nat.card (A ⧸ I) * (Nat.card (ResidueField A) - 1) := by
  have := isLocalRing_quotient hI
  have hq := card_residueField_of_surjective (Ideal.Quotient.mk_surjective (I := I))
  rw [GL2K1.relIndex_GL2K0_eq_card_units, ← hq]
  exact TauCeti.IsLocalRing.card_residueField_mul_card_units (A ⧸ I)

/-- *The index of $`K_0(I)`* over a local ring with finite quotient $`A / I \ne 0`:
$`q \cdot [\operatorname{GL}_2(A) : K_0(I)] = \#(A / I) \cdot (q + 1)`, where $`q` is the size of
the residue field. -/
theorem GL2K0.card_residueField_mul_index (hI : I ≠ ⊤) :
    Nat.card (ResidueField A) * (GL2K0 I).index =
      Nat.card (A ⧸ I) * (Nat.card (ResidueField A) + 1) := by
  have := isLocalRing_quotient hI
  have hq := card_residueField_of_surjective (Ideal.Quotient.mk_surjective (I := I))
  have : Finite (ResidueField (A ⧸ I)) := Finite.of_surjective _ residue_surjective
  have hq2 : 2 ≤ Nat.card (ResidueField A) := hq ▸ Finite.one_lt_card
  have hR : 0 < Nat.card (A ⧸ I) := Nat.card_pos
  have h1 := GL2K1.card_residueField_sq_mul_index hI
  have h2 := GL2K1.card_residueField_mul_relIndex hI
  rw [← Subgroup.relIndex_mul_index (GL2K1.le_GL2K0 I)] at h1
  set q := Nat.card (ResidueField A)
  -- Multiply the claim by `#(A ⧸ I) · (q - 1) = q · [K₀(I) : K₁(I)]` and compare with `h1`.
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hR (by omega) : 0 < Nat.card (A ⧸ I) * (q - 1)) ?_
  have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by simpa using Nat.sq_sub_sq q 1
  calc q * (GL2K0 I).index * (Nat.card (A ⧸ I) * (q - 1))
      = q ^ 2 * ((GL2K1 I).relIndex (GL2K0 I) * (GL2K0 I).index) := by rw [← h2]; ring
    _ = Nat.card (A ⧸ I) * (q + 1) * (Nat.card (A ⧸ I) * (q - 1)) := by rw [h1, hsq]; ring

end IsLocalRing

/-! ### The levels $`K_0(\mathfrak{p}^e)` and $`K_1(\mathfrak{p}^e)` of a discrete valuation ring -/

section IsDiscreteValuationRing

open _root_.IsLocalRing

variable [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] {e : ℕ}

/-- Cancelling $`q > 0` from $`q \cdot x = q^e \cdot c` with $`e \ge 1`: the step shared by the
three indices at $`\mathfrak{p}^e`, where $`\#(A / \mathfrak{p}^e) = q^e`. -/
private theorem eq_pow_sub_one_mul_of_mul_eq {q x c : ℕ} (hq : 0 < q) (he : e ≠ 0)
    (h : q * x = q ^ e * c) : x = q ^ (e - 1) * c := by
  refine Nat.eq_of_mul_eq_mul_left hq ?_
  rw [h, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)]

/-- *$`[\operatorname{GL}_2(A) : K_0(\mathfrak{p}^e)] = q^{e-1} (q + 1)`* for a discrete valuation
ring with finite residue field of size $`q` and $`e \ge 1`. -/
theorem GL2K0.index_maximalIdeal_pow (he : e ≠ 0) :
    (GL2K0 (maximalIdeal A ^ e)).index =
      Nat.card (ResidueField A) ^ (e - 1) * (Nat.card (ResidueField A) + 1) := by
  have h := GL2K0.card_residueField_mul_index (IsLocalRing.maximalIdeal_pow_ne_top (R := A) he)
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow] at h
  exact eq_pow_sub_one_mul_of_mul_eq Nat.card_pos he h

/-- *$`[\operatorname{GL}_2(A) : K_1(\mathfrak{p}^e)] = q^{2e-2} (q^2 - 1)`* for a discrete
valuation ring with finite residue field of size $`q` and $`e \ge 1`. -/
theorem GL2K1.index_maximalIdeal_pow (he : e ≠ 0) :
    (GL2K1 (maximalIdeal A ^ e)).index =
      Nat.card (ResidueField A) ^ (2 * e - 2) * (Nat.card (ResidueField A) ^ 2 - 1) := by
  have h := GL2K1.card_residueField_sq_mul_index (IsLocalRing.maximalIdeal_pow_ne_top (R := A) he)
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow, ← pow_mul, mul_comm e,
    pow_mul] at h
  rw [show 2 * e - 2 = 2 * (e - 1) by omega, pow_mul]
  exact eq_pow_sub_one_mul_of_mul_eq (pow_pos Nat.card_pos 2) he h

/-- *$`[K_0(\mathfrak{p}^e) : K_1(\mathfrak{p}^e)] = q^{e-1} (q - 1)`*, the number of units of
$`A / \mathfrak{p}^e`, for a discrete valuation ring with finite residue field of size $`q` and
$`e \ge 1`. -/
theorem GL2K1.relIndex_maximalIdeal_pow (he : e ≠ 0) :
    (GL2K1 (maximalIdeal A ^ e)).relIndex (GL2K0 (maximalIdeal A ^ e)) =
      Nat.card (ResidueField A) ^ (e - 1) * (Nat.card (ResidueField A) - 1) := by
  have h := GL2K1.card_residueField_mul_relIndex (IsLocalRing.maximalIdeal_pow_ne_top (R := A) he)
  rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow] at h
  exact eq_pow_sub_one_mul_of_mul_eq Nat.card_pos he h

end IsDiscreteValuationRing

end TauCeti
