/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `IsLocalRing.ResidueField` occurs in the statements below.
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
-- Non-public: `TauCeti.quotientEquivResidueField` identifies `R ⧸ 𝔪` with the residue field.
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
-- `Module.IsUnimodular` occurs in the statements below; the coordinate criterion
-- `TauCeti.Module.isUnimodular_iff_exists_isUnit` is what the count runs on.
public import TauCeti.LinearAlgebra.Unimodular
-- `Nat.card` occurs in the statements below.
public import Mathlib.SetTheory.Cardinal.Finite
-- Non-public: the count `#R = #(R ⧸ 𝔪) · #𝔪` is used only inside the proofs.
import Mathlib.LinearAlgebra.Quotient.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting units and unimodular vectors over a finite local ring

Let $`R` be a finite commutative local ring with maximal ideal $`\mathfrak{m}` and residue field of
size $`q`. The maximal ideal is the set of nonunits, and it has index $`q` in $`R`, so
$`\#R = q \cdot \#\mathfrak{m}`. Two counts follow by taking complements:

* the units are the complement of $`\mathfrak{m}`, so $`q \cdot \#R^{\times} = \#R \cdot (q - 1)`;
* a vector $`v : \iota \to R` with finitely many coordinates is unimodular exactly when one of its
  coordinates is a unit ({name}`TauCeti.Module.isUnimodular_iff_exists_isUnit`), so the
  non-unimodular vectors are those of $`\mathfrak{m}^{\iota}`, and with $`n = \#\iota`,
  $`q^n \cdot \#\{\text{unimodular } v\} = \#R^n \cdot (q^n - 1)`.

Both are stated multiplied out, so that they hold in $`\mathbb{N}` without division. For
$`R = \mathbb{Z}/4` and $`n = 2` the second gives $`4 \cdot 12 = 16 \cdot 3`: there are twelve
unimodular rows in $`(\mathbb{Z}/4)^2`, the pairs not both even. These are the counts behind the
indices of the congruence levels $`K_0(I)` and $`K_1(I)` of $`\operatorname{GL}_2` over a local
ring, whose right cosets are parametrized by unimodular rows.

## Main results

* {forward}`TauCeti.IsLocalRing.card_eq_card_maximalIdeal_mul_card_residueField`:
  $`\#R = \#\mathfrak{m} \cdot q`, for any local ring.
* {forward}`TauCeti.IsLocalRing.one_lt_card_residueField`: the residue field of a finite local ring
  has at least two elements.
* {forward}`TauCeti.IsLocalRing.card_residueField_mul_card_units`:
  $`q \cdot \#R^{\times} = \#R \cdot (q - 1)`.
* {forward}`TauCeti.IsLocalRing.card_not_isUnimodular` and
  {forward}`TauCeti.IsLocalRing.card_isUnimodular`: there are $`\#\mathfrak{m}^n` non-unimodular and
  $`\#R^n - \#\mathfrak{m}^n` unimodular vectors $`v : \iota \to R`, for $`n = \#\iota`.
* {forward}`TauCeti.IsLocalRing.card_residueField_pow_mul_card_isUnimodular`:
  $`q^n \cdot \#\{v : \iota \to R \mid v \text{ unimodular}\} = \#R^n \cdot (q^n - 1)` for
  $`n = \#\iota`.

## References

* J. Voight, _Quaternion Algebras_, GTM 288, 26.4.3, for the count of the projective line over
  $`O_v / \mathfrak{p}_v^e` that these counts recover.
-/

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The arithmetic shared by the two counts: if a finite set of size $`r = q \cdot m` splits into a
part of size {lean}`u` and a part of size {lean}`m`, then $`q \cdot u = r \cdot (q - 1)`. -/
private theorem mul_eq_of_add_eq {q u m r : ℕ} (hr : r = m * q) (h : u + m = r) :
    q * u = r * (q - 1) := by
  have h' : q * u + r = q * r := by rw [hr, mul_comm m q, ← mul_add, h, hr, mul_comm m q]
  rw [Nat.mul_sub_one, mul_comm r q]
  omega

variable (R) in
/-- The maximal ideal has index $`q` in {lean}`R`: $`\#R = \#\mathfrak{m} \cdot q`, as
$`R / \mathfrak{m}` is the residue field ({name}`TauCeti.quotientEquivResidueField`). -/
theorem card_eq_card_maximalIdeal_mul_card_residueField :
    Nat.card R = Nat.card (maximalIdeal R) * Nat.card (ResidueField R) := by
  rw [Submodule.card_eq_card_quotient_mul_card (maximalIdeal R),
    Nat.card_congr (quotientEquivResidueField (maximalIdeal.isMaximal R)).toEquiv]

variable (R) in
/-- *The non-unimodular vectors over a local ring*: a vector with finitely many coordinates fails to
be unimodular exactly when all of its coordinates lie in $`\mathfrak{m}`, so with $`n = \#\iota`
there are $`\#\mathfrak{m}^n` of them. -/
theorem card_not_isUnimodular (ι : Type*) [Fintype ι] :
    Nat.card {v : ι → R // ¬Module.IsUnimodular R v} =
      Nat.card (maximalIdeal R) ^ Fintype.card ι := by
  have hcompl (v : ι → R) : ¬Module.IsUnimodular R v ↔ ∀ i, v i ∈ maximalIdeal R := by
    simp [TauCeti.Module.isUnimodular_iff_exists_isUnit, mem_maximalIdeal, mem_nonunits_iff]
  rw [Nat.card_congr ((Equiv.subtypeEquivRight hcompl).trans Equiv.subtypePiEquivPi),
    Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]

variable (R) [Finite R]

/-- The residue field of a finite local ring has at least two elements. -/
theorem one_lt_card_residueField : 1 < Nat.card (ResidueField R) :=
  have : Finite (ResidueField R) := .of_surjective _ residue_surjective
  Finite.one_lt_card

/-- *The units of a finite local ring*: $`q \cdot \#R^{\times} = \#R \cdot (q - 1)`, where $`q` is
the size of the residue field. The units are the complement of the maximal ideal, which has index
$`q`. -/
theorem card_residueField_mul_card_units :
    Nat.card (ResidueField R) * Nat.card Rˣ =
      Nat.card R * (Nat.card (ResidueField R) - 1) := by
  refine mul_eq_of_add_eq (m := Nat.card (maximalIdeal R))
    (card_eq_card_maximalIdeal_mul_card_residueField R) ?_
  classical
  rw [Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ notMem_maximalIdeal.symm)), add_comm, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl fun x : R ↦ x ∈ maximalIdeal R)]

variable (ι : Type*) [Fintype ι]

/-- The unimodular vectors and the vectors of $`\mathfrak{m}^{\iota}` split $`R^{\iota}`. -/
private theorem card_isUnimodular_add :
    Nat.card {v : ι → R // Module.IsUnimodular R v} +
        Nat.card (maximalIdeal R) ^ Fintype.card ι = Nat.card R ^ Fintype.card ι := by
  classical
  rw [← card_not_isUnimodular, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl fun v : ι → R ↦ Module.IsUnimodular R v), Nat.card_fun,
    Nat.card_eq_fintype_card (α := ι)]

/-- Over a finite local ring, the unimodular vectors are the complement of $`\mathfrak{m}^{\iota}`:
with $`n = \#\iota` there are $`\#R^n - \#\mathfrak{m}^n` of them. -/
theorem card_isUnimodular :
    Nat.card {v : ι → R // Module.IsUnimodular R v} =
      Nat.card R ^ Fintype.card ι - Nat.card (maximalIdeal R) ^ Fintype.card ι :=
  Nat.eq_sub_of_add_eq (card_isUnimodular_add R ι)

/-- *The unimodular vectors over a finite local ring*: for a finite index type {lean}`ι` with $`n`
elements, $`q^n \cdot \#\{v : \iota \to R \mid v \text{ unimodular}\} = \#R^n \cdot (q^n - 1)`,
where $`q` is the size of the residue field. A vector is unimodular exactly when it does not lie in
$`\mathfrak{m}^{\iota}`, and $`\#R = q \cdot \#\mathfrak{m}`. -/
theorem card_residueField_pow_mul_card_isUnimodular :
    Nat.card (ResidueField R) ^ Fintype.card ι * Nat.card {v : ι → R // Module.IsUnimodular R v} =
      Nat.card R ^ Fintype.card ι * (Nat.card (ResidueField R) ^ Fintype.card ι - 1) :=
  mul_eq_of_add_eq (by rw [card_eq_card_maximalIdeal_mul_card_residueField R, mul_pow])
    (card_isUnimodular_add R ι)

end TauCeti.IsLocalRing
