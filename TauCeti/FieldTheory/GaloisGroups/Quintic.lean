/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisGroups.Label
public import TauCeti.FieldTheory.GaloisGroups.Resolvent.Quintic.Basic

import TauCeti.FieldTheory.GaloisGroups.Resolvent.Quintic.Solvable
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Order
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Solvable
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Order
import TauCeti.FieldTheory.Galois.PrimeDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois group of a quintic

An irreducible separable quintic over a field carries exactly one of the five transitive-group
labels $`5T_1`, …, $`5T_5`. For a monic such quintic, two data constrain the label. Away from
characteristic $`2` the discriminant reads its parity: it is a square exactly for the even labels
$`5T_1`, $`5T_2` and $`5T_4`. Dummit's $`F_{20}` resolvent sextic gives an unconditional implication
from solvability to having a root in the base field; when its specialization is separable, the
converse holds as well, so a root is then equivalent to one of the labels $`5T_1`, $`5T_2` and
$`5T_3`.

For monic quintics, the two data together separate $`5T_3`, $`5T_4` and $`5T_5` from each other and
from the rest, and this file proves those three identifications, together with a fourth branch
concluding $`5T_1` or $`5T_2`:

```table
| discriminant | resolvent sextic | label |
|---|---|---|
| not a square | no root in the base field | $`5T_5` |
| a square | no root in the base field | $`5T_4` |
| not a square | a root in the base field | $`5T_3` |
| a square | a root in the base field | $`5T_1` *or* $`5T_2` |
```

The fourth row concludes only that the label is $`5T_1` or $`5T_2`.
An independent criterion identifies $`5T_1` when the root field has a nonidentity automorphism.

The first two rows need no hypothesis on the resolvent sextic, because they use only the
unconditional direction of the resolvent criterion, that a solvable Galois group produces a root.
The last two rows read a root of the sextic as a containment, which is sound only when the
specialized sextic is separable; separability of $`f` does not imply it, since specialization can
make the values of two distinct orbit elements collide.

The two characterizations behind the table,
{forward}`TauCeti.HasGaloisLabel.isSquare_discr_iff_five` and
{forward}`TauCeti.HasGaloisLabel.exists_isRoot_specialize_quinticF20Spec_iff`, are equivalences when
the specialized resolvent is separable, so under that additional hypothesis they also supply the
converse of each row.

## Main results

* {forward}`TauCeti.existsUnique_hasGaloisLabel_five`: an irreducible separable quintic carries
  exactly one label, and {forward}`TauCeti.hasGaloisLabel_five_iff_natCard_gal`: the order of its
  Galois group recognizes that label.
* {forward}`TauCeti.hasGaloisLabel_five_four_of_surjective_galActionHom`: a quintic whose Galois
  group acts on its roots by every permutation has the label $`5T_5`.
* {forward}`TauCeti.HasGaloisLabel.isSolvable_iff_five`: the Galois group of a quintic is solvable
  exactly for the labels $`5T_1`, $`5T_2` and $`5T_3`.
* {forward}`TauCeti.HasGaloisLabel.isSquare_discr_iff_five`: *the discriminant reads the parity of
  the label*, and {forward}`TauCeti.HasGaloisLabel.exists_isRoot_specialize_quinticF20Spec_iff`: **a
  root of the separable resolvent sextic reads solvability of the label**.
* {forward}`TauCeti.hasGaloisLabel_five_four_of_not_isSquare_discr_of_forall_not_isRoot`,
  {forward}`TauCeti.hasGaloisLabel_five_three_of_isSquare_discr_of_forall_not_isRoot`,
  {forward}`TauCeti.hasGaloisLabel_five_two_of_not_isSquare_discr_of_isRoot`,
  {forward}`TauCeti.hasGaloisLabel_five_zero_or_one_of_isSquare_discr_of_isRoot`: the four rows of
  the table above.
* {forward}`TauCeti.hasGaloisLabel_five_zero_of_exists_rootField_aut_ne_one`: a nonidentity
  automorphism of a quintic root field identifies the label as $`5T_1`.

## References

* D. S. Dummit, _Solving solvable quintics_, Mathematics of Computation *57* (1991), §2.
* H. Cohen, _A Course in Computational Algebraic Number Theory_, §6.3.
-/

public section

open Polynomial IntermediateField

namespace TauCeti

universe u

variable {F : Type u} [Field F] {f : F[X]} {j : TransitiveGroupIndex 5}

/-- A polynomial carries at most one label in degree five. -/
theorem HasGaloisLabel.eq_of_five {j k : TransitiveGroupIndex 5} (hj : HasGaloisLabel f j)
    (hk : HasGaloisLabel f k) : j = k :=
  hj.eq_of (fun h h' => h.eq_of_five h') hk

/-- *An irreducible separable quintic carries exactly one label*, one of $`5T_1`, …, $`5T_5`. -/
theorem existsUnique_hasGaloisLabel_five (hsep : f.Separable) (hirr : Irreducible f)
    (hdeg : f.natDegree = 5) : ∃! j : TransitiveGroupIndex 5, HasGaloisLabel f j :=
  existsUnique_hasGaloisLabel hsep hirr hdeg (fun G _ => exists_transitiveGroupLabel_five G)
    fun h h' => h.eq_of_five h'

/-- *The order of the Galois group recognizes the label of a quintic.* An irreducible separable
quintic has the label $`5T_j` exactly when its Galois group has the order of the reference subgroup
of $`5T_j`; the orders $`5, 10, 20, 60, 120` of the five labels are pairwise distinct. -/
theorem hasGaloisLabel_five_iff_natCard_gal (hsep : f.Separable) (hirr : Irreducible f)
    (hdeg : f.natDegree = 5) :
    HasGaloisLabel f j ↔ Nat.card f.Gal = Nat.card (referenceSubgroup 5 j) :=
  hasGaloisLabel_iff_natCard_gal hsep hirr hdeg fun G _ =>
    transitiveGroupLabel_five_iff_natCard_eq j G

/-- *The full symmetric label from a surjective Galois action.* An irreducible separable quintic
whose Galois group acts on its roots in some splitting extension by every permutation has the
label $`5T_5`. -/
theorem hasGaloisLabel_five_four_of_surjective_galActionHom (hsep : f.Separable)
    (hirr : Irreducible f) (hdeg : f.natDegree = 5) {E : Type*} [Field E] [Algebra F E]
    [Fact ((f.map (algebraMap F E)).Splits)]
    (hsurj : Function.Surjective (Gal.galActionHom f E)) :
    HasGaloisLabel f (⟨4, by simp⟩ : TransitiveGroupIndex 5) := by
  classical
  have hroots : Nat.card (f.rootSet E) = 5 := by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep Fact.out, hdeg]
  have himage : Nat.card (Gal.galActionHom f E).range = Nat.factorial 5 := by
    rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, Nat.card_perm, hroots]
  have hgal : Nat.card f.Gal = Nat.factorial 5 := by
    rw [← natCard_galActionHom_range f E, himage]
  rw [hasGaloisLabel_five_iff_natCard_gal hsep hirr hdeg, natCard_referenceSubgroup_five_four,
    hgal]
  rfl

/-- *Solvability and the quintic labels.* The Galois group of a quintic with a label is solvable
exactly for the labels $`5T_1`, $`5T_2` and $`5T_3`, the cyclic, dihedral and Frobenius groups. This
is a statement about the group, not about Mathlib's subfield of elements solvable by radicals
(in {module -checked}`Mathlib.FieldTheory.AbelRuffini`). -/
theorem HasGaloisLabel.isSolvable_iff_five (h : HasGaloisLabel f j) :
    Group.IsSolvable f.Gal ↔ (j : ℕ) < 3 := by
  rw [h.isSolvable_iff, isSolvable_referenceSubgroup_five_iff]

/-- *The discriminant reads the parity of a quintic label.* Away from characteristic $`2`, the
discriminant of a quintic with a label is a square exactly for the even labels $`5T_1`, $`5T_2`
and $`5T_4`. -/
theorem HasGaloisLabel.isSquare_discr_iff_five (h : HasGaloisLabel f j)
    (hchar : ringChar F ≠ 2) :
    IsSquare f.discr ↔ (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 3 := by
  rw [h.isSquare_discr_iff hchar, referenceSubgroup_five_le_alternatingGroup_iff]

/-- *A solvable label gives the resolvent sextic a root.* A monic quintic whose label is $`5T_1`,
$`5T_2` or $`5T_3` has a root of its $`F_{20}` resolvent in the base field. Nothing is assumed about
the resolvent; the converse needs its separability, and is
{forward}`TauCeti.HasGaloisLabel.exists_isRoot_specialize_quinticF20Spec_iff`. -/
theorem HasGaloisLabel.exists_isRoot_specialize_quinticF20Spec_of_lt_three
    (h : HasGaloisLabel f j) (hf : f.Monic) (hj : (j : ℕ) < 3) :
    ∃ a : F, (quinticF20Spec.specialize F f).IsRoot a :=
  exists_isRoot_specialize_quinticF20Spec_of_isSolvable hf h.separable h.irreducible
    h.natDegree_eq (h.isSolvable_iff_five.mpr hj)

/-- *A root of the separable resolvent sextic reads solvability of the label.* For a monic quintic
with a label and a separable specialized $`F_{20}` resolvent, that resolvent has a root in the base
field exactly for the labels $`5T_1`, $`5T_2` and $`5T_3`. -/
theorem HasGaloisLabel.exists_isRoot_specialize_quinticF20Spec_iff (h : HasGaloisLabel f j)
    (hf : f.Monic) (hres : ResolventSeparationEvidence quinticF20Spec f) :
    (∃ a : F, (quinticF20Spec.specialize F f).IsRoot a) ↔ (j : ℕ) < 3 := by
  rw [← isSolvable_gal_iff_exists_isRoot_specialize_quinticF20Spec hf h.separable h.irreducible
    h.natDegree_eq hres, h.isSolvable_iff_five]

/-- *The first row of the quintic table: $`5T_5`.* An irreducible monic quintic whose discriminant
is not a square (so the characteristic is not $`2`) and whose $`F_{20}` resolvent has no root in the
base field has the full symmetric group on its five roots. -/
theorem hasGaloisLabel_five_four_of_not_isSquare_discr_of_forall_not_isRoot (hf : f.Monic)
    (hirr : Irreducible f) (hdeg : f.natDegree = 5)
    (hdisc : ¬ IsSquare f.discr)
    (hroot : ∀ a : F, ¬ (quinticF20Spec.specialize F f).IsRoot a) :
    HasGaloisLabel f (⟨4, by simp⟩ : TransitiveGroupIndex 5) := by
  have hchar : ringChar F ≠ 2 := fun h => hdisc (isSquare_discr_of_char_two h)
  have hsep : f.Separable := hf.discr_ne_zero_iff.mp fun h0 => hdisc ⟨0, by simp [h0]⟩
  obtain ⟨j, hj, -⟩ := existsUnique_hasGaloisLabel_five hsep hirr hdeg
  have hsol : ¬ (j : ℕ) < 3 := fun hlt =>
    (hj.exists_isRoot_specialize_quinticF20Spec_of_lt_three hf hlt).elim hroot
  have hpar : ¬ ((j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 3) := fun hp =>
    hdisc ((hj.isSquare_discr_iff_five hchar).mpr hp)
  have hlt : (j : ℕ) < 5 := by simpa [numTransitiveGroups_five] using j.isLt
  exact (Fin.ext (show (j : ℕ) = 4 by omega) : j = ⟨4, by simp⟩) ▸ hj

/-- *The second row of the quintic table: $`5T_4`.* Away from characteristic $`2`, an irreducible
separable monic quintic whose discriminant is a square and whose $`F_{20}` resolvent has no root in
the base field has the alternating group on its five roots. -/
theorem hasGaloisLabel_five_three_of_isSquare_discr_of_forall_not_isRoot (hf : f.Monic)
    (hchar : ringChar F ≠ 2) (hsep : f.Separable) (hirr : Irreducible f) (hdeg : f.natDegree = 5)
    (hdisc : IsSquare f.discr)
    (hroot : ∀ a : F, ¬ (quinticF20Spec.specialize F f).IsRoot a) :
    HasGaloisLabel f (⟨3, by simp⟩ : TransitiveGroupIndex 5) := by
  obtain ⟨j, hj, -⟩ := existsUnique_hasGaloisLabel_five hsep hirr hdeg
  have hsol : ¬ (j : ℕ) < 3 := fun hlt =>
    (hj.exists_isRoot_specialize_quinticF20Spec_of_lt_three hf hlt).elim hroot
  have hpar := (hj.isSquare_discr_iff_five hchar).mp hdisc
  exact (Fin.ext (show (j : ℕ) = 3 by omega) : j = ⟨3, by simp⟩) ▸ hj

/-- *The third row of the quintic table: $`5T_3`.* An irreducible monic quintic whose
discriminant is not a square (so the characteristic is not $`2`) and whose separable $`F_{20}`
resolvent has a root in the base field has the Frobenius group of order twenty on its five
roots. -/
theorem hasGaloisLabel_five_two_of_not_isSquare_discr_of_isRoot (hf : f.Monic)
    (hirr : Irreducible f) (hdeg : f.natDegree = 5)
    (hdisc : ¬ IsSquare f.discr) (hres : ResolventSeparationEvidence quinticF20Spec f) {a : F}
    (ha : (quinticF20Spec.specialize F f).IsRoot a) :
    HasGaloisLabel f (⟨2, by simp⟩ : TransitiveGroupIndex 5) := by
  have hchar : ringChar F ≠ 2 := fun h => hdisc (isSquare_discr_of_char_two h)
  have hsep : f.Separable := hf.discr_ne_zero_iff.mp fun h0 => hdisc ⟨0, by simp [h0]⟩
  obtain ⟨j, hj, -⟩ := existsUnique_hasGaloisLabel_five hsep hirr hdeg
  have hsol := (hj.exists_isRoot_specialize_quinticF20Spec_iff hf hres).mp ⟨a, ha⟩
  have hpar : ¬ ((j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 3) := fun hp =>
    hdisc ((hj.isSquare_discr_iff_five hchar).mpr hp)
  exact (Fin.ext (show (j : ℕ) = 2 by omega) : j = ⟨2, by simp⟩) ▸ hj

/-- *The fourth row of the quintic table: $`5T_1` or $`5T_2`.* Away from characteristic $`2`, an
irreducible separable monic quintic whose discriminant is a square and whose separable $`F_{20}`
resolvent has a root in the base field has either the cyclic group or the dihedral group of order
ten on its five roots. -/
theorem hasGaloisLabel_five_zero_or_one_of_isSquare_discr_of_isRoot (hf : f.Monic)
    (hchar : ringChar F ≠ 2) (hsep : f.Separable) (hirr : Irreducible f) (hdeg : f.natDegree = 5)
    (hdisc : IsSquare f.discr) (hres : ResolventSeparationEvidence quinticF20Spec f) {a : F}
    (ha : (quinticF20Spec.specialize F f).IsRoot a) :
    HasGaloisLabel f (⟨0, by simp⟩ : TransitiveGroupIndex 5) ∨
      HasGaloisLabel f (⟨1, by simp⟩ : TransitiveGroupIndex 5) := by
  obtain ⟨j, hj, -⟩ := existsUnique_hasGaloisLabel_five hsep hirr hdeg
  have hsol := (hj.exists_isRoot_specialize_quinticF20Spec_iff hf hres).mp ⟨a, ha⟩
  have hpar := (hj.isSquare_discr_iff_five hchar).mp hdisc
  rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hval | hval
  · exact Or.inl ((Fin.ext hval : j = ⟨0, by simp⟩) ▸ hj)
  · exact Or.inr ((Fin.ext hval : j = ⟨1, by simp⟩) ▸ hj)

/-- A quintic whose root field has a nonidentity automorphism over the base field has label
$`5T_1`. The field {lean}`E` is generated by {lean}`x`, whose minimal polynomial is {lean}`q`. -/
theorem hasGaloisLabel_five_zero_of_exists_rootField_aut_ne_one
    {F : Type*} [Field F] {q : F[X]} (hdeg : q.natDegree = 5)
    (E : Type*) [Field E] [Algebra F E] (x : E)
    (hminpoly : minpoly F x = q) (hgen : F⟮x⟯ = ⊤)
    (hAut : ∃ σ : E ≃ₐ[F] E, σ ≠ 1) :
    HasGaloisLabel q (⟨0, by simp⟩ : TransitiveGroupIndex 5) := by
  have hq : q ≠ 0 := by
    intro h
    simp [h] at hdeg
  have hx : IsIntegral F x := minpoly.ne_zero_iff.mp (hminpoly ▸ hq)
  have hirr : Irreducible q := hminpoly ▸ minpoly.irreducible hx
  have hprime : q.natDegree.Prime := hdeg ▸ (by decide : Nat.Prime 5)
  have hsep := separable_of_natDegree_prime_of_exists_aut_ne_one F q hprime E x hminpoly hgen hAut
  have hcard :=
    natCard_gal_eq_natDegree_of_prime_of_exists_aut_ne_one F q hprime E x hminpoly hgen hAut
  apply (hasGaloisLabel_five_iff_natCard_gal hsep hirr hdeg).mpr
  simpa only [hdeg, natCard_referenceSubgroup_five_zero] using hcard

end TauCeti
