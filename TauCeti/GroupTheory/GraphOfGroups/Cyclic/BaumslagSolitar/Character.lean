/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.GroupTheory.GraphOfGroups.Cyclic.BaumslagSolitar.Abelianization
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of the discrete tame group

Let $`q` be a positive natural number. The group presented by the tame relation
$`F \cdot \tau \cdot F^{-1} = \tau^q` is the Baumslag–Solitar group with the exponents $`q` and
$`1`. For the residue field of order $`q` of a local field it is a discrete model of the tame
quotient of the Weil group: $`\tau` stands for a generator of tame inertia, and $`F` for a lift of
the arithmetic Frobenius, the inverse of a geometric Frobenius. The comparison with the tame Weil
group is not proved here.

The homomorphisms from this group to the units of a commutative monoid $`M` are the pairs of a unit
$`x` with $`x^{q - 1} = 1` and an arbitrary unit. For $`q > 1` the first one is a root of unity. For
$`q = 1` there is no condition on it, and it can have infinite order. For a commutative ring the
pairs are the points of $`\mu_{q-1} \times G_m`, the tame parameters for the dual group $`G_m` with
trivial action.

## Main declarations

* {forward}`TauCeti.GraphOfGroups.baumslagSolitarRelatorHomUnitsEquiv`: the homomorphisms to the
  units.

## References

* L. Fargues and P. Scholze, _Geometrization of the local Langlands correspondence_, §VIII.1.
-/

public section

namespace TauCeti.GraphOfGroups

variable (q : ℕ) (hq : q ≠ 0) (M : Type*) [CommMonoid M]

/-- *Characters of the discrete tame group.* For $`q \ne 0`, the homomorphisms from the group
$`\langle\tau, F \mid F \cdot \tau \cdot F^{-1} = \tau^q\rangle` to the units of a commutative
monoid {lean}`M` are the pairs of a unit $`x` with $`x^{q - 1} = 1`, the image of $`\tau`, and an
arbitrary unit, the image of $`F`. For $`q > 1` the unit $`x` has finite order. In the model of the
tame Weil group, $`F` is a lift of the arithmetic Frobenius. -/
def baumslagSolitarRelatorHomUnitsEquiv :
    (PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* Mˣ) ≃* rootsOfUnity (q - 1) M × Mˣ :=
  (baumslagSolitarRelatorHomEquiv q 1 Mˣ).trans <|
    (MulEquiv.subgroupCongr <| ker_zpowGroupHom_eq_rootsOfUnity.trans <|
      congrArg (rootsOfUnity · M) (by omega)).prodCongr (.refl _)

variable {q M}

@[simp]
theorem baumslagSolitarRelatorHomUnitsEquiv_apply_fst
    (f : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* Mˣ) :
    ((baumslagSolitarRelatorHomUnitsEquiv q hq M f).1 : Mˣ) = f (.of false) :=
  baumslagSolitarRelatorHomEquiv_apply_fst (q : ℤ) 1 Mˣ f

@[simp]
theorem baumslagSolitarRelatorHomUnitsEquiv_apply_snd
    (f : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} →* Mˣ) :
    (baumslagSolitarRelatorHomUnitsEquiv q hq M f).2 = f (.of true) :=
  baumslagSolitarRelatorHomEquiv_apply_snd (q : ℤ) 1 Mˣ f

@[simp]
theorem baumslagSolitarRelatorHomUnitsEquiv_symm_apply_of_false (z : rootsOfUnity (q - 1) M × Mˣ) :
    (baumslagSolitarRelatorHomUnitsEquiv q hq M).symm z (.of false) = z.1 := by
  rw [← baumslagSolitarRelatorHomUnitsEquiv_apply_fst hq, MulEquiv.apply_symm_apply]

@[simp]
theorem baumslagSolitarRelatorHomUnitsEquiv_symm_apply_of_true (z : rootsOfUnity (q - 1) M × Mˣ) :
    (baumslagSolitarRelatorHomUnitsEquiv q hq M).symm z (.of true) = z.2 := by
  rw [← baumslagSolitarRelatorHomUnitsEquiv_apply_snd hq, MulEquiv.apply_symm_apply]

end TauCeti.GraphOfGroups
