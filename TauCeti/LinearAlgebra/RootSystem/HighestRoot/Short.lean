/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.Opposition.Basic
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut
import Mathlib.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# The highest short root and the lacing number

Let $`b` be a base of a finite, reduced, irreducible, crystallographic root pairing $`P`, with
highest root $`\theta` ({name}`RootPairing.Base.highestRoot`). The coroots form a root pairing of
their own, the flip {name}`RootPairing.flip` of $`P`, and $`b` is a base of it as well. The *highest
short root* $`\theta_s` is the root whose coroot is the highest root of the flipped pairing:
$`\theta_s^\vee` is the greatest coroot. It is the highest root among the short roots, and equals
$`\theta` exactly when all roots have the same length.

The pair $`\theta`, $`\theta_s` carries the length data of an irreducible root system. The highest
root is long ({name}`RootPairing.Base.rootLength_le_rootLength_highestRoot`) and $`\theta_s` is
short (Bourbaki, Ch. VI, §1.8 and the plates), and the ratio of their squared lengths is the *lacing
number* $`m \in \{1, 2, 3\}`: $`1` in types $`A`, $`D`, $`E`, $`2` in types $`B`, $`C`, $`F_4` and
$`3` in type $`G_2`. It is the maximal number of edges joining two nodes of the Dynkin diagram, and
the largest of the symmetrizers $`d_i` once these are normalized to be $`1` on the short simple
roots.

These are the invariants through which the length data of a root system enter the geometry of the
affine Weyl group at a level $`\mathcal{l}`: according to whether $`m` divides $`\mathcal{l}`, the
walls of the level-$`\mathcal{l}` alcove are cut out by the coroot of $`\theta` or by that of
$`\theta_s`, and the condition that $`0` lie in that alcove reads $`\mathcal{l} \ge m h^\vee` or
$`\mathcal{l} \ge h`, with $`h^\vee - 1 = \langle \rho, \theta^\vee \rangle`
({name (scope := "TauCeti.LinearAlgebra.RootSystem.DualCoxeterNumber")}`RootPairing.Base.coroot'_highestRoot_weylVector`)
and $`h - 1 = \langle \rho, \theta_s^\vee \rangle` the height of $`\theta_s^\vee`.

## Main definitions

* {forward}`RootPairing.Base.highestShortRoot`: the highest short root $`\theta_s`, the highest root
  of the flipped pairing.
* {forward}`RootPairing.Base.lacingNumber`: the ratio $`m` of the squared lengths of $`\theta` and
  of $`\theta_s`, for Mathlib's canonical root-positive form {name}`RootPairing.posRootForm`.

## Main results

* {forward}`RootPairing.Base.one_le_lacingNumber`: $`m \ge 1`, since the highest root is long.
* {forward}`RootPairing.Base.isPos_highestShortRoot`: $`\theta_s` is a positive root.
* {forward}`RootPairing.Base.coroot'_le_coroot'_highestShortRoot`: $`\theta_s^\vee` is the largest
  coroot at a weight where the simple coroots are nonnegative.
* {forward}`RootPairing.Base.lacingNumber_eq_one_of_support_eq_singleton`: in rank one,
  $`\theta = \theta_s = \alpha` and $`m = 1`.
* {forward}`RootPairing.opposition_highestShortRoot`: the opposition involution $`-w_0` fixes
  $`\theta_s`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Ch. VI, §1.8 (the highest root and,
  applied to the inverse root system, the highest short root) and Plates I–IX.
* S. F. Sawin, _Quantum groups at roots of unity and modularity_, J. Knot Theory Ramifications
  15 (2006), §2 (the highest short root and the lacing number in the level-$`\mathcal{l}` alcove).
-/

public section

namespace RootPairing.Base

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [CharZero R] (b : P.Base)

section Definitions

variable [Finite ι] [Nonempty ι]

/-- The *highest short root* $`\theta_s` of a base: the root whose coroot is the highest root of the
flipped pairing {lean}`P.flip`, for the base {lean}`b.flip`. For a reduced irreducible root system
it is the highest root among the short roots, and it is the highest root $`\theta` itself when all
roots have the same length. -/
noncomputable def highestShortRoot : ι :=
  b.flip.highestRoot

/-- The highest short root is the highest root of the flipped pairing. -/
theorem highestShortRoot_def : b.highestShortRoot = b.flip.highestRoot :=
  (rfl)

/-- The *lacing number* $`m` of a base: the ratio of the squared length of the highest root
$`\theta` to that of the highest short root $`\theta_s`, measured with Mathlib's canonical
root-positive form {name}`RootPairing.posRootForm`. For a reduced irreducible root system $`\theta`
is long and $`\theta_s` short (Bourbaki), so the ratio is the integer $`1`, $`2` or $`3` (types
$`A`, $`D`, $`E`, types $`B`, $`C`, $`F`, type $`G_2`), which the integer division reads off; it is
then the lacing number
{name (scope := "TauCeti.LinearAlgebra.RootSystem.LacingNumber")}`TauCeti.DynkinType.lacingNumber`
of the Cartan type of {lean}`b`. Of these facts this file proves $`1 \le m`
({forward}`RootPairing.Base.one_le_lacingNumber`) and $`m = 1` in rank one. -/
noncomputable def lacingNumber [Fintype ι] [P.IsCrystallographic] : ℤ :=
  (P.posRootForm ℤ).rootLength b.highestRoot / (P.posRootForm ℤ).rootLength b.highestShortRoot

/-- The lacing number is the quotient of the lengths of the highest root and the highest short
root. -/
theorem lacingNumber_def [Fintype ι] [P.IsCrystallographic] :
    b.lacingNumber =
      (P.posRootForm ℤ).rootLength b.highestRoot /
        (P.posRootForm ℤ).rootLength b.highestShortRoot :=
  (rfl)

end Definitions

variable [Finite ι] [Nonempty ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- *The highest short root is positive.* -/
theorem isPos_highestShortRoot : b.IsPos b.highestShortRoot := by
  have := P.flip_isReduced
  exact (b.isPos_flip_iff P b.highestShortRoot).mp b.flip.isPos_highestRoot

section RankOne

/-! ### Semisimple rank one

When the base has a single simple root $`\alpha`, the only positive root is $`\alpha`: so
$`\theta = \theta_s = \alpha`, and the lacing number is $`1`. -/

variable {b} {i : ι}

omit [P.IsCrystallographic] in
/-- *In rank one the highest short root is the simple root.* -/
theorem highestShortRoot_eq_of_support_eq_singleton (h : b.support = {i}) :
    b.highestShortRoot = i := by
  have := P.flip_isReduced
  exact highestRoot_eq_of_support_eq_singleton (b := b.flip) (by rwa [flip_support])

/-- *In rank one the lacing number is $`1`*: the highest root and the highest short root are both
the simple root. -/
theorem lacingNumber_eq_one_of_support_eq_singleton [Fintype ι] (h : b.support = {i}) :
    b.lacingNumber = 1 := by
  rw [lacingNumber_def, highestRoot_eq_of_support_eq_singleton h,
    highestShortRoot_eq_of_support_eq_singleton h,
    Int.ediv_self ((P.posRootForm ℤ).rootLength_pos i).ne']

end RankOne

variable [P.IsIrreducible]

/-- *The lacing number is at least $`1`*: the highest root is at least as long as every root, in
particular as the highest short root. -/
theorem one_le_lacingNumber [Fintype ι] : 1 ≤ b.lacingNumber := by
  have hpos := (P.posRootForm ℤ).rootLength_pos b.highestShortRoot
  have hle := b.rootLength_le_rootLength_highestRoot (P.posRootForm ℤ) b.highestShortRoot
  rw [lacingNumber_def, Int.le_ediv_iff_mul_le hpos, one_mul]
  exact hle

/-- *The lacing number is positive.* -/
theorem lacingNumber_pos [Fintype ι] : 0 < b.lacingNumber :=
  zero_lt_one.trans_le b.one_le_lacingNumber

section Order

variable {b}

/-- *The highest short coroot takes the largest value of all coroots* at a weight where every
simple coroot is nonnegative, since $`\theta_s^\vee` is the highest root of the flipped pairing. -/
theorem coroot'_le_coroot'_highestShortRoot [Preorder R] [IsOrderedAddMonoid R] {y : M}
    (hy : ∀ i ∈ b.support, 0 ≤ P.coroot' i y) (j : ι) :
    P.coroot' j y ≤ P.coroot' b.highestShortRoot y := by
  have := P.flip_isReduced
  have h := root'_le_root'_highestRoot (b := b.flip) (x := y)
    (fun i hi ↦ by rw [flip_root']; exact hy i (by rwa [flip_support] at hi)) j
  rwa [flip_root', flip_root', ← highestShortRoot_def] at h

end Order

end RootPairing.Base

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [CharZero R] [Finite ι] [Nonempty ι] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (b : P.Base)

/-- *The opposition involution fixes the highest short root*: the automorphism $`-w_0` of {lean}`P`
induces an automorphism of the flipped pairing permuting the simple coroots in the same way, so
it fixes the highest root $`\theta_s` of the flipped pairing. -/
@[simp]
theorem opposition_highestShortRoot :
    opposition P b b.highestShortRoot = b.highestShortRoot := by
  have := P.flip_isReduced
  rw [← oppositionAut_indexEquiv_apply, ← Equiv.indexEquiv_autFlip]
  exact b.flip.indexEquiv_highestRoot _ fun j hj ↦ by
    rw [Equiv.indexEquiv_autFlip, oppositionAut_indexEquiv_apply]
    exact opposition_mem_support P b hj

end RootPairing
