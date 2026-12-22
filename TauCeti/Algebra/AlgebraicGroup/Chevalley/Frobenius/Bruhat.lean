/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bruhat decomposition of the Frobenius fixed points of a Chevalley datum

Let $`D` be a Chevalley datum, $`K` a field of exponential characteristic $`p`, and $`F` the
$`p^k`-power Frobenius $`\operatorname{frobenius}(D, p, k, K)` of $`\operatorname{points}(D, K)`. It
is the endomorphism induced by the ring endomorphism $`\operatorname{iterateFrobenius}(K, p, k)` of
$`K`, so {module}`TauCeti.Algebra.AlgebraicGroup.Chevalley.Bruhat.FixedPoints` applies to it: a
point of the extended elementary subgroup fixed by $`F` lies in a double coset

$$`B^F n B^F`

of the fixed points of the Borel subgroup $`B = \operatorname{borelSubgroup}(D, K)`, for an element
$`n` of the Weyl subgroup
{name (full := TauCeti.DynkinType.ChevalleyDatum.weylSubgroup)}`ChevalleyDatum.weylSubgroup` of
$`D` over $`K` fixed by $`F`. This is the split case of the Bruhat decomposition of the fixed
points of a Steinberg endomorphism. No perfectness or finiteness hypothesis on $`K` is used.

## Main declarations

* {forward}`TauCeti.DynkinType.ChevalleyDatum.exists_mem_doubleCoset_of_frobenius_eq`: the Bruhat
  decomposition of the Frobenius fixed points of the extended elementary subgroup.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 11, Theorem 33.
* R. W. Carter, _Simple Groups of Lie Type_, §§8.4 and 13.5.
-/

public section

open DoubleCoset

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) (p k : ℕ)
variable (K : Type v) [Field K] [ExpChar K p]

/-- *Bruhat decomposition of the Frobenius fixed points*, in the point group: a point {lean}`g` of
the extended elementary subgroup fixed by Frobenius is a product $`b_1 \cdot n \cdot b_2` of fixed
points $`b_1` and $`b_2` of the Borel subgroup and a fixed point $`n` of the Weyl subgroup. -/
theorem exists_mem_doubleCoset_of_frobenius_eq {g : D.points K}
    (hg : g ∈ D.extendedElementarySubgroup K) (hfix : D.frobenius p k K g = g) :
    ∃ n ∈ D.weylSubgroup K, D.frobenius p k K n = n ∧
      g ∈ doubleCoset n
        (D.borelSubgroup K ⊓ fixedSubgroup (D.frobenius p k K) : Subgroup (D.points K))
        (D.borelSubgroup K ⊓ fixedSubgroup (D.frobenius p k K) : Subgroup (D.points K)) := by
  rw [frobenius_def] at hfix ⊢
  exact D.exists_mem_doubleCoset_of_map_eq (iterateFrobenius K p k) hg hfix

end TauCeti.DynkinType.ChevalleyDatum
