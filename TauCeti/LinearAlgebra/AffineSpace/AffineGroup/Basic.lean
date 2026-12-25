/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.GroupTheory.GroupAction.Regular.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The translations of an affine space as a regular normal subgroup

For a ring $`K`, a $`K`-module $`V` and an affine space $`P` over $`V`, the group
$`P \simeq^{a}_{K} P` of affine automorphisms of $`P` acts on $`P` by evaluation
({name}`AffineEquiv.applyMulAction`). The translations, the range of
{name}`AffineEquiv.constVAddHom` applied to $`K` and $`P`, are a normal subgroup that acts regularly
on $`P`, that is, transitively and freely. So the affine group is a group with a regular normal
subgroup in the sense of Cameron, §1.7, and Dixon and Mortimer, §7.2, and the translations are a
complement of the stabilizer of each point, which {name}`TauCeti.affineEquivStabilizerMulEquiv`
identifies with the group of $`K`-linear automorphisms of $`V`.

## Main results

* {forward}`TauCeti.isComplement'_range_constVAddHom_stabilizer`: the translations and the
  stabilizer of a point are complements in $`P \simeq^{a}_{K} P`.

## References

* P. J. Cameron, _Permutation Groups_, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7.
* J. D. Dixon and B. Mortimer, _Permutation Groups_, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

namespace TauCeti

/-- In the group of affine automorphisms of an affine space {lean}`P`, the translations and the
stabilizer of a point {lean}`a` are complements. -/
theorem isComplement'_range_constVAddHom_stabilizer (K : Type*) {V P : Type*} [Ring K]
    [AddCommGroup V] [Module K V] [AddTorsor V P] (a : P) :
    (AffineEquiv.constVAddHom K P).range.IsComplement' (MulAction.stabilizer (P ≃ᵃ[K] P) a) :=
  (AffineEquiv.constVAddHom K P).range.isComplement'_stabilizer_of_regular a

end TauCeti
