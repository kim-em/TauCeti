/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Base
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl vector under extension of scalars

Extending the scalars of a root pairing $`P` over $`R` to a faithful flat $`R`-algebra $`S`
({name}`RootPairing.baseChange`) keeps the index set, and a base $`b` of $`P` stays a base with the
same positive roots ({name}`RootPairing.posRootsFinset_baseChange`). So the sum $`2\rho` of the
positive roots of the extended base is $`1 \otimes 2\rho`.

The Weyl vector $`\rho` needs $`2` to be invertible, which fails in the character lattice of a root
datum over $`\mathbb{Z}`. Over $`S = \mathbb{Q}` it is $`\rho = \tfrac{1}{2} \otimes 2\rho`,
computed from the integral sum $`2\rho`.

## Main results

* {forward}`RootPairing.twoWeylVector_baseChange` and {forward}`RootPairing.weylVector_baseChange`:
  $`2\rho = 1 \otimes 2\rho` and $`\rho = \tfrac{1}{2} \otimes 2\rho`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Ch. VI, §1.
-/

public section

open TensorProduct

namespace RootPairing

open TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Algebra R S]
  [FaithfulSMul R S] [Module.Free R N] [Module.Finite R N] [Finite ι] [CharZero R] [CharZero S]
  [Module.Flat R S] (b : P.Base)

/-- *The sum of the positive roots of the extended base* is $`1 \otimes 2\rho`. -/
@[simp]
theorem twoWeylVector_baseChange :
    twoWeylVector (P.baseChange S) (b.baseChange S) = 1 ⊗ₜ twoWeylVector P b := by
  simp [twoWeylVector_def, tmul_sum]

/-- *The Weyl vector of the extended base* is $`\rho = \tfrac{1}{2} \otimes 2\rho`. Over
$`S = \mathbb{Q}`, this computes $`\rho` from the sum $`2\rho` of the positive roots in the lattice.
-/
theorem weylVector_baseChange [Invertible (2 : S)] :
    weylVector (P.baseChange S) (b.baseChange S) = ⅟(2 : S) ⊗ₜ twoWeylVector P b := by
  rw [weylVector_def, twoWeylVector_baseChange, smul_tmul', smul_eq_mul, mul_one]

end RootPairing
