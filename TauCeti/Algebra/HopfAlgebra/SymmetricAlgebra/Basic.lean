/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.HopfAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hopf structure on a symmetric algebra

Mathlib equips the symmetric algebra {name}`SymmetricAlgebra` of an $`R`-module $`M` with the
cocommutative bialgebra structure in which each generator $`\iota x` is primitive,
$`\Delta(\iota x) = \iota x \otimes 1 + 1 \otimes \iota x` and $`\varepsilon(\iota x) = 0`, but it
stops short of the antipode. Over a commutative ring $`R` the symmetric algebra is a _Hopf_
algebra: the antipode is the algebra map sending each $`\iota x` to $`-\iota x`.

## Main declarations

* {forward}`SymmetricAlgebra.instHopfAlgebra`: the Hopf algebra structure on the symmetric
  algebra {name}`SymmetricAlgebra` of an $`R`-module $`M` over a commutative ring $`R`.
* {forward}`SymmetricAlgebra.antipode_ι`: the Hopf antipode sends each generator to its negative.

## References

The cocommutative bialgebra structure on the symmetric algebra is Robert Hawkins' Mathlib work
in {module}`Mathlib.RingTheory.Bialgebra.SymmetricAlgebra`. The Hopf-algebra-from-an-antipode
constructor {name}`HopfAlgebra.ofAlgHom` is from {module}`Mathlib.RingTheory.HopfAlgebra.Basic`.
-/

public section

open HopfAlgebra

namespace SymmetricAlgebra

section Hopf

variable (R M : Type*) [CommRing R] [AddCommMonoid M] [Module R M]

/-- The antipode of the symmetric-algebra Hopf algebra: the {lean}`R`-algebra map sending each
generator $`\iota x` to $`-\iota x`. -/
noncomputable def antipodeHom : SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R M :=
  lift (-ι R M)

/-- The algebra map {name}`antipodeHom` sends each generator $`\iota x` to $`-\iota x`. -/
@[simp]
theorem antipodeHom_ι (x : M) : antipodeHom R M (ι R M x) = -ι R M x := by
  simp [antipodeHom]

/-- The symmetric algebra over a commutative ring is a Hopf algebra: its antipode sends each
generator $`\iota x` to $`-\iota x`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (SymmetricAlgebra R M) :=
  .ofAlgHom (antipodeHom R M)
    -- `lift_tmul` does not fire here: the commutativity proof in this hypothesis of
    -- `HopfAlgebra.ofAlgHom` has a type that matches `lift_tmul` only up to unfolding
    -- `AlgHom.id`, so we unfold `Algebra.TensorProduct.lift` instead.
    (by ext x; simp [Algebra.TensorProduct.lift, algebraMapInv_ι])
    (by ext x; simp [algebraMapInv_ι])

/-- The Hopf-algebra antipode on a symmetric algebra sends each generator $`\iota x` to $`-\iota x`.
-/
@[simp]
theorem antipode_ι (x : M) : antipode R (ι R M x) = -ι R M x :=
  antipodeHom_ι R M x

end Hopf

end SymmetricAlgebra
