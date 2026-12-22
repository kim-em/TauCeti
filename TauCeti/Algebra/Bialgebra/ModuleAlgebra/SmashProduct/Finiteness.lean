/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ModuleAlgebra.SmashProduct
import Mathlib.RingTheory.TensorProduct.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of the smash product

This file provides module-finiteness of the smash product $`A \# H`
({name}`TauCeti.LeftModuleAlgebra.SmashProduct`), separated from the core construction so that users
of {name}`TauCeti.LeftModuleAlgebra.SmashProduct` do not transitively import tensor-product
finiteness.

## Main definitions

* {forward}`TauCeti.LeftModuleAlgebra.SmashProduct.instModuleFinite`:
  {forward_lean (ns := TauCeti.LeftModuleAlgebra)}`SmashProduct μ` is a finite
  $`R`-module whenever $`A` and $`H` are finite $`R`-modules.

## References

* S. Montgomery, _Hopf Algebras and Their Actions on Rings_, §4.1.
* Y. Qi, _Hopfological algebra_, Example 2.8.
-/

public section

namespace TauCeti

namespace LeftModuleAlgebra

section Finite

variable {R H A : Type*}
  [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A] [Algebra R A]

/-- The smash product $`A \# H` is a finite {lean}`R`-module whenever {lean}`A` and {lean}`H` are
finite {lean}`R`-modules. -/
instance SmashProduct.instModuleFinite (μ : LeftModuleAlgebra R H A)
    [Module.Finite R A] [Module.Finite R H] :
    Module.Finite R (SmashProduct μ) :=
  Module.Finite.equiv (SmashProduct.linearEquivTensor μ).symm

end Finite

end LeftModuleAlgebra

end TauCeti
