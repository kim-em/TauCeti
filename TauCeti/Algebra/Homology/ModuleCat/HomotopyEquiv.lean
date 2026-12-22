/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy equivalences of complexes of modules, on elements

A homotopy equivalence $`e` of complexes of modules induces an isomorphism on homology,
{name}`HomotopyEquiv.toHomologyIso`. As a linear equivalence, it sends the homology class of an
element $`z` of the kernel of the outgoing differential to the class of its image $`e_n(z)` under
the chain map
({forward}`HomotopyEquiv.toHomologyIso_toLinearEquiv_moduleCatKerHomologyClass`), so the image of a
class is read off from the chain map on a representative.

## Main results

* {forward}`HomotopyEquiv.toHomologyIso_toLinearEquiv_moduleCatKerHomologyClass`: the isomorphism on
  homology of a homotopy equivalence on the class of a cycle.
-/

public section

open CategoryTheory

namespace HomotopyEquiv

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat R) c}

/-- The isomorphism on homology of a homotopy equivalence {lean}`e`, as a linear equivalence, sends
the homology class of an element {lean}`z` of the kernel of {lean}`K.d n m` to the homology class of
{lean}`e.hom.f n z`. -/
theorem toHomologyIso_toLinearEquiv_moduleCatKerHomologyClass (e : HomotopyEquiv K L) {n m : ι}
    (hm : c.next n = m) (z : LinearMap.ker (K.d n m).hom) :
    (e.toHomologyIso n).toLinearEquiv (K.moduleCatKerHomologyClass hm z) =
      L.moduleCatKerHomologyClass hm
        ⟨e.hom.f n z, e.hom.d_apply_eq_zero_of_d_apply_eq_zero n m z z.property⟩ :=
  HomologicalComplex.homologyMap_moduleCatKerHomologyClass hm e.hom z

end HomotopyEquiv
