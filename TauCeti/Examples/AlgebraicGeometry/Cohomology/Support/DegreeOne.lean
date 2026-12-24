/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Support.BasicOpen
import scripts.DocRoles

set_option doc.verso true

/-!
# Example: $`H^1_Z(\mathbb{A}^1, \mathcal{O}) = R[t, t^{-1}] / R[t]` for $`Z` the origin

On the affine line $`\mathbb{A}^1_R = \operatorname{Spec} R[t]` over a commutative ring $`R`, let
$`Z = V(t)` be the origin, the complement of the basic open $`D(t)`. Since $`\mathbb{A}^1_R` is
affine, $`H^1(\mathbb{A}^1_R, \mathcal{O}) = 0`, so the long exact sequence of supports identifies
$`H^1_Z(\mathbb{A}^1_R, \mathcal{O})` with the cokernel of the restriction
$`\Gamma(\mathbb{A}^1_R, \mathcal{O}) \to \Gamma(D(t), \mathcal{O})`, that is, of
$`R[t] \to R[t, t^{-1}]`
({forward}`TauCeti.AlgebraicGeometry.SupportDegreeOneExample.cohomologyWithSupportOneAddEquiv`).
-/

public section

open AlgebraicGeometry Polynomial

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.SupportDegreeOneExample

variable (R : Type u) [CommRing R]

/-- The affine line $`\mathbb{A}^1_R = \operatorname{Spec} R[t]`. -/
abbrev affineLine : Scheme.{u} := Spec (.of R[X])

/-- The coordinate $`t` of $`\mathbb{A}^1_R`, as a global function. -/
abbrev coordinate : Γ(affineLine R, ⊤) := (Scheme.ΓSpecIso (.of R[X])).inv X

/-- *$`H^1_Z(\mathbb{A}^1_R, \mathcal{O}) = R[t, t^{-1}] / R[t]` for $`Z` the origin.* On the affine
line over a commutative ring {lean}`R`, the first cohomology of the structure sheaf with supports in
the origin $`V(t)` is the quotient of the Laurent polynomials $`R[t, t^{-1}]` by the polynomials
$`R[t]`. -/
abbrev cohomologyWithSupportOneAddEquiv :
    (Scheme.Modules.unit (affineLine R)).cohomologyWithSupport
        ((affineLine R).basicOpen (coordinate R)).compl ⊤ 1 ≃+
      Localization.Away (X : R[X]) ⧸
        (algebraMap R[X] (Localization.Away (X : R[X]))).toAddMonoidHom.range :=
  Scheme.Modules.cohomologyWithSupportOneComplBasicOpenSpecUnitAddEquiv X _

end TauCeti.AlgebraicGeometry.SupportDegreeOneExample

end
