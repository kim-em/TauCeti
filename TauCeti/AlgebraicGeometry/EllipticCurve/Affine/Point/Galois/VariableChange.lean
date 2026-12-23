/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on torsion under a change of variables

Let $`W` be a Weierstrass curve over a field $`K`, let $`\Omega` be an extension of $`K` and let
$`C` a {name}`WeierstrassCurve.VariableChange` over $`K`. The isomorphism
$`(C \cdot W)(\Omega) \simeq W(\Omega)` induced by $`C`
({name}`WeierstrassCurve.pointEquivVariableChange`) commutes with every $`K`-automorphism of
$`\Omega`, since $`C` is defined over $`K`. This file records the consequence that the Galois
actions on the $`n`-torsion of $`C \cdot W` and of $`W` have the same image, so one is surjective
exactly when the other is.

## Main results

* {forward}`WeierstrassCurve.surjective_torsionGaloisAction_smul_iff`: surjectivity of the Galois
  action on $`n`-torsion is invariant under isomorphism over $`K`.

## References

* E. Lemos, _Some cases of Serre's uniformity problem_, Math. Z. 292 (2019), §2, proof of
  Theorem 1.1.
-/

public section

namespace WeierstrassCurve

variable {K : Type*} [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω] [DecidableEq Ω]

/-- *Surjectivity of the Galois action on torsion is invariant under isomorphism over {lean}`K`.*
The change of variables {lean}`C` is defined over {lean}`K`, so the isomorphism
$`(C \cdot W)(\Omega) \simeq W(\Omega)` it induces commutes with every {lean}`K`-automorphism of
{lean}`Ω`. -/
theorem surjective_torsionGaloisAction_smul_iff (W : WeierstrassCurve K) (C : VariableChange K)
    (n : ℤ) :
    Function.Surjective ((C • W).torsionGaloisAction (K := Ω) n) ↔
      Function.Surjective (W.torsionGaloisAction (K := Ω) n) := by
  set e :=
    AddEquiv.toMultiplicative (AddAut.congr ((W.pointEquivVariableChange Ω C).torsionByCongr n))
  have he : W.torsionGaloisAction (K := Ω) n =
      e.toMonoidHom.comp ((C • W).torsionGaloisAction (K := Ω) n) := by
    ext σ P
    simp [e, AddAut.congr_apply]
  rw [he, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, EquivLike.comp_surjective]

end WeierstrassCurve
