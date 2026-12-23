/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Add
import scripts.DocRoles

set_option doc.verso true

/-!
# The isogeny $`1 - \pi`

For an elliptic curve $`W` over a finite field $`F`, the difference of the identity and the
Frobenius isogeny $`\pi` in the endomorphism carrier $`\operatorname{Hom}(W, W)` is nonzero — the
two have different degrees, by {name}`TauCeti.Isogeny.frobeniusIsogeny_ne_id` — and so is an isogeny
$`W \to W`. Its kernel is the group of $`F`-rational points, and its degree is the number of them;
this file provides the isogeny itself.

## Main definitions

* {forward}`TauCeti.Isogeny.oneSubFrobeniusIsogeny`: the isogeny $`1 - \pi`.

## Main results

* {forward}`TauCeti.Isogeny.id_ne_ofIsogeny_frobeniusIsogeny`: $`\pi` is not the identity in
  $`\operatorname{Hom}(W, W)`.
* {forward}`TauCeti.Isogeny.ofIsogeny_oneSubFrobeniusIsogeny`: in $`\operatorname{Hom}(W, W)`, the
  isogeny $`1 - \pi` is $`1 - \pi`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], V.2.
-/

public section

namespace TauCeti.Isogeny

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve.Affine F)

/-- *$`\pi` is not the identity of the endomorphism carrier*, stated in the form {tactic}`simp`
normalises $`1 - \pi = 0` to. -/
@[simp]
theorem id_ne_ofIsogeny_frobeniusIsogeny : Hom.id W ≠ Hom.ofIsogeny (frobeniusIsogeny W) :=
  fun h ↦ frobeniusIsogeny_ne_id W
    (Hom.ofIsogeny_injective (by rw [← Hom.id_def]; exact h.symm))

variable [W.IsElliptic]

/-- *The isogeny $`1 - \pi`*: the difference of the identity and the Frobenius isogeny. -/
noncomputable def oneSubFrobeniusIsogeny : Isogeny W W :=
  have hne : (1 : Hom W W) ≠ Hom.ofIsogeny (frobeniusIsogeny W) := by
    rw [Hom.one_def]
    exact id_ne_ofIsogeny_frobeniusIsogeny W
  Hom.toIsogeny (sub_ne_zero.2 hne)

/-- *$`1 - \pi` in the endomorphism carrier*: the isogeny {name}`oneSubFrobeniusIsogeny` is the
difference of $`1` and the Frobenius isogeny in {lean}`Hom W W`. -/
@[simp]
theorem ofIsogeny_oneSubFrobeniusIsogeny :
    Hom.ofIsogeny (oneSubFrobeniusIsogeny W) = 1 - Hom.ofIsogeny (frobeniusIsogeny W) :=
  Hom.ofIsogeny_toIsogeny _

end TauCeti.Isogeny

end
