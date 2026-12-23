/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Comp
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Isogenies commute with multiplication

Every isogeny commutes with every nonzero multiplication isogeny. This is the isogeny-level
consequence of the $`\mathbb{Z}`-linearity of composition in the inner morphism proved in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring`.

## Main results

* {forward}`TauCeti.Isogeny.comp_mulByIntIsogenyOfNeZero`: $`\varphi \circ [n] = [n] \circ \varphi`
  for every isogeny $`\varphi`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.4.8.
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁ W₂)

/-- *An isogeny commutes with multiplication by {lean}`n`*: $`\varphi \circ [n] = [n] \circ \varphi`
(Silverman III.4.8). -/
@[simp]
theorem comp_mulByIntIsogenyOfNeZero {n : ℤ} (hn : n ≠ 0) :
    φ.comp (mulByIntIsogenyOfNeZero W₁ hn) = (mulByIntIsogenyOfNeZero W₂ hn).comp φ :=
  Hom.ofIsogeny_injective <| by
    simp only [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny,
      Hom.comp_zsmul, Hom.zsmul_comp, Hom.comp_id, Hom.id_comp]

end TauCeti.Isogeny

end
