/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`sl_2` quadratic Casimir symbol in the symmetric algebra

Defines the quadratic Casimir symbol
$`\operatorname{sl2CasimirSymbol}(R, L, h, e, f) = \iota(h)^2 + 4 \cdot \iota(e) \cdot \iota(f)` in
{name}`SymmetricAlgebra` over $`R` of $`L`, together with its specialization
{forward}`TauCeti.slFinTwoCasimirSymbol` over $`R` to the standard triple of
{name}`LieAlgebra.SpecialLinear.sl` of {lean}`Fin 2` over $`R`.

## Main definitions

* {forward}`TauCeti.sl2CasimirSymbol`: $`\iota(h)^2 + 4 \cdot \iota(e) \cdot \iota(f)` in
  {name}`SymmetricAlgebra` over $`R` of $`L`.
* {forward}`TauCeti.slFinTwoCasimirSymbol`: specialization to
  {name (full := LieAlgebra.SpecialLinear.sl)}`sl` of {lean}`Fin 2` over $`R`.
-/

public section

open LieAlgebra

namespace TauCeti

universe u v

section Symbol

variable (R : Type u) (L : Type v) [CommSemiring R] [AddCommMonoid L] [Module R L]

/-- The classical quadratic Casimir symbol $`\iota(h)^2 + 4 \cdot \iota(e) \cdot \iota(f)` in
{lean}`SymmetricAlgebra R L`. -/
noncomputable def sl2CasimirSymbol (h e f : L) : SymmetricAlgebra R L :=
  SymmetricAlgebra.ι R L h ^ 2 + 4 * SymmetricAlgebra.ι R L e * SymmetricAlgebra.ι R L f

/-- Defining polynomial expression for {name}`sl2CasimirSymbol`. -/
theorem sl2CasimirSymbol_def (h e f : L) :
    sl2CasimirSymbol R L h e f =
      SymmetricAlgebra.ι R L h ^ 2 + 4 * SymmetricAlgebra.ι R L e * SymmetricAlgebra.ι R L f :=
  (rfl)

end Symbol

section SlFinTwo

variable (R : Type u) [CommRing R]

/-- The quadratic Casimir symbol $`h^2 + 4ef` in
{lean}`SymmetricAlgebra R (SpecialLinear.sl (Fin 2) R)`. -/
noncomputable def slFinTwoCasimirSymbol :
    SymmetricAlgebra R (SpecialLinear.sl (Fin 2) R) :=
  sl2CasimirSymbol R (SpecialLinear.sl (Fin 2) R)
    (slFinTwoBasis R 2) (slFinTwoBasis R 0) (slFinTwoBasis R 1)

/-- Defining expression for {name}`slFinTwoCasimirSymbol`. -/
theorem slFinTwoCasimirSymbol_def :
    slFinTwoCasimirSymbol R =
      sl2CasimirSymbol R (SpecialLinear.sl (Fin 2) R)
        (slFinTwoBasis R 2) (slFinTwoBasis R 0) (slFinTwoBasis R 1) :=
  (rfl)

end SlFinTwo

end TauCeti
