/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Casimir.Symbol
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Gradient

set_option doc.verso true

/-!
# Symmetric gradient of the $`sl_2` Casimir symbol

Computes the explicit symmetric gradient $`2\xi(h)h + 4\xi(f)e + 4\xi(e)f` of
{forward}`TauCeti.sl2CasimirSymbol` applied to $`R`, $`L`, $`h`, $`e`, $`f` at a dual vector $`\xi`,
an element of {name}`Module.Dual` $`R` $`L`.
-/

public section

namespace TauCeti

/-- Gradient of {lean}`TauCeti.sl2CasimirSymbol R L h e f` at {lean}`ξ : Module.Dual R L`:
{lean}`(2 * ξ h) • h + (4 * ξ f) • e + (4 * ξ e) • f`. -/
theorem gradient_sl2CasimirSymbol {R L : Type*}
    [CommSemiring R] [AddCommMonoid L] [Module R L]
    (h e f : L) (ξ : Module.Dual R L) :
    SymmetricAlgebra.gradient ξ (sl2CasimirSymbol R L h e f) =
      (2 * ξ h) • h + (4 * ξ f) • e + (4 * ξ e) • f := by
  rw [sl2CasimirSymbol_def]
  simp [nsmul_eq_mul, smul_smul, map_ofNat, mul_comm (ξ f) 4]
  abel

end TauCeti
