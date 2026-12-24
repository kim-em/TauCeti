/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Card
import TauCeti.LinearAlgebra.SymplecticGroup.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

set_option doc.verso true

/-!
# The orders of $`\operatorname{Sp}_4(\mathbb{F}_\ell)` and $`\operatorname{GSp}_4(\mathbb{F}_\ell)`
at small primes

These examples evaluate the order formulas at $`\mathcal{l} = 2` and $`\mathcal{l} = 3`:

* $`|\operatorname{GSp}_4(\mathbb{F}_2)| = 1 \cdot 16 \cdot 3 \cdot 15 = 720`: over $`\mathbb{F}_2`
  the multiplier is trivial, so
  $`\operatorname{GSp}_4(\mathbb{F}_2) = \operatorname{Sp}_4(\mathbb{F}_2)`;
* $`|\operatorname{Sp}_4(\mathbb{F}_3)| = 81 \cdot 8 \cdot 80 = 51840` and
  $`|\operatorname{GSp}_4(\mathbb{F}_3)| = 2 \cdot 51840 = 103680`, the multiplier having the two
  values $`\pm1`.
-/

open TauCeti

example : Nat.card (GSp (Fin 2) (ZMod 2)) = 720 := by
  rw [GSp.card_fin_two_zmod]
  norm_num

example : Nat.card (Matrix.symplecticGroup (Fin 2) (ZMod 3)) = 51840 := by
  rw [Matrix.card_symplecticGroup_field, Nat.card_zmod]
  simp [Finset.prod_range_succ]

example : Nat.card (GSp (Fin 2) (ZMod 3)) = 103680 := by
  rw [GSp.card_fin_two_zmod]
  norm_num
