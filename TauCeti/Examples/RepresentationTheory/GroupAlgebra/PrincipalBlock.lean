/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
import Mathlib.Algebra.CharP.Invertible

set_option doc.verso true

/-!
# Examples of principal blocks

The Checks of the principal block ({name}`TauCeti.principalBlockIdempotent`).

* *$`\mathbb{F}_2[S_3]`*: the augmentation of $`1 + \rho + \rho^2` is $`3 = 1` and that of
  $`\rho + \rho^2` is $`2 = 0`, so $`1 + \rho + \rho^2` is the principal block and $`\rho + \rho^2`
  is not.
* *$`\mathbb{F}_2[C_3]` and $`\mathbb{F}_4[C_3]`*: over every field of characteristic $`2`, the
  principal block of $`k[C_3]` is $`1 + r + r^2`, the averaging idempotent, since $`3 = 1`.
* *$`G = 1`*: the principal block is $`1`.
-/

public section

namespace TauCeti.PrincipalBlockExamples

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples

/-! ## $`\mathbb{F}_2[S_3]` -/

/-- The augmentation of $`1 + \rho + \rho^2` in $`\mathbb{F}_2[S_3]` is $`3 = 1`. -/
theorem augmentation_blockOneS₃ :
    augmentation (ZMod 2) S₃ (blockOneS₃ : MonoidAlgebra (ZMod 2) S₃) = 1 := by
  simp only [coe_blockOneS₃, of_apply, map_add, map_one, augmentation_single]
  decide

/-- The augmentation of $`\rho + \rho^2` in $`\mathbb{F}_2[S_3]` is $`2 = 0`. -/
theorem augmentation_blockTwoS₃ :
    augmentation (ZMod 2) S₃ (blockTwoS₃ : MonoidAlgebra (ZMod 2) S₃) = 0 := by
  simp only [coe_blockTwoS₃, of_apply, map_add, augmentation_single]
  decide

/-- $`1 + \rho + \rho^2` is the principal block of $`\mathbb{F}_2[S_3]`. -/
theorem blockOneS₃_eq_principalBlockIdempotent :
    blockOneS₃ = principalBlockIdempotent (ZMod 2) S₃ :=
  isBlockIdempotent_blockOneS₃.eq_principalBlockIdempotent_iff.2 <| by
    rw [centerAugmentation_apply, augmentation_blockOneS₃]
    exact one_ne_zero

/-- $`\rho + \rho^2` is not the principal block of $`\mathbb{F}_2[S_3]`. -/
theorem blockTwoS₃_ne_principalBlockIdempotent :
    blockTwoS₃ ≠ principalBlockIdempotent (ZMod 2) S₃ := fun h =>
  (isBlockIdempotent_blockTwoS₃.eq_principalBlockIdempotent_iff.1 h) <| by
    rw [centerAugmentation_apply, augmentation_blockTwoS₃]

/-! ### $`k[C_3]` in characteristic $`2` -/

section C₃

variable (K : Type*) [Field K] [CharP K 2]

/-- *The principal block of $`k[C_3]` in characteristic $`2` is $`1 + r + r^2`*, for instance over
$`\mathbb{F}_2` and over $`\mathbb{F}_4`. -/
theorem coe_principalBlockIdempotent_c₃ :
    (principalBlockIdempotent K C₃ : MonoidAlgebra K C₃) =
      1 + of K C₃ r + of K C₃ (r ^ 2) := by
  have h₃ : Fintype.card C₃ = 3 := by rw [Fintype.card_multiplicative, ZMod.card]
  let := invertibleOfCharPNotDvd (K := K) (p := 2) (t := Fintype.card C₃) (by rw [h₃]; decide)
  have h : (3 : K) = 1 := by
    simpa using CharP.cast_eq_mod K 2 3
  simp [coe_principalBlockIdempotent_eq_average, GroupAlgebra.average, invOf_eq_inv, h, sum_c₃,
    one_def]

/-- Over `𝔽₂`, `1 + r + r²` is the principal block of `𝔽₂[C₃]`. -/
example : toCenter (1 + of (ZMod 2) C₃ r + of (ZMod 2) C₃ (r ^ 2)) =
    principalBlockIdempotent (ZMod 2) C₃ :=
  Subtype.ext ((coe_toCenter _).trans (coe_principalBlockIdempotent_c₃ (ZMod 2)).symm)

/-- Over `𝔽₄ = GaloisField 2 2`, the principal block of `𝔽₄[C₃]` is `1 + r + r²`. -/
example :
    (principalBlockIdempotent (GaloisField 2 2) C₃ : MonoidAlgebra (GaloisField 2 2) C₃) =
      1 + of _ C₃ r + of _ C₃ (r ^ 2) :=
  coe_principalBlockIdempotent_c₃ _

end C₃

/-! ### The trivial group -/

/-- The principal block of `k[1]` is `1`. -/
example (k : Type*) [Field k] : principalBlockIdempotent k Unit = 1 :=
  principalBlockIdempotent_eq_one_of_subsingleton

end TauCeti.PrincipalBlockExamples
