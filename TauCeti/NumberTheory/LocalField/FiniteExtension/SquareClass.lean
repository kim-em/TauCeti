/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.SquareClass

import TauCeti.NumberTheory.LocalField.InertiaDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The number of square classes of a finite extension of a local field

Let $`K` be a nonarchimedean local field with $`2 \ne 0` and let $`M` be a field that is a finite
extension of $`K`. A nonarchimedean local field $`F` has $`4 \cdot \#\mathcal{k}[F]^{v_F(2)}` square
classes ({name}`TauCeti.card_squareClass`). Equipping $`M` with its local-field structure
({name}`TauCeti.algebraicExtensionValuativeRel`), the fundamental identity $`e \cdot f = [M : K]`
and $`v_M(2) = e \cdot v_K(2)` turn this into a count expressed in terms of $`K` and the degree
alone:

$`\#(M^\times/(M^\times)^2) = 4 \cdot (\#\mathcal{k}[K]^{v_K(2)})^{[M : K]}`.

The statement puts no structure on $`M` beyond that of a finite $`K`-algebra, since the square-class
group of a field depends only on the field.

## Main results

* {forward}`TauCeti.card_squareClass_eq_four_mul_pow_finrank`: the count above.
* {forward}`TauCeti.natCard_squareClassGroup_eq_four_mul_pow_finrank`: the same count for the
  additive {name}`TauCeti.SquareClassGroup`.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, §63A.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §5 and §6.
-/

public section

open ValuativeRel

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- *The number of square classes of a finite extension.* If {lean}`M` is a finite extension of a
nonarchimedean local field {lean}`K` in which $`2 \ne 0`, then $`M^x / (M^x)^2` has
$`4 \cdot (\#\mathcal{k}[K]^{v_K(2)})^{[M : K]}` elements. -/
theorem card_squareClass_eq_four_mul_pow_finrank (h2 : (2 : K) ≠ 0) (M : Type*) [Field M]
    [Algebra K M] [Module.Finite K M] :
    Nat.card (MultiplicativeSquareClassGroup M) =
      4 * (Nat.card 𝓀[K] ^ natCastValuation K 2 h2) ^ Module.finrank K M := by
  let _ := algebraicExtensionValuativeRel K M
  let _ := algebraicExtensionNormedFieldTopology K M
  have := algebraicExtension_valuativeExtension K M
  have := finiteExtension_isNonarchimedeanLocalField K M
  have h2M : (2 : M) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap K M)).mpr h2
  rw [card_squareClass h2M, natCastValuation_eq_ramificationIndex_mul 2 h2,
    natCard_residueField K M, ← ramificationIndex_mul_inertiaDegree K M]
  ring

/-- *The number of square classes of a finite extension*, read on the additive
{name}`TauCeti.SquareClassGroup`: $`4 \cdot (\#\mathcal{k}[K]^{v_K(2)})^{[M : K]}`. -/
theorem natCard_squareClassGroup_eq_four_mul_pow_finrank (h2 : (2 : K) ≠ 0) (M : Type*) [Field M]
    [Algebra K M] [Module.Finite K M] :
    Nat.card (SquareClassGroup M) =
      4 * (Nat.card 𝓀[K] ^ natCastValuation K 2 h2) ^ Module.finrank K M := by
  rw [← natCard_multiplicativeSquareClassGroup, card_squareClass_eq_four_mul_pow_finrank h2 M]

end TauCeti
