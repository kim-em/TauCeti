/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.SquareClassGroup.Height.Basic
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The square classes of a number field as an arithmetic family

For a number field $`F`, the square-class group $`F^x / (F^x)^2` ordered by the square-class height
$`H(t) = \prod_{v \,:\, \operatorname{ord}_v(t) \text{ odd}} N(v)` is an arithmetic family: only
finitely many classes have height at most any bound
({name}`TauCeti.SquareClassGroup.instNorthcottHeightRingOfIntegers`). This is the family that
indexes the quadratic twists of an elliptic curve over $`F` (the twist map is
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Short")}`WeierstrassCurve.twistClass`),
each square class counted once; proportions of twists ordered by $`H` are relative densities in it.
Over $`\mathbb{Q}` the class of a squarefree integer $`n` has height $`|n|`, so this is the ordering
of quadratic twists by $`|n|`.

## Main definitions

* {forward}`TauCeti.ArithmeticFamily.ofSquareClassHeight` $`F`: the square classes of $`F` ordered
  by height.

## Main results

* {forward}`TauCeti.ArithmeticFamily.height_ofSquareClassHeight`: its height is the square-class
  height.
* {forward}`TauCeti.ArithmeticFamily.count_ofSquareClassHeight_eq_zero_of_lt_one`: below $`1` every
  count vanishes, since every square class has height at least $`1`.

## References

* M. Bhargava, Z. Klagsbrun, R. J. Lemke Oliver and A. Shnidman, *Three-isogeny Selmer groups
  and ranks of abelian varieties in quadratic twist families over a number field*, Duke Math. J.
  168 (2019), §2.
-/

public section

namespace TauCeti

namespace ArithmeticFamily

open NumberField

variable (F : Type*) [Field F] [NumberField F]

/-- *The square classes of a number field ordered by height*, the arithmetic family indexing the
quadratic twists of an elliptic curve over {lean}`F`: its members are the classes
$`t \in F^x / (F^x)^2`, each counted once, and its height is
$`H(t) = \prod_{v \,:\, \operatorname{ord}_v(t) \text{ odd}} N(v)`. -/
noncomputable def ofSquareClassHeight : ArithmeticFamily (SquareClassGroup F) :=
  ofNat (SquareClassGroup.height (𝓞 F))

/-- The height of the square-class family is the square-class height. -/
@[simp]
theorem height_ofSquareClassHeight (t : SquareClassGroup F) :
    (ofSquareClassHeight F).height t = (SquareClassGroup.height (𝓞 F) t : ℝ) :=
  height_ofNat _ t

/-- Every square class has height at least $`1`, so below $`1` every count in the square-class
family vanishes. -/
theorem count_ofSquareClassHeight_eq_zero_of_lt_one {X : ℝ} (hX : X < 1)
    (S : Set (SquareClassGroup F)) :
    (ofSquareClassHeight F).count S X = 0 :=
  (ofSquareClassHeight F).count_eq_zero_of_lt (fun t ↦ by
    rw [height_ofSquareClassHeight, Nat.one_le_cast]
    exact SquareClassGroup.height_pos t) hX S

end ArithmeticFamily

end TauCeti
