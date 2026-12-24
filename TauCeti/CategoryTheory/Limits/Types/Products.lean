/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Products

set_option doc.verso true

/-!
# Binary products and bijectivity for functors into {lean}`Type`

If a functor $`F \colon D \to \operatorname{Type} w_1` reflects the binary product of $`Y` and
$`Z`, and two morphisms $`f \colon X \to Y` and $`g \colon X \to Z` induce a bijection
$`x \mapsto (F(f)(x), F(g)(x))`, then the binary fan
{name (full := CategoryTheory.Limits.BinaryFan.mk)}`BinaryFan.mk` of $`f` and $`g` is a limit cone
in $`D`; consequently, any functor $`U \colon D \to \operatorname{Type} w_2` preserving the binary
product of $`Y` and $`Z` also makes $`x \mapsto (U(f)(x), U(g)(x))` bijective.

## Main results

* {forward}`CategoryTheory.Functor.bijective_pi_prod_map_of_bijective`: bijectivity of
  $`x \mapsto (F(f)(x), F(g)(x))` transfers from a binary-product-reflecting functor
  $`F \colon D \to \operatorname{Type}` to any binary-product-preserving functor
  $`U \colon D \to \operatorname{Type}`.

## References

* ShortProof: [grh-lean](https://github.com/lsernau/grh-lean) at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], file
  src/Lib/PadicComparison/Primitive/TiltProducts.lean
  ([Function.Bijective.map\_prod][PeriodCoefficients-67]); Apache 2.0, Copyright 2026 Anthropic,
  PBC.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodCoefficients-67]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean#L67
-/

public section

open CategoryTheory Limits

universe u v w₁ w₂

namespace CategoryTheory

/-- If {lean}`F : D ⥤ Type w₁` reflects the binary product of {lean}`Y` and {lean}`Z` and
{lean}`fun x : F.obj X ↦ (F.map f x, F.map g x)` is bijective, then
{lean}`fun x : U.obj X ↦ (U.map f x, U.map g x)` is bijective for every functor
{lean}`U : D ⥤ Type w₂` that preserves the binary product of {lean}`Y` and {lean}`Z`. -/
theorem Functor.bijective_pi_prod_map_of_bijective {D : Type u} [Category.{v} D]
    {X Y Z : D} {f : X ⟶ Y} {g : X ⟶ Z}
    (U : D ⥤ Type w₂) [PreservesLimit (pair Y Z) U]
    {F : D ⥤ Type w₁} [ReflectsLimit (pair Y Z) F]
    (hfg : Function.Bijective fun x : F.obj X ↦ (F.map f x, F.map g x)) :
    Function.Bijective fun x : U.obj X ↦ (U.map f x, U.map g x) := by
  let s := BinaryFan.mk f g
  let tF := Types.binaryProductLimit (F.obj Y) (F.obj Z)
  have h_lift : ⇑(tF.lift (s.map F)) = fun x : F.obj X ↦ (F.map f x, F.map g x) :=
    funext fun x ↦ Prod.ext
      (congr($(tF.fac (s.map F) ⟨.left⟩) x))
      (congr($(tF.fac (s.map F) ⟨.right⟩) x))
  have h_iso : IsIso (tF.lift (s.map F)) :=
    (isIso_iff_bijective _).mpr (h_lift.symm ▸ hfg)
  let h_prod : IsLimit s :=
    isLimitOfReflects F ((BinaryFan.isLimitMapConeEquiv (F := F) (s := s)).symm tF.ofPointIso)
  let tU := Types.binaryProductLimit (U.obj Y) (U.obj Z)
  let hU : IsLimit (s.map U) :=
    (BinaryFan.isLimitMapConeEquiv (F := U) (s := s)) (isLimitOfPreserves U h_prod)
  have h_eq : ⇑(hU.conePointUniqueUpToIso tU).toEquiv =
      fun x : U.obj X ↦ (U.map f x, U.map g x) :=
    funext fun x ↦ Prod.ext
      (congr($(hU.conePointUniqueUpToIso_hom_comp tU ⟨.left⟩) x))
      (congr($(hU.conePointUniqueUpToIso_hom_comp tU ⟨.right⟩) x))
  exact h_eq ▸ (hU.conePointUniqueUpToIso tU).toEquiv.bijective

end CategoryTheory
