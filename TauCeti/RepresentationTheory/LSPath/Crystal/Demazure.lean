/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
public import TauCeti.RepresentationTheory.LSPath.Crystal.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The character of $`B(\lambda)` is the longest Demazure character

Let $`\lambda` be a dominant weight of a finite reduced root datum with weight lattice $`X`, and let
$`\omega = (i_1, \ldots, i_r)` be a reduced word of the longest element $`w_0` of the Weyl group.
Write $`D_{w_0} = D_{i_1} \cdots D_{i_r}` for the product of the integral Demazure operators
({name}`RootPairing.demazureOperator`) along $`\omega`; it does not depend on the reduced word
({name}`RootPairing.prod_map_demazureOperator_eq_of_wordProd_eq`). This file proves that the
character of Littelmann's crystal $`B(\lambda)` of Lakshmibai–Seshadri paths is

$`\operatorname{char} B(\lambda) = D_{w_0}(e^\lambda)`

in the group ring $`\mathbb{Z}[X]`
({forward}`TauCeti.LSPath.formalCharacter_crystal_eq_prod_map_demazureOperator_single`). Both sides
become the dot alternatization $`J(e^\lambda)` after multiplication by the Weyl denominator
$`\Delta = \prod_{\alpha > 0} (1 - e^{-\alpha})`: the left side by Littelmann's character formula
({name}`TauCeti.LSPath.weylDenominator_mul_formalCharacter_crystal`), the right side by Demazure's
formula for the longest element ({name}`RootPairing.weylDenominator_mul_prod_map_demazureOperator`).
Multiplication by $`\Delta` is injective on $`\mathbb{Z}[X]`
({name}`TauCeti.isRegular_weylDenominator`).

The same identity is stated on the lattice weights of the paths, and coefficientwise: the
multiplicity of a weight $`\nu` in $`D_{w_0}(e^\lambda)` is the number of Lakshmibai–Seshadri paths
of shape $`\lambda` ending at $`\nu`. In particular the coefficients of $`D_{w_0}(e^\lambda)` are
nonnegative, which is not visible from the signed root strings defining the Demazure operators.

## Main results

* {forward}`TauCeti.LSPath.formalCharacter_crystal_eq_prod_map_demazureOperator_single`:
  $`\operatorname{char} B(\lambda) = D_{w_0}(e^\lambda)`.
* {forward}`TauCeti.LSPath.finsum_single_weight_eq_prod_map_demazureOperator_single`: the same
  identity on the lattice weights of the paths,
  $`\sum_\pi e^{\operatorname{wt} \pi} = D_{w_0}(e^\lambda)`.
* {forward}`TauCeti.LSPath.coeff_prod_map_demazureOperator_single_eq_natCard`: the coefficient of
  $`e^{\nu}` in $`D_{w_0}(e^\lambda)` is the number of paths of shape $`\lambda` and weight $`\nu`.

## References

* P. Littelmann, _Paths and root operators in representation theory_, Ann. of Math. 142 (1995),
  499--525, Theorem 9.1.
* M. Demazure, _Désingularisation des variétés de Schubert généralisées_, Ann. Sci. École
  Norm. Sup. (4) 7 (1974), §2.
-/

public section

open RootPairing

namespace TauCeti.LSPath

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base} [Finite ι] [P.IsReduced] {lam : X}
  (hlam : lam ∈ dominantChamber P b) {ω : List b.support}
  (hω : (weylCoxeterSystem P b).IsReduced ω)
  (hdesc : ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i)

include hlam hω hdesc

/-- *The character of $`B(\lambda)` is the longest Demazure character.* For a dominant weight
$`\lambda` and a reduced word {lean}`ω` of the longest element $`w_0` (an element of which every
simple reflection is a left descent), the formal character of the crystal $`B(\lambda)` of
Lakshmibai–Seshadri paths is the product of the Demazure operators along {lean}`ω` applied to
$`e^\lambda`:

$`\operatorname{char} B(\lambda) = D_{w_0}(e^\lambda)`. -/
theorem formalCharacter_crystal_eq_prod_map_demazureOperator_single
    [Fintype (LSPath P b lam)] :
    (crystal hlam).formalCharacter =
      (ω.map fun i : b.support ↦ P.demazureOperator i).prod (AddMonoidAlgebra.single lam 1) := by
  have := P.finite_weylGroup_of_base b
  have := Fintype.ofFinite P.weylGroup
  exact (isRegular_weylDenominator P b).left
    ((weylDenominator_mul_formalCharacter_crystal hlam).trans
      (weylDenominator_mul_prod_map_demazureOperator P b hω hdesc _).symm)

/-- *The longest Demazure character on lattice weights*: for a dominant weight $`\lambda` and a
reduced word {lean}`ω` of the longest element $`w_0`, summing $`e^{wt \pi}` over the
Lakshmibai–Seshadri paths $`\pi` of shape $`\lambda` gives
$`\sum_\pi e^{\operatorname{wt} \pi} = D_{w_0}(e^\lambda)`. -/
theorem finsum_single_weight_eq_prod_map_demazureOperator_single :
    ∑ᶠ π : LSPath P b lam, AddMonoidAlgebra.single π.weight (1 : ℤ) =
      (ω.map fun i : b.support ↦ P.demazureOperator i).prod (AddMonoidAlgebra.single lam 1) := by
  have := finite hlam
  have := Fintype.ofFinite (LSPath P b lam)
  rw [finsum_single_weight_eq_formalCharacter_crystal hlam,
    formalCharacter_crystal_eq_prod_map_demazureOperator_single hlam hω hdesc]

/-- *Weight multiplicities of the longest Demazure character*: for a dominant weight $`\lambda` and
a reduced word {lean}`ω` of the longest element $`w_0`, the coefficient of $`e^{\nu}` in
$`D_{w_0}(e^\lambda)` is the number of Lakshmibai–Seshadri paths of shape $`\lambda` and weight
{lean}`ν`. In particular it is nonnegative. -/
theorem coeff_prod_map_demazureOperator_single_eq_natCard (ν : X) :
    ((ω.map fun i : b.support ↦ P.demazureOperator i).prod
        (AddMonoidAlgebra.single lam 1)).coeff ν =
      (Nat.card {π : LSPath P b lam // π.weight = ν} : ℤ) := by
  have := finite hlam
  have := Fintype.ofFinite (LSPath P b lam)
  rw [← formalCharacter_crystal_eq_prod_map_demazureOperator_single hlam hω hdesc,
    NormalCrystal.coeff_formalCharacter]
  simp only [crystal_wt]

end TauCeti.LSPath
