/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Defs
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonalizable group and its character functor of points

For a commutative group $`G`, the group algebra $`R[G]` is a commutative Hopf algebra in which every
group element $`g` is group-like
($`\Delta(\operatorname{single}(g, 1)) = \operatorname{single}(g, 1) \otimes \operatorname{single}(g, 1)`,
$`\varepsilon(\operatorname{single}(g, 1)) = 1`, antipode
$`\operatorname{single}(g, 1) \mapsto \operatorname{single}(g^{-1}, 1)`). The associated affine
group scheme $`\operatorname{Spec} R[G]` is the _diagonalizable group_ $`D(G)`.

This file records the functor-of-points calculation for $`D(G)`: for every commutative $`R`-algebra
$`A`, the convolution group of $`R`-algebra homomorphisms from $`R[G]` to $`A` is the *character
group* $`\operatorname{Hom}(G, A^\times)` of monoid homomorphisms from $`G` to $`A^\times`, with
convolution corresponding to the pointwise product of characters. A point $`f` is sent to the
character $`g \mapsto f(\operatorname{single}(g, 1))` (a unit of $`A` with inverse
$`f(\operatorname{single}(g^{-1}, 1))`), and a character $`\chi` is sent to the algebra map
extending it via {name}`MonoidAlgebra.lift`.

Specializing to {forward_lean}`G = Multiplicative ℤ` recovers the multiplicative group
$`\mathbb{G}_m` on the group-algebra presentation $`R[\operatorname{Multiplicative}(\mathbb{Z})]`. A
character is determined by its value on the generator. For an algebra map, this unit agrees with the
one read by {name}`TauCeti.laurentEvalEquiv` from {module}`TauCeti.Algebra.Polynomial.Laurent.Basic`
after precomposition by {name}`AddMonoidAlgebra.toMultiplicativeAlgEquiv`.

## Main definitions

* {name}`TauCeti.DiagonalizableGroup.point`: the $`R[G]`-point extending a character of $`G` (from
  {module}`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Defs`).
* {forward}`TauCeti.DiagonalizableGroup.charOfPoint`: the character of $`G` read off from a point.
* {forward}`TauCeti.DiagonalizableGroup.pointEquiv`: algebra maps from $`R[G]` to $`A` are
  equivalent to characters $`\operatorname{Hom}(G, A^\times)` of monoid homomorphisms from $`G` to
  $`A^\times`.
* {forward}`TauCeti.DiagonalizableGroup.pointsMulEquiv`: the same equivalence as a multiplicative
  equivalence from the convolution group of points to the character group.
* {forward}`TauCeti.DiagonalizableGroup.charOfPoint_ofAdd_one`: the bridge from the
  {forward_lean}`G = Multiplicative ℤ` specialization to the Laurent evaluation equivalence
  {name}`TauCeti.laurentEvalEquiv`.

## References

The Hopf algebra structure on a group algebra is Mathlib's
{module}`Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra` (with the bialgebra structure of Amelia
Livingston's monoid-algebra formalization), and {name}`MonoidAlgebra.lift` is its universal
property. The convolution group of points and its antipode-driven inverse are Tau Ceti's
{module}`TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints`, built on the Mathlib convolution monoid of
Yaël Dillies, Michał Mrugała and Yunzhou Xie.
-/

public section

open WithConv

namespace TauCeti

universe u v w

namespace DiagonalizableGroup

variable {R : Type u} {A : Type v} {G : Type w}
variable [CommSemiring R] [CommSemiring A] [Algebra R A] [CommGroup G]

/-- The character of {lean}`G` read off from an $`R[G]`-point: it sends $`g` to the unit
$`f(\operatorname{single}(g, 1))` of {lean}`A`, whose inverse is
$`f(\operatorname{single}(g^{-1}, 1))`. It is the monoid hom
{lean}`(MonoidAlgebra.lift R A G).symm f : G →* A` made unit-valued through
{name}`MonoidHom.toHomUnits`, using that {lean}`G` is a group. -/
@[expose] noncomputable def charOfPoint (f : MonoidAlgebra R G →ₐ[R] A) : G →* Aˣ :=
  ((MonoidAlgebra.lift R A G).symm f).toHomUnits

/-- The character read off from a point sends {lean}`g` to the value of the point on
{lean}`MonoidAlgebra.single g (1 : R)`.
-/
@[simp]
theorem charOfPoint_apply_coe (f : MonoidAlgebra R G →ₐ[R] A) (g : G) :
    (charOfPoint f g : A) = f (MonoidAlgebra.single g 1) :=
  rfl

/-- The inverse of the unit {lean}`charOfPoint f g` is the value of the point on
{lean}`MonoidAlgebra.single g⁻¹ (1 : R)`. -/
@[simp]
theorem charOfPoint_apply_inv_coe (f : MonoidAlgebra R G →ₐ[R] A) (g : G) :
    (↑(charOfPoint f g)⁻¹ : A) = f (MonoidAlgebra.single g⁻¹ 1) :=
  (congrArg (fun u : Aˣ => (u : A)) ((charOfPoint f).map_inv g)).symm.trans
    (charOfPoint_apply_coe f g⁻¹)

/-- Reading off the character of the point of {lean}`χ` recovers {lean}`χ`. -/
@[simp]
theorem charOfPoint_point (χ : G →* Aˣ) :
    charOfPoint (point (R := R) χ) = χ := by
  ext g
  rw [charOfPoint_apply_coe, point_single_one]

/-- The point of the character read off from {lean}`f` recovers {lean}`f`. -/
@[simp]
theorem point_charOfPoint (f : MonoidAlgebra R G →ₐ[R] A) :
    point (R := R) (charOfPoint f) = f := by
  apply MonoidAlgebra.algHom_ext
  · intro g
    rw [point_single_one, charOfPoint_apply_coe]
  · ext

/-- Algebra maps out of $`R[G]` are the same as characters {lean}`G →* Aˣ` of {lean}`G`. -/
@[expose] noncomputable def pointEquiv : (MonoidAlgebra R G →ₐ[R] A) ≃ (G →* Aˣ) :=
  (MonoidAlgebra.lift R A G).symm.trans MonoidHom.toHomUnitsMulEquiv.toEquiv

/-- The equivalence sends a point to the character read off from it. -/
@[simp]
theorem pointEquiv_apply (f : MonoidAlgebra R G →ₐ[R] A) :
    pointEquiv (R := R) (A := A) (G := G) f = charOfPoint f :=
  rfl

/-- The inverse equivalence sends a character to the point extending it. -/
@[simp]
theorem pointEquiv_symm_apply (χ : G →* Aˣ) :
    (pointEquiv (R := R) (A := A) (G := G)).symm χ = point χ :=
  (pointEquiv (R := R) (A := A) (G := G)).symm_apply_eq.mpr (charOfPoint_point χ).symm

/-- Reading off characters turns the convolution product of points into the pointwise
product of characters. -/
@[simp]
theorem charOfPoint_convMul (f g : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    charOfPoint ((f * g).ofConv) = charOfPoint f.ofConv * charOfPoint g.ofConv := by
  ext x
  rw [charOfPoint_apply_coe, MonoidHom.mul_apply, Units.val_mul, charOfPoint_apply_coe,
    charOfPoint_apply_coe, MonoidAlgebra.convMul_algHom_single_one]

variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- Reading off characters is natural in the value algebra: post-composing a point with an
{lean}`R`-algebra map sends the associated character through the induced map on units. -/
theorem charOfPoint_mapValue (φ : A →ₐ[R] B)
    (f : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    charOfPoint ((AlgHom.mapValue (H := MonoidAlgebra R G) φ f).ofConv) =
      (Units.map φ.toMonoidHom).comp (charOfPoint f.ofConv) := by
  ext x
  simp

/-- The functor of points of the diagonalizable group $`D(G)` is the character group
{lean}`G →* Aˣ`.

The source is the convolution group of {lean}`R`-algebra maps out of $`R[G]`; the target is the
group of characters of {lean}`G` valued in the units of {lean}`A`, under pointwise multiplication.
-/
@[expose] noncomputable def pointsMulEquiv : WithConv (MonoidAlgebra R G →ₐ[R] A) ≃* (G →* Aˣ) where
  toFun f := charOfPoint f.ofConv
  invFun χ := toConv (point (R := R) χ)
  left_inv f := congrArg toConv (point_charOfPoint f.ofConv)
  right_inv := charOfPoint_point
  map_mul' := charOfPoint_convMul

/-- The multiplicative equivalence sends a convolution point to the character read off from it. -/
@[simp]
theorem pointsMulEquiv_apply (f : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := A) (G := G) f = charOfPoint f.ofConv :=
  rfl

/-- The multiplicative point equivalence is natural in the value algebra. -/
theorem pointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (f : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := B) (G := G)
        (AlgHom.mapValue (H := MonoidAlgebra R G) φ f) =
      (Units.map φ.toMonoidHom).comp
        (pointsMulEquiv (R := R) (A := A) (G := G) f) := by
  rw [pointsMulEquiv_apply, pointsMulEquiv_apply, charOfPoint_mapValue]

/-- The inverse multiplicative equivalence sends a character to the point extending it. -/
@[simp]
theorem pointsMulEquiv_symm_apply (χ : G →* Aˣ) :
    (pointsMulEquiv (R := R) (A := A) (G := G)).symm χ = toConv (point χ) :=
  rfl

/-! ### The multiplicative group $`\mathbb{G}_m` as $`D(\operatorname{Multiplicative}(\mathbb{Z}))`

Specializing to {forward_lean}`G = Multiplicative ℤ` recovers the multiplicative group on the
group-algebra presentation $`R[\operatorname{Multiplicative}(\mathbb{Z})]`. The equivalence
{name}`TauCeti.laurentEvalEquiv` in {module}`TauCeti.Algebra.Polynomial.Laurent.Basic` identifies
Laurent algebra maps with units. The theorem below compares these presentations through
{name}`AddMonoidAlgebra.toMultiplicativeAlgEquiv`. -/

/-- Evaluating {name}`AddMonoidAlgebra.toMultiplicativeAlgEquiv` on the Laurent generator
{lean}`(LaurentPolynomial.T n : LaurentPolynomial R)`: it sends
{lean}`(LaurentPolynomial.T n : LaurentPolynomial R)` to the group-like
{lean}`MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : R)` of
$`R[\operatorname{Multiplicative}(\mathbb{Z})]`. -/
private theorem toMultiplicativeAlgEquiv_T (n : ℤ) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := R) R ℤ (LaurentPolynomial.T n) =
      MonoidAlgebra.single (Multiplicative.ofAdd n) 1 := by
  simp only [AddMonoidAlgebra.toMultiplicativeAlgEquiv, AlgEquiv.coe_mk,
    AddMonoidAlgebra.toMultiplicative, Equiv.coe_fn_mk, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single, MonoidAlgebra.ofCoeff_single]

/-- Reading the unit from a $`D(\operatorname{Multiplicative}(\mathbb{Z}))`-point at
{lean}`MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : R)` agrees with the inverse of
{name}`TauCeti.laurentEvalEquiv` after precomposition by
{name}`AddMonoidAlgebra.toMultiplicativeAlgEquiv`. -/
theorem charOfPoint_ofAdd_one
    (f : MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) :
    charOfPoint f (Multiplicative.ofAdd 1) =
      laurentEvalEquiv.symm
        (f.comp (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := R) R ℤ).toAlgHom) := by
  ext
  rw [charOfPoint_apply_coe, laurentEvalEquiv_symm_apply, AlgHom.comp_apply]
  congr 1
  exact (toMultiplicativeAlgEquiv_T 1).symm

end DiagonalizableGroup

end TauCeti
