/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Power endomorphisms of $`\mathbb{G}_m` and the ring map
$`\mathbb{Z} \to \operatorname{End}(\mathbb{G}_m)`

{module}`TauCeti.Algebra.AlgebraicGroup.Cocharacter` introduces, for the multiplicative group
$`\mathbb{G}_m = D(\operatorname{Multiplicative}(\mathbb{Z}))`, the $`n`th power endomorphism
{name (full := TauCeti.DiagonalizableGroup.powEnd)}`DiagonalizableGroup.powEnd` $`n`, defined
through the diagonalizable-group functoriality as the character of $`\mathbb{G}_m` at the generator
power {forward_lean}`Multiplicative.ofAdd n`. It records that these power endomorphisms compose by
multiplying exponents ({name (full := TauCeti.DiagonalizableGroup.powEnd_comp)}`powEnd_comp`) with
$`\operatorname{powEnd}(1) = \operatorname{id}`
({name (full := TauCeti.DiagonalizableGroup.powEnd_one)}`powEnd_one`) — the multiplicative half of
the ring $`\operatorname{End}(\mathbb{G}_m) \cong \mathbb{Z}` "on the level of power maps".

This file completes that picture. The key bridge is that the abstractly-defined endomorphism
$`\operatorname{powEnd}(z)` acts on the convolution group of points as the genuine $`z`th power map:
$`\operatorname{powEnd}(z, f) = f^z`
({forward (full := TauCeti.DiagonalizableGroup.powEnd_apply)}`DiagonalizableGroup.powEnd_apply`).
From this the remaining ring structure follows: $`\operatorname{powEnd}(0)` is the trivial
homomorphism ({forward (full := TauCeti.DiagonalizableGroup.powEnd_zero)}`powEnd_zero`), the
exponent-additive law
$`\operatorname{powEnd}(a + b) = \operatorname{powEnd}(a) \cdot \operatorname{powEnd}(b)` holds for
the pointwise product of endomorphisms
({forward (full := TauCeti.DiagonalizableGroup.powEnd_add)}`powEnd_add`), and
$`\operatorname{powEnd}(-a)` inverts pointwise
({forward (full := TauCeti.DiagonalizableGroup.powEnd_neg)}`powEnd_neg`). Passing to additive
notation on the abelian group of $`\mathbb{G}_m`-points, the family realizes the canonical integer
action
({forward (full := TauCeti.DiagonalizableGroup.toAdditive_powEnd_eq_intCast)}`toAdditive_powEnd_eq_intCast`),
i.e. the power endomorphisms are the power-map realization of Mathlib's canonical ring homomorphism
{name}`Int.castRingHom` into $`\operatorname{End}(\mathbb{G}_m(A))`. On the group of points of a
_fixed_ algebra $`A` this map need not be injective (for instance when $`A^x` has finite exponent),
so it is honestly only a ring homomorphism, not an isomorphism.

The power-map description also reads off the character–cocharacter pairing directly: composing a
character $`m` after a cocharacter $`\psi` of $`D(M)` raises a $`\mathbb{G}_m`-point to the
$`\langle m, \psi\rangle` power
({forward (full := TauCeti.DiagonalizableGroup.charPoints_cocharPoints_apply)}`DiagonalizableGroup.charPoints_cocharPoints_apply`).

## Main results

* {forward}`TauCeti.DiagonalizableGroup.powEnd_apply`: $`\operatorname{powEnd}(z, f) = f^z`, the
  power endomorphism as the genuine power map on the convolution group of points.
* {forward}`TauCeti.DiagonalizableGroup.powEnd_zero`,
  {forward}`TauCeti.DiagonalizableGroup.powEnd_add`,
  {forward}`TauCeti.DiagonalizableGroup.powEnd_neg`: the additive-in-the-exponent structure of the
  power endomorphisms, complementing the existing multiplicative
  {name (full := TauCeti.DiagonalizableGroup.powEnd_comp)}`powEnd_comp` /
  {name (full := TauCeti.DiagonalizableGroup.powEnd_one)}`powEnd_one`.
* {forward}`TauCeti.DiagonalizableGroup.toAdditive_powEnd_eq_intCast`: the additive form of
  $`\operatorname{powEnd}(z)` is the value of Mathlib's canonical integer ring homomorphism.
* {forward}`TauCeti.DiagonalizableGroup.charPoints_cocharPoints_apply`: the character–cocharacter
  pairing is the exponent of the power map obtained by composing a character after a cocharacter.

## References

The power endomorphism
{name (full := TauCeti.DiagonalizableGroup.powEnd)}`DiagonalizableGroup.powEnd`, the
$`\mathbb{G}_m`-points extensionality
{name (full := TauCeti.DiagonalizableGroup.pointsMulEquiv_ext)}`DiagonalizableGroup.pointsMulEquiv_ext`,
and the character–cocharacter pairing are Tau Ceti's
{module}`TauCeti.Algebra.AlgebraicGroup.Cocharacter`. The additive reinterpretation
{name}`MonoidHom.toAdditive` and {name}`ofMul_zpow` are Mathlib's.
-/

public section

open WithConv

namespace TauCeti

universe u v w

namespace DiagonalizableGroup

variable {R : Type u} {A : Type v} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The convolution group structure on the points of $`\mathbb{G}_m`. -/
noncomputable local instance multiplicativeGroupPointsCommGroup :
    CommGroup (WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :=
  AlgHom.convCommGroupOfSemiring

/-- *The power endomorphism is the power map.* The {lean}`z`th power endomorphism of
$`\mathbb{G}_m = D(\operatorname{Multiplicative}(\mathbb{Z}))`, defined through the
diagonalizable-group functoriality, acts on the convolution group of points as the genuine
{lean}`z`th power $`f \mapsto f^z`. -/
@[simp]
theorem powEnd_apply (z : ℤ) (f : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
    powEnd z f = f ^ z := by
  apply pointsMulEquiv_ext
  rw [pointsMulEquiv_powEnd, map_zpow, MonoidHom.zpow_apply]

/-- The zeroth power endomorphism is the trivial homomorphism. This is the additive unit of the
endomorphism ring, complementing {name}`powEnd_one` (its multiplicative unit). -/
@[simp]
theorem powEnd_zero :
    powEnd (R := R) (A := A) 0 = 1 := by
  ext f
  rw [powEnd_apply, zpow_zero, MonoidHom.one_apply]

/-- *Power endomorphisms add exponents under the pointwise product.* In the abelian group of
endomorphisms of $`\mathbb{G}_m` (pointwise multiplication of homomorphisms into the commutative
group of points),
$`\operatorname{powEnd}(a + b) = \operatorname{powEnd}(a) \cdot \operatorname{powEnd}(b)`. This is
the addition of the endomorphism ring $`\operatorname{End}(\mathbb{G}_m) \cong \mathbb{Z}`,
complementing the multiplication {name}`powEnd_comp`. -/
@[simp]
theorem powEnd_add (a b : ℤ) :
    powEnd (R := R) (A := A) (a + b) = powEnd a * powEnd b := by
  ext f
  rw [MonoidHom.mul_apply, powEnd_apply, powEnd_apply, powEnd_apply, zpow_add]

/-- The power endomorphism of a negated exponent is the pointwise inverse endomorphism:
$`\operatorname{powEnd}(-a)` sends a point to the inverse of its image under
$`\operatorname{powEnd}(a)`. -/
@[simp]
theorem powEnd_neg (a : ℤ) :
    powEnd (R := R) (A := A) (-a) = (powEnd (R := R) (A := A) a)⁻¹ := by
  ext f
  simp [powEnd_apply]

/-- *The power endomorphism is the canonical integer action.* The additive form of
$`\operatorname{powEnd}(z)` is the canonical integer endomorphism. Together with
{name}`powEnd_zero`, {name}`powEnd_one`, {name}`powEnd_add`, and {name}`powEnd_comp`, this exhibits
{lean}`fun z : ℤ ↦ powEnd (R := R) (A := A) z` as the power-endomorphism realization of the
canonical ring homomorphism {name}`Int.castRingHom` into $`\operatorname{End}(\mathbb{G}_m(A))`; on
a fixed algebra {lean}`A` this map need not be injective, for example when $`A^x` has finite
exponent. -/
@[simp]
theorem toAdditive_powEnd_eq_intCast (z : ℤ) :
    MonoidHom.toAdditive (powEnd (R := R) (A := A) z) =
      Int.castRingHom
        (AddMonoid.End (Additive (WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)))) z := by
  apply AddMonoidHom.ext
  intro a
  rw [MonoidHom.toAdditive_apply_apply, powEnd_apply, ofMul_zpow, ofMul_toMul]
  exact (AddMonoid.End.intCast_apply z a).symm

variable {M : Type w} [CommGroup M]

/-- *The character–cocharacter pairing is the exponent of a power map.* For a character $`m : M` and
a cocharacter {lean}`ψ : M →* Multiplicative ℤ` of the diagonalizable group $`D(M)`, composing the
character after the cocharacter raises a $`\mathbb{G}_m`-point to the $`\langle m, \psi\rangle`
power, where $`\langle m, \psi\rangle = \operatorname{pairing}(m, \psi)`. This is the pointwise form
of {name}`charPoints_comp_cocharPoints`, reading the pairing off as the power to which the composite
endomorphism raises a point. -/
@[simp]
theorem charPoints_cocharPoints_apply (m : M) (ψ : M →* Multiplicative ℤ)
    (f : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
    charPoints (R := R) (A := A) m (cocharPoints ψ f) = f ^ pairing m ψ := by
  have h := DFunLike.congr_fun (charPoints_comp_cocharPoints (R := R) (A := A) m ψ) f
  rw [MonoidHom.comp_apply] at h
  rw [h, powEnd_apply]

end DiagonalizableGroup

end TauCeti
