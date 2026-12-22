/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters, cocharacters, and their pairing for the diagonalizable group

{module}`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Basic` computes the functor of points of
the diagonalizable group $`D(M) = \operatorname{Spec} R[M]`, and
{module}`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality` records its contravariant
functoriality {name (full := TauCeti.DiagonalizableGroup.pointsMap)}`DiagonalizableGroup.pointsMap`.
This file uses that functoriality to build the *character lattice $`X\cdot(D(M))`, the cocharacter
lattice $`X_*(D(M))`, and their pairing* into the endomorphism lattice of the multiplicative group,
all realized on the functor of points.

Throughout, the multiplicative group is
$`\mathbb{G}_m = D(\operatorname{Multiplicative}(\mathbb{Z}))` in its group-algebra presentation, so
its $`A`-points are the units $`A^x` (its character group the monoid homomorphisms from
$`\operatorname{Multiplicative}(\mathbb{Z})` to $`A^\times` being determined by the value on the
generator, Mathlib's {name}`MonoidHom.apply_mint`). Its Laurent-polynomial points-to-units
equivalence is {name}`TauCeti.laurentEvalEquiv` from
{module}`TauCeti.Algebra.Polynomial.Laurent.Basic`, matched to this presentation by
{name}`TauCeti.DiagonalizableGroup.charOfPoint_ofAdd_one`.

* A *character* of $`D(M)` is an element $`m : M`, giving the homomorphism of group functors
  $`D(M) \to \mathbb{G}_m` whose action on points is evaluation of a character $`\chi` from $`M` to
  $`A^\times` (a monoid homomorphism) at $`m`.
* A *cocharacter* of $`D(M)` is a monoid homomorphism
  $`\psi : M \to \operatorname{Multiplicative}(\mathbb{Z})`, giving the homomorphism of group
  functors $`\mathbb{G}_m \to D(M)`; on points it sends a unit $`u` to the character
  $`m \mapsto u^{\operatorname{toAdd}(\psi(m))}`.
* The *$`n`-th power endomorphism* {forward (full := TauCeti.DiagonalizableGroup.powEnd)}`powEnd`
  $`n` of $`\mathbb{G}_m` acts as $`u \mapsto u^n` on points; power endomorphisms compose by
  multiplication of exponents
  ({forward (full := TauCeti.DiagonalizableGroup.powEnd_comp)}`powEnd_comp`,
  {forward (full := TauCeti.DiagonalizableGroup.powEnd_one)}`powEnd_one`), which is the ring
  $`\operatorname{End}(\mathbb{G}_m) \cong \mathbb{Z}` on the level of power maps.
* The *pairing* $`\langle m, \psi\rangle = \operatorname{toAdd}(\psi(m)) \in \mathbb{Z}` is realized
  as the composite endomorphism
  $`\operatorname{character}(m) \circ \operatorname{cocharacter}(\psi) = \operatorname{powEnd}(\langle m, \psi\rangle)`
  of $`\mathbb{G}_m`
  ({forward (full := TauCeti.DiagonalizableGroup.charPoints_comp_cocharPoints)}`charPoints_comp_cocharPoints`).
  For {forward_lean}`M = Multiplicative ℤ`, so
  $`X^*(\mathbb{G}_m) = X_*(\mathbb{G}_m) = \mathbb{Z}`, the pairing is multiplication
  ({forward (full := TauCeti.DiagonalizableGroup.pairing_ofAdd)}`pairing_ofAdd`): the rank-$`1` root
  datum input.

## Main declarations

* {forward}`TauCeti.DiagonalizableGroup.charPoints`: the character of $`D(M)` at $`m : M`, on
  points.
* {forward}`TauCeti.DiagonalizableGroup.cocharPoints`: the cocharacter of $`D(M)` at $`\psi`, on
  points.
* {forward}`TauCeti.DiagonalizableGroup.powEnd`: the $`n`-th power endomorphism of $`\mathbb{G}_m`,
  on points.
* {forward}`TauCeti.DiagonalizableGroup.pairing`: the character–cocharacter pairing
  $`\langle m, \psi\rangle : \mathbb{Z}`.
* {forward}`TauCeti.DiagonalizableGroup.charPoints_comp_cocharPoints`: the pairing is realized as
  the composite endomorphism
  $`\operatorname{character}(m) \circ \operatorname{cocharacter}(\psi) = \operatorname{powEnd}(\langle m, \psi\rangle)`.

## See also

* {module}`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality`: contravariant points
  functoriality
  {name (full := TauCeti.DiagonalizableGroup.pointsMap)}`DiagonalizableGroup.pointsMap`.
* {module}`Mathlib.Data.Int.Cast.Lemmas`: the one-generator universal property {name}`zpowersHom`
  and {name}`MonoidHom.apply_mint`.
-/

public section

open WithConv

namespace TauCeti

universe u v w

namespace DiagonalizableGroup

variable {R : Type u} {A : Type v} {M : Type w}
variable [CommSemiring R] [CommSemiring A] [Algebra R A] [CommGroup M]

/-- Composing the generator-{lean}`Multiplicative.ofAdd b` power homomorphism after the
generator-{lean}`Multiplicative.ofAdd a` one multiplies exponents. -/
private theorem zpowersHom_ofAdd_comp (a b : ℤ) :
    (zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd b)).comp
        (zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd a)) =
      zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd (a * b)) := by
  apply MonoidHom.ext_mint
  simp only [MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rw [← ofAdd_zsmul, smul_eq_mul]

/-! ### Characters -/

/-- *The character of $`D(M)` attached to an element $`m : M`, on points.* As a homomorphism of
group functors $`D(M) \to \mathbb{G}_m`, it is induced (contravariantly) by the generator
homomorphism {lean}`zpowersHom M m : Multiplicative ℤ →* M`, $`\operatorname{ofAdd}(1) \mapsto m`.
-/
noncomputable def charPoints (m : M) :
    WithConv (MonoidAlgebra R M →ₐ[R] A) →*
      WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) :=
  pointsMap (zpowersHom M m)

/-- *A character acts on points by evaluation.* Reading the resulting $`\mathbb{G}_m`-point on the
generator gives the value of the original character $`\chi` from $`M` to $`A^\times` (a monoid
homomorphism) at {lean}`m`. -/
theorem pointsMulEquiv_charPoints (m : M) (f : WithConv (MonoidAlgebra R M →ₐ[R] A)) :
    pointsMulEquiv (charPoints (R := R) (A := A) m f) (Multiplicative.ofAdd 1) =
      pointsMulEquiv f m := by
  rw [charPoints, pointsMulEquiv_pointsMap, MonoidHom.comp_apply, zpowersHom_apply,
    toAdd_ofAdd, zpow_one]

/-! ### Cocharacters -/

/-- *The cocharacter of $`D(M)` attached to a homomorphism {lean}`ψ : M →* Multiplicative ℤ`, on
points.* As a homomorphism of group functors $`\mathbb{G}_m \to D(M)`, it is induced
(contravariantly) by {lean}`ψ`. -/
noncomputable def cocharPoints (ψ : M →* Multiplicative ℤ) :
    WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) →*
      WithConv (MonoidAlgebra R M →ₐ[R] A) :=
  pointsMap ψ

/-- *A cocharacter acts on points by a power character.* The $`\mathbb{G}_m`-point with generator
value $`u` is sent to the character $`m \mapsto u^{\operatorname{toAdd}(\psi(m))}`. -/
theorem pointsMulEquiv_cocharPoints (ψ : M →* Multiplicative ℤ)
    (f : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) (m : M) :
    pointsMulEquiv (cocharPoints (R := R) (A := A) ψ f) m =
      pointsMulEquiv f (Multiplicative.ofAdd 1) ^ (ψ m).toAdd := by
  rw [cocharPoints, pointsMulEquiv_pointsMap, MonoidHom.comp_apply, MonoidHom.apply_mint]

/-! ### Power endomorphisms of $`\mathbb{G}_m` -/

/-- *Extensionality for $`\mathbb{G}_m = D(\operatorname{Multiplicative}(\mathbb{Z}))` points.* Two
points are equal once they read off the same unit on the group-algebra generator
{lean}`Multiplicative.ofAdd 1`: a character of {lean}`Multiplicative ℤ` is determined by its value
at the generator ({name}`MonoidHom.ext_mint`), and points are equivalent to characters. -/
@[ext]
theorem pointsMulEquiv_ext {f g : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)}
    (h : pointsMulEquiv f (Multiplicative.ofAdd (1 : ℤ)) =
        pointsMulEquiv g (Multiplicative.ofAdd (1 : ℤ))) :
    f = g :=
  (pointsMulEquiv (R := R) (A := A) (G := Multiplicative ℤ)).injective (MonoidHom.ext_mint h)

/-- *The {lean}`n`-th power endomorphism of $`\mathbb{G}_m`, on points.* Because
$`\mathbb{G}_m = D(\operatorname{Multiplicative}(\mathbb{Z}))`, this is exactly the character of
$`\mathbb{G}_m` at the generator power {lean}`Multiplicative.ofAdd n`
({lean}`charPoints (R := R) (A := A) (Multiplicative.ofAdd n)`, recorded by
{forward}`powEnd_eq_charPoints`); on points it acts as $`u \mapsto u^n`. -/
noncomputable def powEnd (n : ℤ) :
    WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) →*
      WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) :=
  charPoints (Multiplicative.ofAdd n)

/-- The {lean}`n`-th power endomorphism of $`\mathbb{G}_m` is the character of $`\mathbb{G}_m` at
{lean}`Multiplicative.ofAdd n`. -/
theorem powEnd_eq_charPoints (n : ℤ) :
    powEnd (R := R) (A := A) n = charPoints (Multiplicative.ofAdd n) := by
  rw [powEnd]

/-- *The power endomorphism acts as $`u \mapsto u^n` on points.* -/
theorem pointsMulEquiv_powEnd (n : ℤ)
    (f : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
    pointsMulEquiv (powEnd (R := R) (A := A) n f) (Multiplicative.ofAdd 1) =
      pointsMulEquiv f (Multiplicative.ofAdd 1) ^ n := by
  rw [powEnd_eq_charPoints, pointsMulEquiv_charPoints, MonoidHom.apply_mint, toAdd_ofAdd]

/-- The first power endomorphism is the identity. -/
@[simp]
theorem powEnd_one : powEnd (R := R) (A := A) 1 = MonoidHom.id _ := by
  unfold powEnd charPoints
  rw [show zpowersHom (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) = MonoidHom.id _ from
    MonoidHom.ext_mint (by simp), pointsMap_id]

/-- *Power endomorphisms compose by multiplying exponents:*
{lean}`(powEnd (R := R) (A := A) a) ∘ powEnd b = powEnd (a*b)`. This is the multiplication of the
endomorphism ring $`\operatorname{End}(\mathbb{G}_m) \cong \mathbb{Z}` on power maps. -/
theorem powEnd_comp (a b : ℤ) :
    (powEnd (R := R) (A := A) a).comp (powEnd b) = powEnd (a * b) := by
  unfold powEnd charPoints
  rw [← pointsMap_comp, zpowersHom_ofAdd_comp]

/-! ### The character–cocharacter pairing -/

/-- *The character–cocharacter pairing $`\langle m, \psi\rangle : \mathbb{Z}`* of a character
$`m : M` of $`D(M)` with a cocharacter {lean}`ψ : M →* Multiplicative ℤ`. -/
def pairing (m : M) (ψ : M →* Multiplicative ℤ) : ℤ :=
  (ψ m).toAdd

/-- The pairing $`\langle m, \psi\rangle` is the integer {lean}`(ψ m).toAdd`. -/
theorem pairing_def (m : M) (ψ : M →* Multiplicative ℤ) : pairing m ψ = (ψ m).toAdd := by
  rw [pairing]

/-- The pairing is additive in the character:
$`\langle m \cdot m', \psi\rangle = \langle m, \psi\rangle + \langle m', \psi\rangle`. -/
@[simp]
theorem pairing_mul_left (m m' : M) (ψ : M →* Multiplicative ℤ) :
    pairing (m * m') ψ = pairing m ψ + pairing m' ψ := by
  simp only [pairing_def, map_mul, toAdd_mul]

/-- The pairing vanishes on the identity character: $`\langle1, \psi\rangle = 0`. -/
@[simp]
theorem pairing_one_left (ψ : M →* Multiplicative ℤ) : pairing (1 : M) ψ = 0 := by
  simp only [pairing_def, map_one, toAdd_one]

/-- The pairing is $`\mathbb{Z}`-linear in the character:
$`\langle m^n, \psi\rangle = n \cdot \langle m, \psi\rangle`. -/
@[simp]
theorem pairing_zpow_left (m : M) (n : ℤ) (ψ : M →* Multiplicative ℤ) :
    pairing (m ^ n) ψ = n * pairing m ψ := by
  simp only [pairing_def, map_zpow, toAdd_zpow, smul_eq_mul]

/-- The pairing is additive in the cocharacter:
$`\langle m, \psi \cdot \psi'\rangle = \langle m, \psi\rangle + \langle m, \psi'\rangle`. -/
@[simp]
theorem pairing_mul_right (m : M) (ψ ψ' : M →* Multiplicative ℤ) :
    pairing m (ψ * ψ') = pairing m ψ + pairing m ψ' := by
  simp only [pairing_def, MonoidHom.mul_apply, toAdd_mul]

/-- The pairing negates under inverting the cocharacter:
$`\langle m, \psi^{-1}\rangle = -\langle m, \psi\rangle`. -/
@[simp]
theorem pairing_inv_right (m : M) (ψ : M →* Multiplicative ℤ) :
    pairing m ψ⁻¹ = -pairing m ψ := by
  simp only [pairing_def, MonoidHom.inv_apply, toAdd_inv]

/-- The pairing vanishes on the identity cocharacter: $`\langle m, 1\rangle = 0`. -/
@[simp]
theorem pairing_one_right (m : M) : pairing m (1 : M →* Multiplicative ℤ) = 0 := by
  simp only [pairing_def, MonoidHom.one_apply, toAdd_one]

/-- *The pairing is realized as a power endomorphism of $`\mathbb{G}_m`.* Composing the character
{lean}`m` after the cocharacter {lean}`ψ` is the $`\langle m, \psi\rangle`-power endomorphism of
$`\mathbb{G}_m`, so on points it is $`u \mapsto u^{\langle m, \psi\rangle}`. This realizes the
character–cocharacter pairing $`X^*(D(M)) \times X_*(D(M)) \to \operatorname{End}(\mathbb{G}_m)`,
valued in the power endomorphisms (the ring $`\operatorname{End}(\mathbb{G}_m) \cong \mathbb{Z}` on
the level of power maps). -/
theorem charPoints_comp_cocharPoints (m : M) (ψ : M →* Multiplicative ℤ) :
    (charPoints (R := R) (A := A) m).comp (cocharPoints ψ) = powEnd (pairing m ψ) := by
  unfold charPoints cocharPoints powEnd pairing
  rw [← pointsMap_comp]
  congr 1
  apply MonoidHom.ext_mint
  simp

/-- The pairing evaluated through {name}`charPoints_comp_cocharPoints`: on points, the composite of
the cocharacter {lean}`ψ` and the character {lean}`m` raises a unit to the $`\langle m, \psi\rangle`
power. -/
theorem pointsMulEquiv_charPoints_cocharPoints (m : M) (ψ : M →* Multiplicative ℤ)
    (f : WithConv (MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A)) :
    pointsMulEquiv (charPoints (R := R) (A := A) m (cocharPoints ψ f))
        (Multiplicative.ofAdd 1) =
      pointsMulEquiv f (Multiplicative.ofAdd 1) ^ pairing m ψ := by
  have := DFunLike.congr_fun (charPoints_comp_cocharPoints (R := R) (A := A) m ψ) f
  rw [MonoidHom.comp_apply] at this
  rw [this, pointsMulEquiv_powEnd]

/-- *The rank-$`1` pairing is multiplication.* For
$`\mathbb{G}_m = D(\operatorname{Multiplicative}(\mathbb{Z}))`, with character lattice
$`X\cdot(\mathbb{G}_m) = \mathbb{Z}` (via {name}`Multiplicative.ofAdd`) and cocharacter lattice
$`X_*(\mathbb{G}_m) = \mathbb{Z}` (via
{lean}`fun ψ : Multiplicative ℤ →* Multiplicative ℤ => (ψ (Multiplicative.ofAdd 1)).toAdd`), the
pairing is the product of the two integers. -/
theorem pairing_ofAdd (a : ℤ) (ψ : Multiplicative ℤ →* Multiplicative ℤ) :
    pairing (Multiplicative.ofAdd a) ψ = a * (ψ (Multiplicative.ofAdd 1)).toAdd := by
  rw [pairing, MonoidHom.apply_mint, toAdd_ofAdd, toAdd_zpow, smul_eq_mul]

end DiagonalizableGroup

end TauCeti
