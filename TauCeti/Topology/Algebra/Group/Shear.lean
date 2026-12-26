/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Monoid
public import TauCeti.Topology.Homeomorph.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Shear automorphisms and homeomorphisms of a product

Let $`X` be a topological space and $`G` a group with continuous inversion acting continuously on a
space $`Y`. A continuous map $`c : X \to G` shears the product $`X \times Y`: the map
$`(x, y) \mapsto (x, c x \cdot y)` is a self-homeomorphism of $`X \times Y`
({forward}`TauCeti.prodSMulHomeomorph`, with additive counterpart
{forward}`TauCeti.prodVAddHomeomorph`), with inverse $`(x, y) \mapsto (x, (c x)^{-1} \cdot y)`. It
requires no algebraic structure on $`X`. It is the shear homeomorphism {name}`Homeomorph.prodShear`
of the permutations {name}`MulAction.toPerm` $`(c x)`. For $`G` acting on itself by left
multiplication it is the left-translation shear $`(x, g) \mapsto (x, c x \cdot g)`; for a structure
group acting on the fiber of a trivial bundle it is the change of trivialization given by the
transition map $`c`.

When $`A` is a topological space with a multiplication and a one ({name}`MulOne`), $`B` a
commutative topological group and $`c = \varphi` a continuous homomorphism $`\varphi` from $`A` to
$`B` (a {name}`MonoidHom`), the shear $`(a, b) \mapsto (a, \varphi a \cdot b)` of $`A \times B` is
moreover multiplicative, hence a continuous multiplicative automorphism (a
{name}`ContinuousMulEquiv`), {forward}`MonoidHom.prodShear`. When the multiplication of $`A` is
unital ({name}`MulOneClass`), shears of this form are exactly the continuous multiplicative
automorphisms of $`A \times B` that fix the first coordinate and act on each fiber over $`A` by a
translation of $`B`, so they describe how two splittings of $`G` with $`A \times B` (continuous
multiplicative isomorphisms, {name}`ContinuousMulEquiv`) differ when their transition has this
fiberwise-translation form; for instance, the splittings of the multiplicative group of a local
field attached to two uniformizers differ by a shear.

## Main definitions

* {forward}`TauCeti.prodSMulHomeomorph`: the shear homeomorphism of $`X \times Y` with itself
  (a {name}`Homeomorph`) attached to a continuous map $`c : X \to G` (with additive counterpart
  {forward}`TauCeti.prodVAddHomeomorph`).
* {forward}`MonoidHom.prodShear`: the shear of $`A \times B`, a continuous multiplicative
  automorphism ({name}`ContinuousMulEquiv`), attached to a continuous $`\varphi` from $`A` to $`B`
  (a {name}`MonoidHom`).

## Main results

* {forward}`TauCeti.prodSMulHomeomorph_apply` and {forward}`TauCeti.prodSMulHomeomorph_symm_apply`:
  evaluation of the shear homeomorphism and its inverse on elements.
* {forward}`TauCeti.prodSMulHomeomorph_symm`, {forward}`TauCeti.prodSMulHomeomorph_const_one`, and
  {forward}`TauCeti.prodSMulHomeomorph_trans`: inversion, identity, and composition of shear
  homeomorphisms.
* {forward}`MonoidHom.prodShear_apply` and {forward}`MonoidHom.prodShear_symm_apply`: the
  shear and its inverse on elements.
* {forward}`MonoidHom.prodShear_one`: the shear by the trivial homomorphism is the identity.
* {forward}`MonoidHom.prodShear_trans_prodShear`: shears compose by multiplying the
  homomorphisms.
-/

public section

namespace TauCeti

variable {X G Y : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G] [ContinuousInv G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The *shear homeomorphism* $`(x, y) \mapsto (x, c x \cdot y)` of $`X \times Y` attached to a
continuous map $`c : X \to G` into a group with continuous inversion acting continuously on
{lean}`Y`, with inverse $`(x, y) \mapsto (x, (c x)^{-1} \cdot y)`. It is the shear homeomorphism
{name}`Homeomorph.prodShear` of {name}`Homeomorph.refl` $`X` and the permutations
{name}`MulAction.toPerm` $`(c x)`. For {lean}`G` acting on itself it is the left-translation shear
$`(x, g) \mapsto (x, c x \cdot g)`. -/
@[to_additive prodVAddHomeomorph /-- The *shear homeomorphism* $`(x, y) \mapsto (x, c x +_{v} y)` of
$`X \times Y` attached to a continuous map $`c : X \to G` into an additive group with continuous
negation acting continuously on {lean}`Y`, with inverse $`(x, y) \mapsto (x, -c x +_{v} y)`. It is
the shear homeomorphism {name}`Homeomorph.prodShear` of {name}`Homeomorph.refl` $`X` and the
permutations {name}`AddAction.toPerm` $`(c x)`. For {lean}`G` acting on itself it is the
left-translation shear $`(x, g) \mapsto (x, c x + g)`. -/]
def prodSMulHomeomorph (c : X → G) (hc : Continuous c) : X × Y ≃ₜ X × Y :=
  Homeomorph.prodShear (Homeomorph.refl X) (fun x ↦ MulAction.toPerm (c x))
    ((hc.comp continuous_fst).smul continuous_snd)
    ((hc.comp continuous_fst).inv.smul continuous_snd)

/-- The shear by {lean}`c` sends $`(x, y)` to $`(x, c x \cdot y)`. -/
@[to_additive (attr := simp) prodVAddHomeomorph_apply /-- The shear by {lean}`c` sends $`(x, y)` to
$`(x, c x +_{v} y)`. -/]
theorem prodSMulHomeomorph_apply (c : X → G) (hc : Continuous c) (p : X × Y) :
    prodSMulHomeomorph c hc p = (p.1, c p.1 • p.2) :=
  (rfl)

/-- The inverse of the shear by {lean}`c` sends $`(x, y)` to $`(x, (c x)^{-1} \cdot y)`. -/
@[to_additive (attr := simp) prodVAddHomeomorph_symm_apply /-- The inverse of the shear by {lean}`c`
sends $`(x, y)` to $`(x, -c x +_{v} y)`. -/]
theorem prodSMulHomeomorph_symm_apply (c : X → G) (hc : Continuous c) (p : X × Y) :
    (prodSMulHomeomorph c hc).symm p = (p.1, (c p.1)⁻¹ • p.2) :=
  (rfl)

/-- The inverse of the shear by {lean}`c` is the shear by {lean}`fun x ↦ (c x)⁻¹`. -/
@[to_additive prodVAddHomeomorph_symm /-- The inverse of the shear by {lean}`c` is the shear by
{lean}`fun x ↦ -c x`. -/]
theorem prodSMulHomeomorph_symm (c : X → G) (hc : Continuous c) :
    (prodSMulHomeomorph (Y := Y) c hc).symm = prodSMulHomeomorph (fun x ↦ (c x)⁻¹) hc.inv :=
  Homeomorph.ext fun p ↦ by simp

/-- The shear by the constant map $`1` is the identity homeomorphism. -/
@[to_additive (attr := simp) prodVAddHomeomorph_const_zero /-- The shear by the constant map $`0`
is the identity homeomorphism. -/]
theorem prodSMulHomeomorph_const_one :
    prodSMulHomeomorph (fun _ : X ↦ (1 : G)) continuous_const = Homeomorph.refl (X × Y) :=
  Homeomorph.ext fun p ↦ by simp

/-- Shears compose by pointwise multiplication: shearing by {lean}`c` and then by {lean}`d` is
shearing by {lean}`fun x ↦ d x * c x`. -/
@[to_additive (attr := simp) prodVAddHomeomorph_trans /-- Shears compose by pointwise addition:
shearing by {lean}`c` and then by {lean}`d` is shearing by {lean}`fun x ↦ d x + c x`. -/]
theorem prodSMulHomeomorph_trans [ContinuousMul G] (c d : X → G) (hc : Continuous c)
    (hd : Continuous d) :
    (prodSMulHomeomorph (Y := Y) c hc).trans (prodSMulHomeomorph d hd) =
      prodSMulHomeomorph (fun x ↦ d x * c x) (hd.mul hc) :=
  Homeomorph.ext fun p ↦ by simp [mul_smul]

end TauCeti

namespace MonoidHom

variable {A B : Type*} [TopologicalSpace A] [CommGroup B] [TopologicalSpace B]
  [IsTopologicalGroup B]

section MulOne

variable [MulOne A]

/-- The *shear* of $`A \times B` by a continuous homomorphism {lean}`φ : A →* B` into a commutative
topological group: the continuous multiplicative automorphism
$`(a, b) \mapsto (a, \varphi a \cdot b)`, with inverse
{lean}`fun ((a, b) : A × B) ↦ (a, (φ a)⁻¹ * b)`. Its underlying homeomorphism is the shear
homeomorphism {lean}`(TauCeti.prodSMulHomeomorph φ hφ : A × B ≃ₜ A × B)` of {lean}`B` acting on
itself. -/
def prodShear (φ : A →* B) (hφ : Continuous φ) : A × B ≃ₜ* A × B :=
  .mk' (TauCeti.prodSMulHomeomorph φ hφ) fun p q ↦ by
    simp [mul_mul_mul_comm]

/-- The shear by {lean}`φ` sends $`(a, b)` to $`(a, \varphi(a) \cdot b)`. -/
@[simp]
theorem prodShear_apply (φ : A →* B) (hφ : Continuous φ) (p : A × B) :
    prodShear φ hφ p = (p.1, φ p.1 * p.2) :=
  (rfl)

/-- The inverse of the shear by {lean}`φ` sends $`(a, b)` to $`(a, (\varphi a)^{-1} \cdot b)`. -/
@[simp]
theorem prodShear_symm_apply (φ : A →* B) (hφ : Continuous φ) (p : A × B) :
    (prodShear φ hφ).symm p = (p.1, (φ p.1)⁻¹ * p.2) :=
  (rfl)

/-- The shear by the trivial homomorphism is the identity. -/
@[simp]
theorem prodShear_one :
    prodShear 1 (continuous_const.congr fun a ↦ (one_apply a).symm) =
      ContinuousMulEquiv.refl (A × B) :=
  ContinuousMulEquiv.ext fun p ↦ by simp

end MulOne

/-- Shears compose by multiplying the homomorphisms: shearing by {lean}`φ` and then by {lean}`ψ` is
shearing by $`\psi \cdot \varphi`. -/
@[simp]
theorem prodShear_trans_prodShear [MulOneClass A] (φ ψ : A →* B) (hφ : Continuous φ)
    (hψ : Continuous ψ) :
    (prodShear φ hφ).trans (prodShear ψ hψ) =
      prodShear (ψ * φ) ((hψ.mul hφ).congr fun a ↦ (mul_apply ψ φ a).symm) :=
  ContinuousMulEquiv.ext fun p ↦ by simp [mul_assoc]

end MonoidHom
