/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.GroupTheory.GroupExtension.Of.FactorSet
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A projective representation lifts to a linear representation of a central extension

A projective representation $`\rho` from $`G` to the $`k`-linear automorphisms of $`V` with factor
set $`\alpha` is multiplicative only up to the scalars $`\alpha`, so it is not a homomorphism.
Enlarging $`G` by those scalars repairs this: the central extension
$`1 \to k^x \to E_{\alpha} \to G \to 1` built from $`\alpha` in
{module}`TauCeti.GroupTheory.GroupExtension.Of.FactorSet` carries a genuine homomorphism

from $`E_{\alpha}` to the $`k`-linear automorphisms of $`V`,
$`\langle a, g\rangle \mapsto a \cdot \rho g`,

the *linearization* of $`\rho`. This file builds it, and shows that nothing is lost: the projective
representation is recovered by restricting the linearization along the canonical section
$`g \mapsto \langle1, g\rangle`, and the two constructions are mutually inverse. The linear
representations of $`E_{\alpha}` that arise this way are exactly those under which the central copy
of $`k^x` acts by its own scalars, so {forward}`TauCeti.isProjectiveRepEquivExtensionHom` is a
bijection between the projective representations of $`G` with factor set $`\alpha` and the linear
representations of $`E_{\alpha}` with that property.

The curried/uncurried bookkeeping bridges come first, because the two halves of the theory spell a
factor set differently. {name}`TauCeti.FactorSet` is the uncurried, bundled $`G \times G \to M` of a
general $`G`-module $`M`, which is what the group extension is built from, while
{name}`TauCeti.IsFactorSet` is a curried {lean}`Prop`-valued class on $`G \to G \to k^x`, which is
what a projective representation carries. The two agree when $`G` acts *trivially* on $`k^x`,
exactly the case in which the extension is central
({name}`TauCeti.FactorSet.range_inl_le_center_iff`), and
{forward}`TauCeti.FactorSet.isFactorSet_curry` and {forward}`TauCeti.IsFactorSet.toFactorSet`
translate in the two directions. The conversion and linearization declarations take triviality of
the action as an explicit hypothesis $`\forall g \in G,\ \forall a \in k^x,\ g \cdot a = a` rather
than as a chosen instance, and the reverse implication of
{name}`TauCeti.FactorSet.range_inl_le_center_iff` turns that hypothesis into centrality. The _type_
$`\operatorname{FactorSet}(G, k^x)` already depends on an ambient
$`\operatorname{MulDistribMulAction}(G, k^x)`, so leaving that action free lets a factor set for any
action be fed to the statements, and only the results that genuinely need a trivial action pay for
it. A projective representation itself carries no action, so the closing existence statement
supplies the trivial one, {name}`TauCeti.trivialMulDistribMulAction`, and asks for nothing of its
caller.

For a factor set whose values have exponent dividing $`n`,
{forward}`TauCeti.IsFactorSet.toRootsOfUnityFactorSet` also restricts the values to
$`\operatorname{rootsOfUnity}(n, k)`. This lets finite lifting extensions use roots of unity as
their kernel coefficients.

## Main definitions

* {forward}`TauCeti.IsFactorSet.toFactorSet`: a normalized curried factor set, bundled as a
  {name}`TauCeti.FactorSet` for a trivial action, so that its central extension is available.
* {forward}`TauCeti.IsFactorSet.toRootsOfUnityFactorSet`: a factor set with values of exponent
  dividing $`n`, bundled with coefficients in the $`n`-th roots of unity for finite lifting
  extensions.
* {forward}`TauCeti.IsProjectiveRep.linearization`: the homomorphism from $`E_{\alpha}` to the
  $`k`-linear automorphisms of $`V` attached to a projective representation with factor set
  $`\alpha`, with {forward}`TauCeti.IsProjectiveRep.linearizationRepresentation` its packaging as a
  $`\operatorname{Representation}(k, E_{\alpha}, V)`.
* {forward}`TauCeti.FactorSet.restrictCanonicalSection`: the restriction of a
  $`\operatorname{Representation}(k, E_{\alpha}, V)` along the canonical section, as linear
  automorphisms of $`V`, the form in which it is a projective representation.
* {forward}`TauCeti.isProjectiveRepEquivExtensionHom`: the resulting bijection.

## Main results

* {forward}`TauCeti.FactorSet.isFactorSet_curry`: for a trivial action a {name}`TauCeti.FactorSet`
  valued in $`k^x` is a normalized factor set in the curried sense of {name}`TauCeti.IsFactorSet`.
* {forward}`TauCeti.IsProjectiveRep.linearization_mk_one`: restricting the linearization along the
  canonical section returns the projective representation, and
  {forward}`TauCeti.IsProjectiveRep.linearization_inl`: the central $`k^x` acts by its own scalars.
* {forward}`TauCeti.isProjectiveRep_comp_canonicalSection`: conversely, restricting along the
  canonical section any linear representation of $`E_{\alpha}` under which $`k^x` acts by scalars
  gives a projective representation with factor set $`\alpha`, and
  {forward}`TauCeti.isProjectiveRep_of_representation_canonicalSection`: the same for a linear
  representation presented as an ordinary $`\operatorname{Representation}(k, E_{\alpha}, V)`, whose
  scalar condition is read off the linearization by
  {forward}`TauCeti.IsProjectiveRep.linearizationRepresentation_inl`, with
  {forward}`TauCeti.isProjectiveRep_restrictCanonicalSection` its instance at the canonical
  restriction.
* {forward}`TauCeti.IsProjectiveRep.forall_linearization_mem_iff`: the linearization and the
  projective representation have the same invariant submodules, which is why irreducibility
  transfers between them.
* {forward}`TauCeti.IsProjectiveRep.exists_factorSet_linearization`: *every projective
  representation of $`G` lifts to a linear representation of a central extension of $`G` by $`k^x`*:
  for some factor set $`\beta` of the trivial action, a homomorphism from its extension sends each
  element of the central copy of $`k^x` to multiplication by that scalar and restricts to the
  projective representation along the canonical section. Since $`\beta` is existentially quantified,
  the statement does not identify it with the factor set the projective representation carries.

## References

The linearization is the mechanism behind the representation group, through which every projective
representation of $`G` lifts to an ordinary linear representation of a central extension.

* G. Karpilovsky, _Projective Representations of Finite Groups_, Marcel Dekker (1985), Ch. 3.
* I. M. Isaacs, _Character Theory of Finite Groups_, AMS Chelsea (1976), Ch. 11.
-/

public section

namespace TauCeti

universe u v w

variable {k : Type u} {G : Type v} {V : Type w}
  [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

/-!
## Factor sets, curried and uncurried

The extension is built from a bundled, uncurried factor set while a projective representation
carries a curried one; for the trivial action {name}`TauCeti.trivialMulDistribMulAction`, the two
notions agree.
-/

section RootsOfUnity

attribute [local instance] trivialMulDistribMulAction

variable {k G : Type*} [CommSemiring k] [Group G] {α : G → G → kˣ}

/-- A factor set whose values have exponent dividing {lean}`n`, valued in the {lean}`n`-th roots of
unity. -/
def IsFactorSet.toRootsOfUnityFactorSet (hα : IsFactorSet α) {n : ℕ}
    (hpow : ∀ g h, α g h ^ n = 1) : FactorSet G (rootsOfUnity n k) where
  toFun p := ⟨α p.1 p.2, (mem_rootsOfUnity _ _).2 (hpow p.1 p.2)⟩
  isMulCocycle₂' g h j := Subtype.ext (hα.cocycle g h j)
  map_one_one' := Subtype.ext (hα.one_left 1)

@[simp]
theorem IsFactorSet.coe_toRootsOfUnityFactorSet_apply (hα : IsFactorSet α) {n : ℕ}
    (hpow : ∀ g h, α g h ^ n = 1) (p : G × G) :
    (hα.toRootsOfUnityFactorSet hpow p : kˣ) = α p.1 p.2 :=
  (rfl)

end RootsOfUnity

section GeneralAction

variable [MulDistribMulAction G kˣ]

/-- *A factor set valued in $`k^x` for the trivial action is a normalized factor set in the curried
sense of {name}`TauCeti.IsFactorSet`.* The cocycle identity of {name}`TauCeti.FactorSet` carries an
action on one of its four terms, which the hypothesis removes; the two normalizations agree. -/
theorem FactorSet.isFactorSet_curry (α : FactorSet G kˣ)
    (htriv : ∀ (g : G) (a : kˣ), g • a = a) : IsFactorSet (Function.curry ⇑α) where
  cocycle g h j := by simpa [Function.curry, htriv] using α.isMulCocycle₂ g h j
  one_left g := α.map_one_fst g

/-- *A normalized factor set in the curried sense of {name}`TauCeti.IsFactorSet`, bundled as a
{name}`TauCeti.FactorSet`* for a trivial action of {lean}`G` on $`k^x`. This is what makes the
central extension {name}`TauCeti.FactorSet.Extension` of the factor set of a projective
representation available. -/
def IsFactorSet.toFactorSet (α : G → G → kˣ) [IsFactorSet α]
    (htriv : ∀ (g : G) (a : kˣ), g • a = a) : FactorSet G kˣ where
  toFun p := α p.1 p.2
  isMulCocycle₂' g h j := by simpa [htriv] using IsFactorSet.cocycle (α := α) g h j
  map_one_one' := IsFactorSet.one_left (α := α) 1

/-- The bundled factor set of a curried one takes the same values. -/
@[simp]
theorem IsFactorSet.toFactorSet_apply (α : G → G → kˣ) [IsFactorSet α]
    (htriv : ∀ (g : G) (a : kˣ), g • a = a) (p : G × G) :
    IsFactorSet.toFactorSet α htriv p = α p.1 p.2 :=
  (rfl)

/-- Bundling a curried factor set and currying it back returns it unchanged, so a projective
representation with factor set {lean}`α` is one with the factor set of
{name}`TauCeti.IsFactorSet.toFactorSet`. -/
@[simp]
theorem IsFactorSet.curry_coe_toFactorSet (α : G → G → kˣ) [IsFactorSet α]
    (htriv : ∀ (g : G) (a : kˣ), g • a = a) :
    Function.curry ⇑(IsFactorSet.toFactorSet α htriv) = α :=
  (rfl)

/-!
## The linearization of a projective representation

Multiplying by the scalar recorded in the $`k^x`-component of the extension repairs the failure of
$`\rho` to be multiplicative, because that failure is exactly the factor set the extension is
twisted by.
-/

section Linearization

variable {α : FactorSet G kˣ} {ρ : G → V ≃ₗ[k] V}

namespace IsProjectiveRep

/-- *The linearization of a projective representation with factor set {lean}`α`*: the homomorphism
from the central extension $`E_{\alpha}` of {lean}`G` by $`k^x` to the linear automorphisms of
{lean}`V`, sending $`\langle a, g\rangle` to $`a \cdot \rho g`. It is multiplicative precisely
because the extension is twisted by the same factor set that measures the failure of {lean}`ρ` to be
multiplicative. -/
def linearization (hρ : IsProjectiveRep ρ (Function.curry ⇑α))
    (htriv : ∀ (g : G) (a : kˣ), g • a = a) : α.Extension →* (V ≃ₗ[k] V) where
  toFun x := LinearEquiv.smulOfUnit x.left * ρ x.right
  map_one' := LinearEquiv.ext fun v ↦ by
    simp [LinearEquiv.smulOfUnit_apply, hρ.map_one]
  map_mul' x y := LinearEquiv.ext fun v ↦ by
    have hmul : ρ x.right (ρ y.right v)
        = (α (x.right, y.right) : k) • ρ (x.right * y.right) v :=
      hρ.mul_apply x.right y.right v
    simp only [mul_apply_eq_comp, LinearEquiv.smulOfUnit_apply, FactorSet.Extension.mul_left,
      FactorSet.Extension.mul_right, htriv, Units.val_mul, map_smul, hmul, smul_smul, mul_assoc,
      mul_comm]

variable (hρ : IsProjectiveRep ρ (Function.curry ⇑α)) (htriv : ∀ (g : G) (a : kˣ), g • a = a)

/-- The linearization acts by the scalar recorded in the $`k^x`-component of the extension, followed
by the projective representation at its {lean}`G`-component. -/
@[simp]
theorem linearization_apply (x : α.Extension) (v : V) :
    hρ.linearization htriv x v = (x.left : k) • ρ x.right v :=
  (rfl)

/-- *The central copy of $`k^x` acts through the linearization by its own scalars.* This is the
condition that singles out the linearizations among all linear representations of $`E_{\alpha}`; see
{forward}`TauCeti.isProjectiveRepEquivExtensionHom`. -/
@[simp]
theorem linearization_inl (a : kˣ) :
    hρ.linearization htriv (FactorSet.inl α a) = LinearEquiv.smulOfUnit a :=
  LinearEquiv.ext fun v ↦ by
    simp [LinearEquiv.smulOfUnit_apply, hρ.map_one]

/-- *The projective representation is recovered from its linearization*, stated at the element
$`\langle1, g\rangle` that {name}`TauCeti.FactorSet.canonicalSection_apply` rewrites the canonical
section to, so that {tactic}`simp` also restricts the linearization along the canonical section.
Unlike {name}`TauCeti.IsProjectiveRep.linearization_apply` it applies to the linearization itself
rather than to its value at a vector. -/
@[simp]
theorem linearization_mk_one (g : G) : hρ.linearization htriv ⟨1, g⟩ = ρ g :=
  LinearEquiv.ext fun v ↦ by simp

/-- *The linearization has the same invariant submodules as the projective representation.* The
$`k^x`-component of the extension acts by a scalar, which no submodule can escape, so invariance
under $`E_{\alpha}` is invariance under the automorphisms $`\rho g` alone. This is what makes
irreducibility of a projective representation and of its linearization the same condition. -/
theorem forall_linearization_mem_iff {W : Submodule k V} :
    (∀ x : α.Extension, ∀ w ∈ W, hρ.linearization htriv x w ∈ W)
      ↔ ∀ g : G, ∀ w ∈ W, ρ g w ∈ W := by
  refine ⟨fun h g w hw ↦ ?_, fun h x w hw ↦ ?_⟩
  · simpa using h (α.canonicalSection g) w hw
  · rw [linearization_apply]
    exact W.smul_mem _ (h x.right w hw)

/-- The linearization, packaged as a {name}`Representation` of the central extension $`E_{\alpha}`
on {lean}`V`, so that the machinery written against {name}`Representation` applies to it. -/
def linearizationRepresentation : Representation k α.Extension V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (hρ.linearization htriv)

/-- The packaged representation acts by the same formula as the linearization it is built from. -/
@[simp]
theorem linearizationRepresentation_apply (x : α.Extension) (v : V) :
    hρ.linearizationRepresentation htriv x v = (x.left : k) • ρ x.right v :=
  (rfl)

/-- *The central copy of $`k^x` acts through the packaged representation by its own scalars*, the
condition of {forward}`TauCeti.isProjectiveRep_of_representation_canonicalSection` read on
{name}`TauCeti.IsProjectiveRep.linearizationRepresentation`. -/
@[simp]
theorem linearizationRepresentation_inl (a : kˣ) :
    hρ.linearizationRepresentation htriv (FactorSet.inl α a) = (a : k) • LinearMap.id :=
  LinearMap.ext fun v ↦ by simp [hρ.map_one]

end IsProjectiveRep

/-- *Restricting a linear representation of $`E_{\alpha}` along the canonical section gives a
projective representation with factor set {lean}`α`*, as soon as the central copy of $`k^x` acts by
its own scalars. The canonical section fails to be a homomorphism by exactly {lean}`α`, and that
failure becomes the factor set. -/
theorem isProjectiveRep_comp_canonicalSection (htriv : ∀ (g : G) (a : kˣ), g • a = a)
    (π : α.Extension →* (V ≃ₗ[k] V))
    (hπ : ∀ a : kˣ, π (FactorSet.inl α a) = LinearEquiv.smulOfUnit a) :
    IsProjectiveRep (fun g ↦ π (α.canonicalSection g)) (Function.curry ⇑α) where
  isFactorSet := α.isFactorSet_curry htriv
  map_one := by simpa only [α.canonicalSection_one] using map_one π
  mul_apply g₁ g₂ v := by
    have key : π (α.canonicalSection g₁) * π (α.canonicalSection g₂)
        = LinearEquiv.smulOfUnit (α (g₁, g₂)) * π (α.canonicalSection (g₁ * g₂)) := by
      rw [← map_mul, α.canonicalSection_mul, map_mul, hπ]
    simpa only [mul_apply_eq_comp, LinearEquiv.smulOfUnit_apply, Function.curry]
      using DFunLike.congr_fun key v

/-- *The same converse for an ordinary $`\operatorname{Representation}(k, E_{\alpha}, V)`*, the form
in which the machinery written against {name}`Representation` supplies a linear representation of
the extension: if the central copy of $`k^x` acts by its own scalars, then a family {lean}`ρ` of
linear automorphisms restricting {lean}`π` along the canonical section is a projective
representation with factor set {lean}`α`. The automorphisms are taken as data because a
{name}`Representation` records only linear maps;
{name}`TauCeti.IsProjectiveRep.linearizationRepresentation` together with
{name}`TauCeti.IsProjectiveRep.linearizationRepresentation_inl` is the case that recovers {lean}`ρ`
itself, and {forward}`TauCeti.isProjectiveRep_restrictCanonicalSection` is the case of the canonical
restriction {forward}`TauCeti.FactorSet.restrictCanonicalSection`, which needs no automorphisms
supplied. -/
theorem isProjectiveRep_of_representation_canonicalSection
    (htriv : ∀ (g : G) (a : kˣ), g • a = a) (π : Representation k α.Extension V)
    (hπ : ∀ a : kˣ, π (FactorSet.inl α a) = (a : k) • LinearMap.id)
    (hρ : ∀ g : G, (ρ g : V →ₗ[k] V) = π (α.canonicalSection g)) :
    IsProjectiveRep ρ (Function.curry ⇑α) := by
  set π' := (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).toMonoidHom.comp π.asGroupHom
    with hπ'def
  have hπ'apply (x : α.Extension) (v : V) : π' x v = π x v := by
    simp [hπ'def, Representation.asGroupHom_apply]
  have hρ' : ρ = fun g ↦ π' (α.canonicalSection g) :=
    funext fun g ↦ LinearEquiv.ext fun v ↦ by
      rw [hπ'apply, ← LinearEquiv.coe_toLinearMap, hρ]
  rw [hρ']
  exact isProjectiveRep_comp_canonicalSection htriv π' fun a ↦
    LinearEquiv.ext fun v ↦ by
      rw [hπ'apply, hπ a, LinearEquiv.smulOfUnit_apply]
      simp

/-- *A linear representation of the extension $`E_{\alpha}`, restricted along the canonical
section*, as the family of linear automorphisms of {lean}`V` that a projective representation asks
for: a {name}`Representation` records only linear maps, and {name}`Representation.asGroupHom`
together with {name}`LinearMap.GeneralLinearGroup.generalLinearEquiv` promotes its values back to
automorphisms. When the central copy of $`k^x` acts by its own scalars this family is a projective
representation with factor set {lean}`α`, by
{forward}`TauCeti.isProjectiveRep_restrictCanonicalSection`. -/
def FactorSet.restrictCanonicalSection (α : FactorSet G kˣ) (π : Representation k α.Extension V)
    (g : G) : V ≃ₗ[k] V :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv k V (π.asGroupHom (α.canonicalSection g))

/-- The restriction along the canonical section acts as the representation does at
$`\langle1, g\rangle`. -/
@[simp]
theorem FactorSet.restrictCanonicalSection_apply (α : FactorSet G kˣ)
    (π : Representation k α.Extension V) (g : G) (v : V) :
    α.restrictCanonicalSection π g v = π (α.canonicalSection g) v :=
  (rfl)

/-- *Restricting an ordinary $`\operatorname{Representation}(k, E_{\alpha}, V)` along the canonical
section gives a projective representation with factor set {lean}`α`*, as soon as the central copy of
$`k^x` acts by its own scalars. This is
{name}`TauCeti.isProjectiveRep_of_representation_canonicalSection` for the canonical choice of
automorphisms, so that no conversion has to be supplied by the caller. -/
theorem isProjectiveRep_restrictCanonicalSection (htriv : ∀ (g : G) (a : kˣ), g • a = a)
    (π : Representation k α.Extension V)
    (hπ : ∀ a : kˣ, π (FactorSet.inl α a) = (a : k) • LinearMap.id) :
    IsProjectiveRep (α.restrictCanonicalSection π) (Function.curry ⇑α) :=
  isProjectiveRep_of_representation_canonicalSection htriv π hπ fun _ ↦ LinearMap.ext fun _ ↦ (rfl)

variable (k V)

/-- *Projective representations of {lean}`G` with factor set {lean}`α` are exactly the linear
representations of the central extension $`E_{\alpha}` under which the central copy of $`k^x` acts
by its own scalars.* The bijection sends a projective representation to its linearization, and a
linear representation to its restriction along the canonical section. -/
def isProjectiveRepEquivExtensionHom (α : FactorSet G kˣ)
    (htriv : ∀ (g : G) (a : kˣ), g • a = a) :
    {ρ : G → V ≃ₗ[k] V // IsProjectiveRep ρ (Function.curry ⇑α)} ≃
      {π : α.Extension →* (V ≃ₗ[k] V) //
        ∀ a : kˣ, π (FactorSet.inl α a) = LinearEquiv.smulOfUnit a} where
  toFun ρ := ⟨ρ.property.linearization htriv, fun a ↦ ρ.property.linearization_inl htriv a⟩
  invFun π := ⟨fun g ↦ π.val (α.canonicalSection g),
    isProjectiveRep_comp_canonicalSection htriv π.val π.property⟩
  left_inv ρ := Subtype.ext (funext fun g ↦ by simp)
  right_inv π := Subtype.ext (MonoidHom.ext fun x ↦ LinearEquiv.ext fun v ↦ by
    have h : π.val (FactorSet.inl α x.left * α.canonicalSection x.right) v = π.val x v := by
      rw [FactorSet.inl_mul_canonicalSection]
    rw [map_mul, π.property x.left] at h
    simpa only [IsProjectiveRep.linearization_apply, mul_apply_eq_comp,
      LinearEquiv.smulOfUnit_apply] using h)

/-- The bijection sends a projective representation to its linearization. -/
@[simp]
theorem isProjectiveRepEquivExtensionHom_apply (α : FactorSet G kˣ)
    (htriv : ∀ (g : G) (a : kˣ), g • a = a)
    (ρ : {ρ : G → V ≃ₗ[k] V // IsProjectiveRep ρ (Function.curry ⇑α)}) :
    (isProjectiveRepEquivExtensionHom k V α htriv ρ : α.Extension →* (V ≃ₗ[k] V))
      = ρ.property.linearization htriv :=
  (rfl)

/-- The inverse bijection restricts a linear representation along the canonical section. -/
@[simp]
theorem isProjectiveRepEquivExtensionHom_symm_apply (α : FactorSet G kˣ)
    (htriv : ∀ (g : G) (a : kˣ), g • a = a)
    (π : {π : α.Extension →* (V ≃ₗ[k] V) //
      ∀ a : kˣ, π (FactorSet.inl α a) = LinearEquiv.smulOfUnit a}) :
    ((isProjectiveRepEquivExtensionHom k V α htriv).symm π : G → V ≃ₗ[k] V)
      = fun g ↦ π.val (α.canonicalSection g) :=
  (rfl)

end Linearization

end GeneralAction

/-!
## Every projective representation linearizes

A projective representation carries no action of $`G` on $`k^x`, so the statement below supplies the
trivial one, the action for which the extension of its factor set is central.
-/

section TrivialAction

attribute [local instance] trivialMulDistribMulAction

variable {ρ : G → V ≃ₗ[k] V}

/-- *Every projective representation of {lean}`G` linearizes over a central extension of {lean}`G`
by $`k^x`.* The statement provides a factor set $`\beta` for the trivial action
{name}`TauCeti.trivialMulDistribMulAction` of {lean}`G` on $`k^x` and a homomorphism $`\pi` from its
extension: the copy of $`k^x` in that extension is central and acts through $`\pi` by its own
scalars, and restricting $`\pi` along the canonical section returns the projective representation.
Since $`\beta` is existentially quantified, the statement does not identify it with the factor set
{lean}`α` that {lean}`ρ` carries. -/
theorem IsProjectiveRep.exists_factorSet_linearization {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) :
    ∃ β : FactorSet G kˣ, ∃ π : β.Extension →* (V ≃ₗ[k] V),
      (FactorSet.inl β).range ≤ Subgroup.center β.Extension ∧
        (∀ a : kˣ, π (FactorSet.inl β a) = LinearEquiv.smulOfUnit a) ∧
          ∀ g : G, π (β.canonicalSection g) = ρ g := by
  have hα : IsFactorSet α := hρ.isFactorSet
  have htriv (g : G) (a : kˣ) : g • a = a := trivialMulDistribMulAction_smul g a
  have hρ' : IsProjectiveRep ρ (Function.curry ⇑(IsFactorSet.toFactorSet α htriv)) := by
    rwa [IsFactorSet.curry_coe_toFactorSet]
  exact ⟨IsFactorSet.toFactorSet α htriv, hρ'.linearization htriv,
    (FactorSet.range_inl_le_center_iff _).2 htriv, fun a ↦ hρ'.linearization_inl htriv a,
    fun g ↦ by simp⟩

end TrivialAction

end TauCeti
