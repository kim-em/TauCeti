/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Monoid
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and coproducts of continuous monoid homomorphisms

Mathlib's continuous projections {name}`ContinuousMonoidHom.fst` and {name}`ContinuousMonoidHom.snd`
of a product of topological monoids are built from the projections {name}`MonoidHom.fst` and
{name}`MonoidHom.snd`, and its coproduct {name}`ContinuousMonoidHom.coprod` builds a continuous
homomorphism from $`A \times B` to $`E` out of a pair of continuous homomorphisms from $`A` to
$`E` and from $`B` to $`E`, where $`E` is a commutative topological monoid. This file supplies
the missing projection coercions and the universal property of
{name}`ContinuousMonoidHom.coprod`, mirroring {module}`Mathlib.Algebra.Group.Prod`.

## Main definitions

* {forward}`ContinuousMonoidHom.coprodEquiv`: the multiplicative equivalence between pairs of
  continuous homomorphisms from $`A` to $`E` and from $`B` to $`E` (with pointwise multiplication)
  and continuous homomorphisms from $`A \times B` to $`E` sending $`(f, g)` to
  {name}`ContinuousMonoidHom.coprod` of $`f` and $`g`, with inverse
  $`h \mapsto (h \circ \operatorname{inl}_{A,B}, h \circ \operatorname{inr}_{A,B})`.

## Main statements

* {forward}`ContinuousMonoidHom.coe_fst` and {forward}`ContinuousMonoidHom.coe_snd`: the underlying
  homomorphisms of the continuous projections.
* {forward}`ContinuousMonoidHom.coprod_comp_inl` and {forward}`ContinuousMonoidHom.coprod_comp_inr`:
  restricting {name}`ContinuousMonoidHom.coprod` of $`f` and $`g` along the factor inclusions
  recovers $`f` and $`g`.
* {forward}`ContinuousMonoidHom.coprod_unique`: a continuous homomorphism from $`A \times B` to $`E`
  is uniquely determined by its restrictions along
  {forward_lean (ns := ContinuousAddMonoidHom.coprodEquiv)}`inl` and
  {forward_lean (ns := ContinuousAddMonoidHom.coprodEquiv)}`inr`.
* {forward}`ContinuousMonoidHom.comp_coprod`: postcomposition commutes with
  {name}`ContinuousMonoidHom.coprod`.
-/

public section

namespace ContinuousMonoidHom

section Projections

variable (A B : Type*) [Monoid A] [Monoid B] [TopologicalSpace A] [TopologicalSpace B]

/-- The underlying homomorphism of the continuous first projection is {name}`MonoidHom.fst`. -/
@[to_additive (attr := simp) /-- The underlying additive homomorphism of the continuous first
projection is {name}`AddMonoidHom.fst`. -/]
theorem coe_fst : (fst A B : A × B →* A) = MonoidHom.fst A B :=
  rfl

/-- The underlying homomorphism of the continuous second projection is {name}`MonoidHom.snd`. -/
@[to_additive (attr := simp) /-- The underlying additive homomorphism of the continuous second
projection is {name}`AddMonoidHom.snd`. -/]
theorem coe_snd : (snd A B : A × B →* B) = MonoidHom.snd A B :=
  rfl

end Projections

section Coprod

variable {A B E : Type*} [Monoid A] [Monoid B] [CommMonoid E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [ContinuousMul E]

/-- Restricting the coproduct {lean}`f.coprod g` to the first factor recovers {lean}`f`. -/
@[to_additive (attr := simp)
/-- Restricting the coproduct `f.coprod g` to the first factor recovers `f`. -/]
theorem coprod_comp_inl (f : A →ₜ* E) (g : B →ₜ* E) :
    (f.coprod g).comp (inl A B) = f :=
  toMonoidHom_injective (MonoidHom.coprod_comp_inl f.toMonoidHom g.toMonoidHom)

/-- Restricting the coproduct {lean}`f.coprod g` to the second factor recovers {lean}`g`. -/
@[to_additive (attr := simp)
/-- Restricting the coproduct `f.coprod g` to the second factor recovers `g`. -/]
theorem coprod_comp_inr (f : A →ₜ* E) (g : B →ₜ* E) :
    (f.coprod g).comp (inr A B) = g :=
  toMonoidHom_injective (MonoidHom.coprod_comp_inr f.toMonoidHom g.toMonoidHom)

/-- A continuous homomorphism from a product is reconstructed from its restrictions to the two
factors. -/
@[to_additive (attr := simp)
/-- A continuous additive homomorphism from a product is reconstructed from its restrictions to
the two factors. -/]
theorem coprod_unique (h : A × B →ₜ* E) :
    (h.comp (inl A B)).coprod (h.comp (inr A B)) = h :=
  toMonoidHom_injective (MonoidHom.coprod_unique h.toMonoidHom)

/-- The coproduct of the two factor inclusions is the identity on $`A \times B`. -/
@[to_additive (attr := simp)
/-- The coproduct of the two factor inclusions is the identity on `A × B`. -/]
theorem coprod_inl_inr (A B : Type*) [CommMonoid A] [CommMonoid B]
    [TopologicalSpace A] [TopologicalSpace B] [ContinuousMul A] [ContinuousMul B] :
    (inl A B).coprod (inr A B) = id (A × B) :=
  coprod_unique (id (A × B))

/-- Postcomposition with a continuous homomorphism commutes with {name}`coprod`. -/
@[to_additive
/-- Postcomposition with a continuous additive homomorphism commutes with `coprod`. -/]
theorem comp_coprod {F : Type*} [CommMonoid F] [TopologicalSpace F] [ContinuousMul F]
    (φ : E →ₜ* F) (f : A →ₜ* E) (g : B →ₜ* E) :
    φ.comp (f.coprod g) = (φ.comp f).coprod (φ.comp g) :=
  toMonoidHom_injective (MonoidHom.comp_coprod φ.toMonoidHom f.toMonoidHom g.toMonoidHom)

/-- The coproduct of trivial homomorphisms is trivial. -/
@[to_additive (attr := simp) /-- The coproduct of zero additive homomorphisms is zero. -/]
theorem coprod_one_one : (1 : A →ₜ* E).coprod (1 : B →ₜ* E) = 1 :=
  ext fun _ ↦ by simp

/-- Taking the first factor trivial turns {name}`coprod` into pullback along {name}`snd`. -/
@[to_additive /-- Taking the first factor zero turns {name}`coprod` into pullback along {name}`snd`.
-/]
theorem coprod_one_left (g : B →ₜ* E) :
    (1 : A →ₜ* E).coprod g = g.comp (snd A B) :=
  ext fun _ ↦ by simp

/-- Taking the second factor trivial turns {name}`coprod` into pullback along {name}`fst`. -/
@[to_additive /-- Taking the second factor zero turns {name}`coprod` into pullback along
{name}`fst`. -/]
theorem coprod_one_right (f : A →ₜ* E) :
    f.coprod (1 : B →ₜ* E) = f.comp (fst A B) :=
  ext fun _ ↦ by simp

/-- Pointwise multiplication commutes with {name}`coprod`. -/
@[to_additive /-- Pointwise addition commutes with {name}`coprod`. -/]
theorem coprod_mul (f₁ f₂ : A →ₜ* E) (g₁ g₂ : B →ₜ* E) :
    (f₁ * f₂).coprod (g₁ * g₂) = f₁.coprod g₁ * f₂.coprod g₂ :=
  ext fun p ↦ by simp [mul_mul_mul_comm]

/-- Pointwise inversion commutes with {name}`coprod`. -/
@[to_additive /-- Pointwise negation commutes with {name}`coprod`. -/]
theorem coprod_inv {E : Type*} [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]
    (f : A →ₜ* E) (g : B →ₜ* E) :
    f⁻¹.coprod g⁻¹ = (f.coprod g)⁻¹ :=
  ext fun _ ↦ by simp [mul_comm]

variable (A B E) in
/-- Continuous homomorphisms out of $`A \times B` correspond multiplicatively to pairs of continuous
homomorphisms out of {lean}`A` and {lean}`B`. -/
@[to_additive /-- Continuous additive homomorphisms out of $`A \times B` correspond additively to
pairs of continuous additive homomorphisms out of {lean}`A` and {lean}`B`. -/]
def coprodEquiv : (A →ₜ* E) × (B →ₜ* E) ≃* (A × B →ₜ* E) where
  toFun p := p.1.coprod p.2
  invFun h := (h.comp (inl A B), h.comp (inr A B))
  left_inv p := Prod.ext (coprod_comp_inl p.1 p.2) (coprod_comp_inr p.1 p.2)
  right_inv := coprod_unique
  map_mul' p q := coprod_mul p.1 q.1 p.2 q.2

@[to_additive (attr := simp)]
theorem coprodEquiv_apply (p : (A →ₜ* E) × (B →ₜ* E)) :
    coprodEquiv A B E p = p.1.coprod p.2 :=
  (rfl)

@[to_additive (attr := simp)]
theorem coprodEquiv_symm_apply (h : A × B →ₜ* E) :
    (coprodEquiv A B E).symm h = (h.comp (inl A B), h.comp (inr A B)) :=
  (rfl)

end Coprod

end ContinuousMonoidHom
