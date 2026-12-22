/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Composites of semilinear maps

Forgetting scalar compatibility maps {name}`LinearMap.id` to {name}`AddMonoidHom.id`
({forward}`LinearMap.toAddMonoidHom_id`) and commutes with composition of semilinear maps
({forward}`LinearMap.toAddMonoidHom_comp`). Composites of injective or surjective semilinear maps
are injective or surjective ({forward}`LinearMap.injective_comp`,
{forward}`LinearMap.surjective_comp`); these restate {name}`Function.Injective.comp` and
{name}`Function.Surjective.comp` for the coercion of {name}`LinearMap.comp` $`g` $`f`, so that they
can be passed where a proof about exactly this coercion is expected. Composing with an injective map
on the left or a surjective map on the right kills no nonzero map
({forward}`LinearMap.comp_eq_zero_iff_of_injective`,
{forward}`LinearMap.comp_eq_zero_iff_of_surjective`). Pasting a commutative square onto a
factorization gives a factorization ({forward}`LinearMap.comp_comp_eq_comp_comp_of_comp_eq`). A
homotopy between maps of modules with square-zero differentials transfers the property of commuting
with the differentials from one map to the other
({forward}`LinearMap.comp_eq_comp_of_comp_add_comp_eq_add`, and
{forward}`LinearMap.comp_eq_comp_of_comp_add_comp_eq_sub` when the homotopy identity is a
difference). It also provides the identity and composition laws for integer linearization of
additive homomorphisms ({forward}`AddMonoidHom.toIntLinearMap_id` and
{forward}`AddMonoidHom.toIntLinearMap_comp`), and the factorization of the inclusion of a subgroup
through a larger subgroup, as $`\mathbb{Z}`-linear maps of the additive groups
({forward}`Subgroup.toIntLinearMap_subtype_comp_inclusion`).
-/

public section

namespace LinearMap

variable {R S T M N P : Type*} [Semiring R] [Semiring S] [Semiring T]
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module S N] [Module T P]
  {σ : R →+* S} {τ : S →+* T} {υ : R →+* T} [RingHomCompTriple σ τ υ]

/-- The additive map underlying the identity linear map is the identity additive map. -/
@[simp] theorem toAddMonoidHom_id :
    (LinearMap.id : M →ₗ[R] M).toAddMonoidHom = AddMonoidHom.id M := rfl

/-- The additive map underlying a composite is the composite of the underlying additive maps. -/
@[simp] theorem toAddMonoidHom_comp (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) :
    (g.comp f : M →ₛₗ[υ] P).toAddMonoidHom =
      g.toAddMonoidHom.comp f.toAddMonoidHom := rfl

/-- A composite of injective semilinear maps is injective, stated for the coercion of
{lean}`g.comp f`. -/
theorem injective_comp {g : N →ₛₗ[τ] P} {f : M →ₛₗ[σ] N} (hg : Function.Injective g)
    (hf : Function.Injective f) : Function.Injective (g.comp f : M →ₛₗ[υ] P) :=
  hg.comp hf

/-- A composite of surjective semilinear maps is surjective, stated for the coercion of
{lean}`g.comp f`. -/
theorem surjective_comp {g : N →ₛₗ[τ] P} {f : M →ₛₗ[σ] N} (hg : Function.Surjective g)
    (hf : Function.Surjective f) : Function.Surjective (g.comp f : M →ₛₗ[υ] P) :=
  hg.comp hf

/-- Postcomposing with an injective semilinear map sends only the zero map to zero. -/
theorem comp_eq_zero_iff_of_injective {g : N →ₛₗ[τ] P} (hg : Function.Injective g)
    (f : M →ₛₗ[σ] N) : (g.comp f : M →ₛₗ[υ] P) = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ext fun x ↦ hg ?_, fun h ↦ by simp [h]⟩
  simpa using LinearMap.congr_fun h x

/-- Precomposing with a surjective semilinear map sends only the zero map to zero. -/
theorem comp_eq_zero_iff_of_surjective {f : M →ₛₗ[σ] N} (hf : Function.Surjective f)
    (g : N →ₛₗ[τ] P) : (g.comp f : M →ₛₗ[υ] P) = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ ext fun y ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨x, rfl⟩ := hf y
  simpa using LinearMap.congr_fun h x

section Paste

variable {R U V W V' W' Y : Type*} [Semiring R] [AddCommMonoid U] [AddCommMonoid V]
  [AddCommMonoid W] [AddCommMonoid V'] [AddCommMonoid W'] [AddCommMonoid Y] [Module R U]
  [Module R V] [Module R W] [Module R V'] [Module R W'] [Module R Y]

/-- *Pasting a commutative square onto a factorization.* If $`\psi \circ y = g \circ q` and the
square $`b \circ \psi = \psi' \circ a` commutes, then
$`\psi' \circ (a \circ y) = (b \circ g) \circ q`: a lift of $`g \circ q` along {lean}`ψ`, followed
by {lean}`a`, is a lift of $`(b \circ g) \circ q` along {lean}`ψ'`. -/
theorem comp_comp_eq_comp_comp_of_comp_eq {ψ : V →ₗ[R] W} {ψ' : V' →ₗ[R] W'} {a : V →ₗ[R] V'}
    {b : W →ₗ[R] W'} (h : b ∘ₗ ψ = ψ' ∘ₗ a) {y : U →ₗ[R] V} {g : Y →ₗ[R] W} {q : U →ₗ[R] Y}
    (hy : ψ ∘ₗ y = g ∘ₗ q) : ψ' ∘ₗ (a ∘ₗ y) = (b ∘ₗ g) ∘ₗ q := by
  rw [← comp_assoc, ← h, comp_assoc, hy, comp_assoc]

end Paste

section Homotopy

variable {R V W : Type*} [Semiring R] [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]

/-- *A homotopy transfers the chain-map property.* Let {lean}`d₀` and {lean}`d₁` be differentials,
$`d_0 \circ d_0 = 0` and $`d_1 \circ d_1 = 0`, and let {lean}`F` commute with them. If
$`d_1 \circ K + K \circ d_0 = F + G` for some {lean}`K`, then {lean}`G` commutes with them as well.
-/
theorem comp_eq_comp_of_comp_add_comp_eq_add {d₀ : V →ₗ[R] V} {d₁ : W →ₗ[R] W}
    (h₀ : d₀ ∘ₗ d₀ = 0) (h₁ : d₁ ∘ₗ d₁ = 0) {K F G : V →ₗ[R] W} (hF : d₁ ∘ₗ F = F ∘ₗ d₀)
    (hK : d₁ ∘ₗ K + K ∘ₗ d₀ = F + G) : d₁ ∘ₗ G = G ∘ₗ d₀ := by
  -- Solve the homotopy identity for `G` and use `d ∘ d = 0` on both sides.
  obtain rfl : G = d₁ ∘ₗ K + K ∘ₗ d₀ - F := by rw [hK, add_sub_cancel_left]
  rw [comp_sub, sub_comp, comp_add, add_comp, ← comp_assoc K d₁ d₁, h₁, zero_comp,
    comp_assoc d₀ d₀ K, h₀, comp_zero, zero_add, add_zero, hF, comp_assoc]

/-- *A homotopy transfers the chain-map property, signed form.* Let {lean}`d₀` and {lean}`d₁` be
differentials, $`d_0 \circ d_0 = 0` and $`d_1 \circ d_1 = 0`, and let {lean}`F` commute with them.
If $`d_1 \circ K + K \circ d_0 = F - G` for some {lean}`K`, then {lean}`G` commutes with them as
well. -/
theorem comp_eq_comp_of_comp_add_comp_eq_sub {d₀ : V →ₗ[R] V} {d₁ : W →ₗ[R] W}
    (h₀ : d₀ ∘ₗ d₀ = 0) (h₁ : d₁ ∘ₗ d₁ = 0) {K F G : V →ₗ[R] W} (hF : d₁ ∘ₗ F = F ∘ₗ d₀)
    (hK : d₁ ∘ₗ K + K ∘ₗ d₀ = F - G) : d₁ ∘ₗ G = G ∘ₗ d₀ := by
  -- This is the `+ G` form applied to `-G`.
  simpa [comp_neg, neg_comp] using
    comp_eq_comp_of_comp_add_comp_eq_add h₀ h₁ hF (hK.trans (sub_eq_add_neg F G))

end Homotopy

end LinearMap

namespace AddMonoidHom

/-- Viewing the identity additive homomorphism as a $`\mathbb{Z}`-linear map gives the identity
linear map. -/
@[simp]
theorem toIntLinearMap_id (M : Type*) [AddCommGroup M] :
    (AddMonoidHom.id M).toIntLinearMap = LinearMap.id :=
  LinearMap.ext fun _ ↦ by simp

/-- Viewing a composite of additive homomorphisms as a $`\mathbb{Z}`-linear map gives the composite
of their $`\mathbb{Z}`-linear maps. -/
@[simp]
theorem toIntLinearMap_comp {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (g : N →+ P) (f : M →+ N) :
    (g.comp f).toIntLinearMap = g.toIntLinearMap ∘ₗ f.toIntLinearMap :=
  LinearMap.ext fun _ ↦ by simp

end AddMonoidHom

namespace Subgroup

/-- As $`\mathbb{Z}`-linear maps of additive groups, the inclusion of a subgroup {lean}`S` factors
through the inclusion of a larger subgroup {lean}`T`. -/
@[simp]
theorem toIntLinearMap_subtype_comp_inclusion {G : Type*} [CommGroup G] (S T : Subgroup G)
    (h : S ≤ T) :
    T.subtype.toAdditive.toIntLinearMap ∘ₗ (Subgroup.inclusion h).toAdditive.toIntLinearMap =
      S.subtype.toAdditive.toIntLinearMap :=
  LinearMap.ext fun _ ↦ by simp

end Subgroup
