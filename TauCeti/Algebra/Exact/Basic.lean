/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exact pairs for group homomorphisms and semilinear equivalences

For a monoid homomorphism $`f` from $`G` to $`M` out of a group $`G`, the kernel inclusion
{name}`Subgroup.subtype` of {name}`MonoidHom.ker` $`f` and $`f` form an exact pair
({forward}`MonoidHom.mulExact_subtype_ker_map`), with additive counterpart
{forward}`AddMonoidHom.exact_subtype_ker_map`. Exactness, stated as
$`\operatorname{range}(g) = \ker(h')`, transports along a surjection $`e` with $`f = e \circ g` and
$`h' = h \circ e` to $`\operatorname{range}(f) = \ker(h)`
({forward}`MonoidHom.range_eq_ker_of_comp_eq`, {forward}`AddMonoidHom.range_eq_ker_of_comp_eq`).

An exact pair of linear maps $`M_1 \to M_2 \to M_3` stays exact after conjugating each term by a
semilinear equivalence over a ring isomorphism ({forward}`Function.Exact.conj_semilinearEquiv`);
this transports resolutions from one ring to an isomorphic one. Over a single ring, the conjugated
pair is exact exactly when the original one is
({forward}`LinearEquiv.symm_comp_comp_exact_iff_exact`).

The restrictions $`p_1 \to p_2 \to p_3` of linear maps $`f`, $`g` to submodules they preserve form
an exact pair exactly when $`f p_1 = p_2 \cap \ker g` ({forward}`LinearMap.exact_restrict_iff`), and
the restriction of $`g` is surjective exactly when $`g p_2 = p_3`
({forward}`LinearMap.surjective_restrict_iff`). These test exactness of a sequence of lattices
inside an exact sequence of vector spaces.
-/

public section

namespace MonoidHom

/-- The kernel inclusion {lean}`f.ker.subtype` and {lean}`f` form an exact pair. -/
@[to_additive
  /-- The kernel inclusion `f.ker.subtype` and `f` form an exact pair. -/]
theorem mulExact_subtype_ker_map {G M : Type*} [Group G] [MulOneClass M] (f : G →* M) :
    Function.MulExact f.ker.subtype f :=
  fun y ↦ ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.property⟩

/-- If $`f = e \circ g` and $`h' = h \circ e` with {lean}`e` surjective, then exactness of $`g, h'`
({lean}`range g = ker h'`) gives exactness of $`f, h`. -/
@[to_additive /-- If $`f = e \circ g` and $`h' = h \circ e` with {lean}`e` surjective, then
exactness of $`g, h'` ($`\operatorname{range}(g) = \ker(h')`) gives exactness of $`f, h`. -/]
theorem range_eq_ker_of_comp_eq {G H K L : Type*} [Group G] [Group H] [Group K] [MulOneClass L]
    {f : G →* K} {g : G →* H} {e : H →* K} {h : K →* L} {h' : H →* L}
    (hf : f = e.comp g) (hh : h' = h.comp e) (hg : g.range = h'.ker)
    (he : Function.Surjective e) : f.range = h.ker := by
  rw [hf, MonoidHom.range_comp, hg, hh, ← MonoidHom.comap_ker,
    Subgroup.map_comap_eq_self_of_surjective he]

end MonoidHom

namespace Function.Exact

variable {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S} {τ : S →+* R}
  [RingHomInvPair σ τ] [RingHomInvPair τ σ] {M₁ M₂ M₃ N₁ N₂ N₃ : Type*}
  [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid N₁] [AddCommMonoid N₂]
  [AddCommMonoid N₃] [Module R M₁] [Module R M₂] [Module R M₃] [Module S N₁] [Module S N₂]
  [Module S N₃]

/-- *Exactness transports along semilinear equivalences.* If $`M_1 \to M_2 \to M_3` is exact and
$`e_i : M_i \simeq N_i` are {lean}`σ`-semilinear equivalences, the conjugated pair
$`N_1 \to N_2 \to N_3` is exact. -/
theorem conj_semilinearEquiv {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (h : Exact f g)
    (e₁ : M₁ ≃ₛₗ[σ] N₁) (e₂ : M₂ ≃ₛₗ[σ] N₂) (e₃ : M₃ ≃ₛₗ[σ] N₃) :
    Exact (e₂.toLinearMap ∘ₛₗ f ∘ₛₗ e₁.symm.toLinearMap)
      (e₃.toLinearMap ∘ₛₗ g ∘ₛₗ e₂.symm.toLinearMap) :=
  of_ladder_addEquiv_of_exact e₁.toAddEquiv e₂.toAddEquiv e₃.toAddEquiv
    (f₁₂ := f.toAddMonoidHom) (f₂₃ := g.toAddMonoidHom)
    (g₁₂ := (e₂.toLinearMap ∘ₛₗ f ∘ₛₗ e₁.symm.toLinearMap).toAddMonoidHom)
    (g₂₃ := (e₃.toLinearMap ∘ₛₗ g ∘ₛₗ e₂.symm.toLinearMap).toAddMonoidHom) (by ext; simp)
    (by ext; simp) h

end Function.Exact

namespace LinearEquiv

variable {R : Type*} [Semiring R] {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommMonoid M₁]
  [AddCommMonoid M₂] [AddCommMonoid M₃] [AddCommMonoid N₁] [AddCommMonoid N₂] [AddCommMonoid N₃]
  [Module R M₁] [Module R M₂] [Module R M₃] [Module R N₁] [Module R N₂] [Module R N₃]

/-- *Exactness is invariant under conjugation by linear equivalences.* For linear equivalences
$`e_i : M_i \simeq N_i`, the pair $`e_2^{-1} \circ f \circ e_1`, $`e_3^{-1} \circ g \circ e_2` is
exact exactly when $`f : N_1 \to N_2`, $`g : N_2 \to N_3` is. -/
theorem symm_comp_comp_exact_iff_exact (e₁ : M₁ ≃ₗ[R] N₁) (e₂ : M₂ ≃ₗ[R] N₂) (e₃ : M₃ ≃ₗ[R] N₃)
    (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃) :
    Function.Exact (e₂.symm.toLinearMap ∘ₗ f ∘ₗ e₁.toLinearMap)
        (e₃.symm.toLinearMap ∘ₗ g ∘ₗ e₂.toLinearMap) ↔
      Function.Exact f g := by
  rw [← LinearMap.comp_assoc e₂.toLinearMap, conj_symm_exact_iff_exact, precomp_exact_iff_exact,
    postcomp_exact_iff_exact]

end LinearEquiv

namespace LinearMap

variable {R : Type*} [Semiring R] {M₁ M₂ M₃ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [Module R M₁] [Module R M₂] [Module R M₃] {f : M₁ →ₗ[R] M₂}
  {g : M₂ →ₗ[R] M₃} {p₁ : Submodule R M₁} {p₂ : Submodule R M₂} {p₃ : Submodule R M₃}

/-- *Exactness of restrictions to submodules.* For linear maps $`f : M_1 \to M_2`,
$`g : M_2 \to M_3` carrying submodules $`p_1 \to p_2 \to p_3`, the restricted pair is exact exactly
when {lean}`f` maps {lean}`p₁` onto the part of {lean}`p₂` killed by {lean}`g`. -/
theorem exact_restrict_iff (hf : ∀ x ∈ p₁, f x ∈ p₂) (hg : ∀ x ∈ p₂, g x ∈ p₃) :
    Function.Exact (f.restrict hf) (g.restrict hg) ↔ p₁.map f = p₂ ⊓ ker g := by
  rw [exact_iff, ker_restrict, range_restrict, eq_comm,
    ← (Submodule.map_injective_of_injective p₂.injective_subtype).eq_iff,
    Submodule.map_comap_subtype, Submodule.map_comap_subtype,
    inf_eq_right.2 (Submodule.map_le_iff_le_comap.2 hf)]

/-- The restriction $`p_2 \to p_3` of a linear map {lean}`g` carrying {lean}`p₂` into {lean}`p₃` is
surjective exactly when {lean}`g` maps {lean}`p₂` onto {lean}`p₃`. -/
theorem surjective_restrict_iff (hg : ∀ x ∈ p₂, g x ∈ p₃) :
    Function.Surjective (g.restrict hg) ↔ p₂.map g = p₃ := by
  rw [← range_eq_top, range_restrict, Submodule.comap_subtype_eq_top]
  exact ⟨fun h ↦ le_antisymm (Submodule.map_le_iff_le_comap.2 hg) h, fun h ↦ h.ge⟩

end LinearMap
