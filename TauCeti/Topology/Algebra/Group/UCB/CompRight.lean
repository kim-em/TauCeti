/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Algebra.Group.UCB.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback of bounded uniformly continuous functions along continuous homomorphisms

For a continuous homomorphism $`\varphi : G \to H` of topological groups, precomposition
$`f \mapsto f \circ \varphi` maps {name}`TauCeti.UCB` of $`H` to {name}`TauCeti.UCB` of $`G`: if
$`f(u \cdot y)` is uniformly close to $`f(y)` for all $`u` near $`1` in $`H`, then
$`f(\varphi(u) \cdot \varphi(x))` is uniformly close to $`f(\varphi(x))` for all $`u` near $`1` in
$`G`, by continuity of $`\varphi` at $`1`. This file bundles the pullback as a unital algebra
homomorphism

```
TauCeti.UCB.compRightAlgHom φ : UCB H →ₐ[ℝ] UCB G,
```

which preserves the pointwise order, does not increase the supremum norm and intertwines the left
translation $`L_{\varphi g}` of {name}`TauCeti.UCB` of $`H` with the left translation $`L_g` of
{name}`TauCeti.UCB` of $`G`. It is an isometry when $`\varphi` is surjective. Dually, a mean on
{name}`TauCeti.UCB` of $`G` pushes forward to a mean on {name}`TauCeti.UCB` of $`H`, which is how
amenability is transported along surjective continuous homomorphisms.

## Main definitions

* {forward}`TauCeti.UCB.compRightAlgHom` φ, {forward}`TauCeti.AddUCB.compRightAlgHom` φ: the
  pullback $`f \mapsto f \circ \varphi` along a continuous homomorphism $`\varphi : G \to H` (a
  {name}`ContinuousMonoidHom`, or {name}`ContinuousAddMonoidHom`).

## Main results

* {forward}`TauCeti.compContinuous_mem_ucb`, {forward}`TauCeti.compContinuous_mem_addUcb`:
  $`\operatorname{ucb}(H)` and $`\operatorname{addUcb}(H)` pull back into $`\operatorname{ucb}(G)`
  and $`\operatorname{addUcb}(G)`.
* {forward}`TauCeti.UCB.monotone_compRightAlgHom`,
  {forward}`TauCeti.AddUCB.monotone_compRightAlgHom`: the pullback preserves the pointwise order.
* {forward}`TauCeti.UCB.norm_compRightAlgHom_apply_le`,
  {forward}`TauCeti.UCB.norm_compRightAlgHom_apply` (and additive counterparts): the pullback does
  not increase the supremum norm, and preserves it when $`\varphi` is surjective.
* {forward}`TauCeti.UCB.compRightAlgHom_leftTranslation`,
  {forward}`TauCeti.AddUCB.compRightAlgHom_leftTranslation`:
  $`(L_{\varphi g} f) \circ \varphi = L_g (f \circ \varphi)`; likewise for right translations.
* {forward}`TauCeti.UCB.compRightAlgHom_id`, {forward}`TauCeti.UCB.compRightAlgHom_comp` (and
  additive counterparts): compatibility with the identity and with composition of homomorphisms.

## References

* B. Bekka, P. de la Harpe, A. Valette, _Kazhdan's Property (T)_, Appendix G.1.
-/

public section

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace TauCeti

variable {G H K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The pullback {lean}`fun x => f (φ x)` of a function in {lean}`ucb H` along a continuous
homomorphism {lean}`φ : G →ₜ* H` lies in {lean}`ucb G`. -/
@[to_additive compContinuous_mem_addUcb
  /-- The pullback `x ↦ f (φ x)` of a function in `addUcb H` along a continuous additive
  homomorphism `φ : G →ₜ+ H` lies in `addUcb G`. -/]
theorem compContinuous_mem_ucb {f : H →ᵇ ℝ} (hf : f ∈ ucb H) (φ : G →ₜ* H) :
    f.compContinuous φ.toContinuousMap ∈ ucb G := by
  have hφ : Tendsto φ (𝓝 1) (𝓝 1) := by
    simpa using φ.continuous.tendsto (1 : G)
  rw [mem_ucb_iff] at hf ⊢
  intro ε hε
  filter_upwards [hφ.eventually (hf ε hε)] with u hu x
  simpa using hu (φ x)

namespace UCB

/-- The pullback $`f \mapsto f \circ \varphi` along a continuous homomorphism {lean}`φ : G →ₜ* H`,
as a unital algebra homomorphism from {lean}`UCB H` to {lean}`UCB G`. -/
@[to_additive
  /-- The pullback `f ↦ f ∘ φ` along a continuous additive homomorphism `φ : G →ₜ+ H`, as a unital
  algebra homomorphism from `AddUCB H` to `AddUCB G`. -/]
def compRightAlgHom (φ : G →ₜ* H) : UCB H →ₐ[ℝ] UCB G where
  toFun f := ⟨(f : H →ᵇ ℝ).compContinuous φ.toContinuousMap, compContinuous_mem_ucb f.property φ⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The pullback $`f \circ \varphi` is the precomposition of {lean}`f` with {lean}`φ`. -/
@[to_additive /-- The pullback $`f \circ \varphi` is the precomposition of {lean}`f` with {lean}`φ`.
-/]
theorem coe_compRightAlgHom (φ : G →ₜ* H) (f : UCB H) :
    (compRightAlgHom φ f : G →ᵇ ℝ) = (f : H →ᵇ ℝ).compContinuous φ.toContinuousMap :=
  (rfl)

@[to_additive (attr := simp)]
theorem compRightAlgHom_apply (φ : G →ₜ* H) (f : UCB H) (x : G) :
    (compRightAlgHom φ f : G →ᵇ ℝ) x = (f : H →ᵇ ℝ) (φ x) :=
  (rfl)

/-- The pullback along the identity is the identity. -/
@[to_additive (attr := simp) /-- The pullback along the identity is the identity. -/]
theorem compRightAlgHom_id : compRightAlgHom (ContinuousMonoidHom.id G) = AlgHom.id ℝ (UCB G) :=
  (rfl)

/-- Pulling back along $`\psi \circ \varphi` is pulling back along {lean}`ψ` and then along
{lean}`φ`. -/
@[to_additive /-- Pulling back along $`\psi \circ \varphi` is pulling back along {lean}`ψ` and then
along {lean}`φ`. -/]
theorem compRightAlgHom_comp (ψ : H →ₜ* K) (φ : G →ₜ* H) :
    compRightAlgHom (ψ.comp φ) = (compRightAlgHom φ).comp (compRightAlgHom ψ) :=
  (rfl)

/-- The pullback preserves the pointwise order. -/
@[to_additive /-- The pullback preserves the pointwise order. -/]
theorem monotone_compRightAlgHom (φ : G →ₜ* H) : Monotone (compRightAlgHom φ) :=
  fun _ _ h => le_def.2 fun x => le_def.1 h (φ x)

/-- Along a surjective homomorphism, the pullback preserves and reflects the pointwise order. -/
@[to_additive (attr := simp)
  /-- Along a surjective additive homomorphism, the pullback preserves and reflects the pointwise
  order. -/]
theorem compRightAlgHom_le_compRightAlgHom_iff {φ : G →ₜ* H} (hφ : Function.Surjective φ)
    {f f' : UCB H} : compRightAlgHom φ f ≤ compRightAlgHom φ f' ↔ f ≤ f' := by
  refine ⟨fun h => le_def.2 fun y => ?_, fun h => monotone_compRightAlgHom φ h⟩
  obtain ⟨x, rfl⟩ := hφ y
  exact le_def.1 h x

/-- The pullback does not increase the supremum norm. -/
@[to_additive /-- The pullback does not increase the supremum norm. -/]
theorem norm_compRightAlgHom_apply_le (φ : G →ₜ* H) (f : UCB H) :
    ‖compRightAlgHom φ f‖ ≤ ‖f‖ :=
  (f : H →ᵇ ℝ).norm_compContinuous_le _

/-- Along a surjective homomorphism, the pullback preserves the supremum norm. -/
@[to_additive
  /-- Along a surjective additive homomorphism, the pullback preserves the supremum norm. -/]
theorem norm_compRightAlgHom_apply {φ : G →ₜ* H} (hφ : Function.Surjective φ) (f : UCB H) :
    ‖compRightAlgHom φ f‖ = ‖f‖ := by
  refine le_antisymm (norm_compRightAlgHom_apply_le φ f) ?_
  rw [AddSubgroupClass.coe_norm, AddSubgroupClass.coe_norm]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun y => ?_
  obtain ⟨x, rfl⟩ := hφ y
  exact (compRightAlgHom φ f : G →ᵇ ℝ).norm_coe_le_norm x

/-- The pullback intertwines left translation by {lean}`φ g` with left translation by {lean}`g`. -/
theorem compRightAlgHom_leftTranslation (φ : G →ₜ* H) (g : G) (f : UCB H) :
    compRightAlgHom φ (leftTranslation (φ g) f) = leftTranslation g (compRightAlgHom φ f) := by
  ext
  simp

/-- The pullback intertwines right translation by {lean}`φ g` with right translation by {lean}`g`.
-/
theorem compRightAlgHom_rightTranslation (φ : G →ₜ* H) (g : G) (f : UCB H) :
    compRightAlgHom φ (rightTranslation (φ g) f) = rightTranslation g (compRightAlgHom φ f) := by
  ext
  simp

end UCB

namespace AddUCB

variable {A B : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]

/-- The pullback intertwines left translation by {lean}`φ a` with left translation by {lean}`a`. -/
theorem compRightAlgHom_leftTranslation (φ : A →ₜ+ B) (a : A) (f : AddUCB B) :
    compRightAlgHom φ (leftTranslation (φ a) f) = leftTranslation a (compRightAlgHom φ f) := by
  ext
  simp

/-- The pullback intertwines right translation by {lean}`φ a` with right translation by {lean}`a`.
-/
theorem compRightAlgHom_rightTranslation (φ : A →ₜ+ B) (a : A) (f : AddUCB B) :
    compRightAlgHom φ (rightTranslation (φ a) f) = rightTranslation a (compRightAlgHom φ f) := by
  ext
  simp

end AddUCB

end TauCeti
