/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.GroupTheory.GroupAction.ConjAct
import scripts.DocRoles

set_option doc.verso true

/-!
# The topology of pointwise convergence on monoid homomorphisms

For monoids $`M` and $`N` with $`N` topological, the set $`\operatorname{Hom}(M, N)` of monoid
homomorphisms carries the topology of pointwise convergence, induced from the product topology on
$`M \to N`. For a finitely generated group $`\Gamma` and a topological group $`H`, the space
$`\operatorname{Hom}(\Gamma, H)` with this topology is the space of representations of $`\Gamma` in
$`H` on which $`H` acts by conjugation, and whose quotient by that action is the starting point of
character varieties.

The topology is a scoped instance, {forward}`TauCeti.PointwiseTopology.topology`, available after
{syntax command}`open scoped TauCeti.PointwiseTopology`. The same topology on additive homomorphisms
$`\operatorname{Hom}_{+}(M, N)` is the scoped instance
{forward}`TauCeti.PointwiseTopology.addTopology`, with the additive forms
{forward}`TauCeti.PointwiseTopology.isEmbedding_coeFn_addMonoidHom`,
{forward}`TauCeti.PointwiseTopology.continuous_eval_addMonoidHom`,
{forward}`TauCeti.PointwiseTopology.continuous_iff_addMonoidHom` and
{forward}`TauCeti.PointwiseTopology.isClosedEmbedding_coeFn_addMonoidHom` of the basic results
below.

A generating family $`s : S \to \Gamma` of a group identifies $`\operatorname{Hom}(\Gamma, H)` with
a subspace of $`H^S` by evaluation
({forward}`TauCeti.PointwiseTopology.isEmbedding_eval_generators`), a closed subspace when $`H` is
Hausdorff ({forward}`TauCeti.PointwiseTopology.isClosedEmbedding_eval_generators`). In particular a
homomorphism-valued map is continuous as soon as its values at the generators are
({forward}`TauCeti.PointwiseTopology.continuous_iff_of_closure_eq_top`). For a free group the
evaluation at a basis is a homeomorphism ({forward}`FreeGroupBasis.liftHomeomorph`). Both results
come from the behaviour of precomposition: precomposition with a surjective homomorphism is an
embedding, closed when the source monoids are groups and the target is T1
({forward}`MonoidHom.isClosedEmbedding_precomp_of_surjective`). These precomposition lemmas, and the
layout of the induced topology with its {name}`T2Space` and {name}`CompactSpace` instances, adapt
{name (scope := "Mathlib.Algebra.Category.Ring.Topology")}`CommRingCat.HomTopology.isEmbedding_precomp_of_surjective`
and
{name (scope := "Mathlib.Algebra.Category.Ring.Topology")}`CommRingCat.HomTopology.isClosedEmbedding_precomp_of_surjective`
in {module -checked}`Mathlib.Algebra.Category.Ring.Topology` (Andrew Yang and Christian Merten) from
ring homomorphisms to monoid homomorphisms.

The conjugation action of $`H` on $`\operatorname{Hom}(M, H)` is jointly continuous
({forward}`TauCeti.PointwiseTopology.continuous_conjAct_smul`), and automorphisms of $`M` act by
homeomorphisms.

## Main definitions

* {forward}`TauCeti.PointwiseTopology.topology`: the topology of pointwise convergence on
  $`\operatorname{Hom}(M, N)`, and {forward}`TauCeti.PointwiseTopology.addTopology` on
  $`\operatorname{Hom}_{+}(M, N)`.
* {forward}`MulEquiv.monoidHomCongrLeftHomeomorph`: precomposition with an isomorphism, as a
  homeomorphism.
* {forward}`FreeGroupBasis.liftHomeomorph`: for a free group with basis indexed by $`\iota`, the
  homeomorphism $`(\iota \to H) \simeq_t \operatorname{Hom}(G, H)`.

## Main results

* {forward}`TauCeti.PointwiseTopology.isClosedEmbedding_coeFn`: for Hausdorff $`N`, the
  homomorphisms form a closed subspace of $`M \to N`.
* {forward}`MonoidHom.isEmbedding_precomp_of_surjective` and
  {forward}`MonoidHom.isClosedEmbedding_precomp_of_surjective`: precomposition with a surjection.
* {forward}`TauCeti.PointwiseTopology.isEmbedding_eval_generators` and
  {forward}`TauCeti.PointwiseTopology.isClosedEmbedding_eval_generators`: evaluation at a generating
  family.
* {forward}`TauCeti.PointwiseTopology.continuous_conjAct_smul`: continuity of conjugation.

## References

* A. S. Sikora, _Character varieties_, Trans. Amer. Math. Soc. 364 (2012), 5173–5208, §5 (the space
  $`\operatorname{Hom}(\Gamma, G)` and its embedding in $`G^m` given by $`m` generators of
  $`\Gamma`).
-/

public section

open Topology

namespace TauCeti.PointwiseTopology

section MulOneClass

variable {M N : Type*} [MulOneClass M] [MulOneClass N] [TopologicalSpace N]

/-- The topology of pointwise convergence on the monoid homomorphisms {lean}`M →* N`: the coarsest
topology for which every evaluation $`\rho \mapsto \rho x` is continuous, induced from the product
topology on $`M \to N`. It is a scoped instance in the namespace TauCeti.PointwiseTopology. -/
@[expose, implicit_reducible, to_additive addTopology
/-- The topology of pointwise convergence on the additive homomorphisms `M →+ N`: the coarsest
topology for which every evaluation `ρ ↦ ρ x` is continuous, induced from the product topology on
`M → N`. It is a scoped instance in the namespace `TauCeti.PointwiseTopology`. -/]
def topology : TopologicalSpace (M →* N) :=
  .induced (fun ρ ↦ ⇑ρ) Pi.topologicalSpace

attribute [implicit_reducible] addTopology
attribute [scoped instance] topology addTopology

/-- The topology of pointwise convergence is the topology induced from the product topology. -/
@[to_additive addTopology_eq_induced]
theorem topology_eq_induced :
    (topology : TopologicalSpace (M →* N)) = .induced (fun ρ ↦ ⇑ρ) Pi.topologicalSpace :=
  (rfl)

/-- Forgetting that a homomorphism is multiplicative embeds {lean}`M →* N` in $`M \to N`. -/
@[to_additive isEmbedding_coeFn_addMonoidHom
/-- Forgetting that a homomorphism is additive embeds `M →+ N` in `M → N`. -/]
theorem isEmbedding_coeFn : IsEmbedding fun ρ : M →* N ↦ (ρ : M → N) :=
  ⟨⟨topology_eq_induced⟩, DFunLike.coe_injective⟩

/-- Evaluation at an element is continuous. -/
@[to_additive (attr := continuity, fun_prop) continuous_eval_addMonoidHom]
theorem continuous_eval (x : M) : Continuous fun ρ : M →* N ↦ ρ x :=
  (continuous_apply x).comp isEmbedding_coeFn.continuous

/-- A map into {lean}`M →* N` is continuous exactly when its composite with every evaluation is. -/
@[to_additive continuous_iff_addMonoidHom
/-- A map into `M →+ N` is continuous exactly when its composite with every evaluation is. -/]
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → M →* N} :
    Continuous f ↔ ∀ x, Continuous fun y ↦ f y x :=
  isEmbedding_coeFn.isInducing.continuous_iff.trans continuous_pi_iff

@[to_additive instT2SpaceAddMonoidHom]
instance instT2Space [T2Space N] : T2Space (M →* N) :=
  isEmbedding_coeFn.t2Space

/-- For a Hausdorff target with continuous multiplication, the homomorphisms form a closed
subspace of $`M \to N`. -/
@[to_additive isClosedEmbedding_coeFn_addMonoidHom
/-- For a Hausdorff target with continuous addition, the homomorphisms form a closed subspace of
`M → N`. -/]
theorem isClosedEmbedding_coeFn [ContinuousMul N] [T2Space N] :
    IsClosedEmbedding fun ρ : M →* N ↦ (ρ : M → N) :=
  ⟨isEmbedding_coeFn, MonoidHom.isClosed_range_coe M N⟩

@[to_additive instCompactSpaceAddMonoidHom]
instance instCompactSpace [ContinuousMul N] [T2Space N] [CompactSpace N] :
    CompactSpace (M →* N) :=
  isClosedEmbedding_coeFn.compactSpace

end MulOneClass

end TauCeti.PointwiseTopology

open scoped TauCeti.PointwiseTopology

/-- A word in a free group depends continuously on the values assigned to the generators. -/
@[continuity, fun_prop]
theorem FreeGroup.continuous_lift_apply {α H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (w : FreeGroup α) : Continuous fun f : α → H ↦ FreeGroup.lift f w := by
  induction w with
  | one => simpa using continuous_const
  | of x => simpa using continuous_apply x
  | inv_of x hx => simpa using hx.inv
  | mul x y hx hy =>
    simp only [_root_.map_mul]
    exact hx.mul hy

namespace MonoidHom

variable {M M' N P : Type*} [MulOneClass M] [MulOneClass M'] [MulOneClass N] [MulOneClass P]
  [TopologicalSpace N] [TopologicalSpace P]

/-- Postcomposition with a continuous homomorphism is continuous. -/
@[continuity, fun_prop]
theorem continuous_postcomp (β : N →* P) (hβ : Continuous β) :
    Continuous fun ρ : M →* N ↦ β.comp ρ :=
  TauCeti.PointwiseTopology.continuous_iff.2 fun x ↦
    hβ.comp (TauCeti.PointwiseTopology.continuous_eval x)

/-- Precomposition with a homomorphism is continuous. -/
@[continuity, fun_prop]
theorem continuous_precomp (α : M' →* M) : Continuous fun ρ : M →* N ↦ ρ.comp α :=
  TauCeti.PointwiseTopology.continuous_iff.2 fun x ↦ TauCeti.PointwiseTopology.continuous_eval (α x)

/-- Precomposition with a surjective homomorphism is an embedding: a homomorphism $`\rho` is
determined by $`\rho \circ \alpha`, and each value of $`\rho` is a value of $`\rho \circ \alpha`. -/
theorem isEmbedding_precomp_of_surjective {α : M' →* M} (hα : Function.Surjective α) :
    IsEmbedding fun ρ : M →* N ↦ ρ.comp α := by
  refine ⟨.of_comp (continuous_precomp α)
    ((continuous_pi fun x ↦ continuous_apply (Function.surjInv hα x)).comp
      TauCeti.PointwiseTopology.isEmbedding_coeFn.continuous) ?_, fun _ _ h ↦ (cancel_right hα).1 h⟩
  convert TauCeti.PointwiseTopology.isEmbedding_coeFn.isInducing using 1
  ext ρ x
  simp [Function.surjInv_eq hα x]

/-- For groups {lean}`Γ`, {lean}`Γ'` and a T1 target monoid, precomposition with a surjective
homomorphism {lean}`α : Γ' →* Γ` is a closed embedding: its image consists of the homomorphisms that
are trivial on the kernel of {lean}`α`. -/
theorem isClosedEmbedding_precomp_of_surjective {Γ Γ' N : Type*} [Group Γ] [Group Γ'] [Monoid N]
    [TopologicalSpace N] [T1Space N] {α : Γ' →* Γ} (hα : Function.Surjective α) :
    IsClosedEmbedding fun ρ : Γ →* N ↦ ρ.comp α := by
  refine ⟨isEmbedding_precomp_of_surjective hα, ?_⟩
  have hrange : Set.range (fun ρ : Γ →* N ↦ ρ.comp α) = ⋂ w ∈ α.ker, {ρ' | ρ' w = 1} := by
    ext ρ'
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨ρ, rfl⟩ w hw
      simp [(mem_ker).1 hw]
    -- The values of `ρ'` are units, and `ρ'` factors through `α` as a homomorphism to `Nˣ`.
    · let ψ := α.liftOfSurjective hα ⟨ρ'.toHomUnits, fun w hw ↦ mem_ker.2 (Units.ext (h w hw))⟩
      exact ⟨(Units.coeHom N).comp ψ, ext fun w ↦ by simp [ψ]⟩
  rw [hrange]
  exact isClosed_biInter fun w _ ↦
    isClosed_singleton.preimage (TauCeti.PointwiseTopology.continuous_eval w)

end MonoidHom

namespace MulEquiv

variable {M M' N : Type*} [MulOneClass M] [MulOneClass M'] [Monoid N] [TopologicalSpace N]

/-- Precomposition with the inverse of an isomorphism {lean}`e : M ≃* M'` is a homeomorphism
{lean}`(M →* N) ≃ₜ (M' →* N)` for the topologies of pointwise convergence. -/
def monoidHomCongrLeftHomeomorph (e : M ≃* M') : (M →* N) ≃ₜ (M' →* N) where
  toEquiv := e.monoidHomCongrLeftEquiv
  continuous_toFun := MonoidHom.continuous_precomp e.symm.toMonoidHom
  continuous_invFun := MonoidHom.continuous_precomp e.toMonoidHom

@[simp]
theorem monoidHomCongrLeftHomeomorph_apply (e : M ≃* M') (ρ : M →* N) :
    e.monoidHomCongrLeftHomeomorph ρ = ρ.comp e.symm.toMonoidHom :=
  (rfl)

@[simp]
theorem monoidHomCongrLeftHomeomorph_symm_apply (e : M ≃* M') (ρ : M' →* N) :
    e.monoidHomCongrLeftHomeomorph.symm ρ = ρ.comp e.toMonoidHom :=
  (rfl)

end MulEquiv

namespace FreeGroupBasis

variable {ι G H : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- For a free group {lean}`G` with basis {lean}`b` indexed by {lean}`ι`, the bijection
{name}`FreeGroupBasis.lift` of $`b` between families $`\iota \to H` and homomorphisms {lean}`G →* H`
is a homeomorphism for the product topology and the topology of pointwise convergence. -/
def liftHomeomorph (b : FreeGroupBasis ι G) : (ι → H) ≃ₜ (G →* H) where
  toEquiv := b.lift
  continuous_toFun := TauCeti.PointwiseTopology.continuous_iff.2 fun x ↦ by
    simpa using FreeGroup.continuous_lift_apply (b.repr x)
  continuous_invFun := continuous_pi fun i ↦ TauCeti.PointwiseTopology.continuous_eval (b i)

@[simp]
theorem liftHomeomorph_apply (b : FreeGroupBasis ι G) (f : ι → H) :
    b.liftHomeomorph f = b.lift f :=
  (rfl)

@[simp]
theorem liftHomeomorph_symm_apply (b : FreeGroupBasis ι G) (ρ : G →* H) (i : ι) :
    b.liftHomeomorph.symm ρ i = ρ (b i) :=
  (rfl)

end FreeGroupBasis

namespace TauCeti.PointwiseTopology

section Generators

variable {Γ H S : Type*} [Group Γ] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {s : S → Γ}

/-- *Evaluation at generators is an embedding.* For a family $`s : S \to \Gamma` generating the
group {lean}`Γ`, the map $`\rho \mapsto \rho \circ s` embeds {lean}`Γ →* H` in the product
$`S \to H`. -/
theorem isEmbedding_eval_generators (hs : Subgroup.closure (Set.range s) = ⊤) :
    IsEmbedding fun ρ : Γ →* H ↦ ρ ∘ s := by
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hs
  convert (FreeGroupBasis.ofFreeGroup S).liftHomeomorph.symm.isEmbedding.comp
    (MonoidHom.isEmbedding_precomp_of_surjective (N := H) hsurj) using 1
  ext ρ i
  simp [FreeGroupBasis.ofFreeGroup_apply]

/-- *Evaluation at generators is a closed embedding.* For a family $`s : S \to \Gamma` generating
the group {lean}`Γ` and a Hausdorff topological group {lean}`H`, the map
$`\rho \mapsto \rho \circ s` identifies {lean}`Γ →* H` with a closed subspace of $`S \to H`. -/
theorem isClosedEmbedding_eval_generators [T2Space H] (hs : Subgroup.closure (Set.range s) = ⊤) :
    IsClosedEmbedding fun ρ : Γ →* H ↦ ρ ∘ s := by
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hs
  convert (FreeGroupBasis.ofFreeGroup S).liftHomeomorph.symm.isClosedEmbedding.comp
    (MonoidHom.isClosedEmbedding_precomp_of_surjective (N := H) hsurj) using 1
  ext ρ i
  simp [FreeGroupBasis.ofFreeGroup_apply]

/-- A map into {lean}`Γ →* H` is continuous exactly when its values at a generating family of
{lean}`Γ` depend continuously on the argument. -/
theorem continuous_iff_of_closure_eq_top (hs : Subgroup.closure (Set.range s) = ⊤)
    {X : Type*} [TopologicalSpace X] {f : X → Γ →* H} :
    Continuous f ↔ ∀ i, Continuous fun y ↦ f y (s i) :=
  (isEmbedding_eval_generators hs).isInducing.continuous_iff.trans continuous_pi_iff

end Generators

section Conjugation

variable {M H : Type*} [Monoid M] [Group H] [TopologicalSpace H]

/-- *Conjugation is jointly continuous*: the map $`(h, \rho) \mapsto h \rho h^{-1}` from
{lean}`H × (M →* H)` to {lean}`M →* H` is continuous. -/
@[continuity, fun_prop]
theorem continuous_conjAct_smul [IsTopologicalGroup H] :
    Continuous fun p : H × (M →* H) ↦ ConjAct.toConjAct p.1 • p.2 :=
  continuous_iff.2 fun x ↦ by
    simp only [MonoidHom.conjAct_smul_def, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply, MulAut.conj_apply, ConjAct.ofConjAct_toConjAct]
    exact (continuous_fst.mul ((continuous_eval x).comp continuous_snd)).mul continuous_fst.inv

/-- Conjugation by a fixed element of {lean}`H` is continuous on {lean}`M →* H`. -/
instance instContinuousConstSMulConjAct [ContinuousMul H] :
    ContinuousConstSMul (ConjAct H) (M →* H) where
  continuous_const_smul k :=
    MonoidHom.continuous_postcomp (MulAut.conj (ConjAct.ofConjAct k)).toMonoidHom
      ((continuous_mul_const _).comp (continuous_const_mul _))

/-- The based action $`\varphi \cdot \rho = \rho \circ \varphi^{-1}` of an automorphism of {lean}`M`
is continuous on {lean}`M →* N`. -/
instance instContinuousConstSMulMulAut {N : Type*} [Monoid N] [TopologicalSpace N] :
    ContinuousConstSMul (MulAut M) (M →* N) where
  continuous_const_smul φ := MonoidHom.continuous_precomp φ.symm.toMonoidHom

end Conjugation

end TauCeti.PointwiseTopology
