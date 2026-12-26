/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.UniformRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar actions on completions

Let $`R` be a topological ring and $`M` a topological $`R`-module whose uniformity is that of its
additive group, with each $`m \mapsto a \cdot m` uniformly continuous. Mathlib extends the action to
the separated completion $`\hat{M}` ({name}`UniformSpace.Completion.instModule`), with each
$`x \mapsto a \cdot x` uniformly continuous. This file shows that the action
$`R \times \hat{M} \to \hat{M}` is jointly continuous, so that $`\hat{M}` is again a topological
$`R`-module. The completed tensor product of topological modules uses it to make its completion a
topological module, the target of the maps induced on completions.

The proof checks the three neighbourhood conditions of {name}`ContinuousSMul.of_nhds_zero`. Closures
of neighbourhoods of $`0` in $`M` are neighbourhoods of $`0` in $`\hat{M}`, and $`a \cdot \cdot`
carries such a closure into the closure of the image, which gives continuity at $`(0, 0)`.
Continuity of $`a \mapsto a \cdot x` at $`0` for a fixed $`x \in \hat{M}` follows by approximating
$`x` by an element of $`M`.

The file also records two algebraic properties that a uniformly continuous action keeps on the
completion. An action by ring automorphisms of a topological ring extends to an action by ring
automorphisms of its completion, since both sides of
$`c \cdot (x \cdot y) = (c \cdot x) \cdot (c \cdot y)` are continuous and agree on the dense image
of the ring. A faithful action on a separated space stays faithful on its completion, which contains
the space. For instance a Galois group acting isometrically on a valued field acts faithfully by
ring automorphisms on its completion.

The action of $`c` on the completion is the unique continuous extension of $`c \cdot \cdot`. For an
algebra automorphism $`\sigma` acting through {name}`AlgEquiv.applyMulSemiringAction`, this
extension is {name}`UniformSpace.Completion.map` applied to σ.

## Main results

* {forward}`UniformSpace.Completion.continuousSMul`: the completion of a topological module is a
  topological module.
* {forward}`UniformSpace.Completion.instMulSemiringAction`: the completion of a topological ring
  with a uniformly continuous action by ring automorphisms carries the extended action by ring
  automorphisms.
* {forward}`UniformSpace.Completion.instFaithfulSMul`: the extension of a faithful action on a
  separated space to its completion is faithful.
* {forward}`UniformSpace.Completion.eq_smul_of_continuous`: the action of $`c` on the completion is
  the unique continuous extension of $`c \cdot \cdot`.
* {forward}`UniformSpace.Completion.algEquiv_smul_def`,
  {forward}`UniformSpace.Completion.algEquiv_smul_coe`: an algebra automorphism $`\sigma` acts on
  the completion by its extension {name}`UniformSpace.Completion.map` applied to σ, which is
  $`\sigma` on the image of the algebra. For instance this is the Galois action on $`\mathbb{C}_p`.
* {forward}`UniformSpace.Completion.algEquiv_restrictScalars_smul`: restricting the scalars of an
  algebra automorphism does not change its action on the completion.
-/

public section

open Filter Topology

namespace UniformSpace.Completion

variable {R M : Type*} [Ring R] [TopologicalSpace R] [AddCommGroup M]
  [Module R M] [UniformSpace M] [IsUniformAddGroup M] [ContinuousSMul R M]
  [UniformContinuousConstSMul R M]

/-- The action of {lean}`R` on $`\hat{M}` is continuous at $`(0, 0)`. -/
private theorem tendsto_smul_zero :
    Tendsto (fun p : R × Completion M ↦ p.1 • p.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
  intro U hU
  obtain ⟨C, ⟨hC, hCc⟩, hCU⟩ := (closed_nhds_basis (0 : Completion M)).mem_iff.mp hU
  have hC' : ((↑) : M → Completion M) ⁻¹' C ∈ 𝓝 (0 : M) :=
    (continuous_coe M).continuousAt (by simpa using hC)
  -- the action of `R` on `M` is continuous at `(0, 0)`
  have hsmul : Tendsto (fun p : R × M ↦ p.1 • p.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    simpa [← nhds_prod_eq] using (continuous_smul (M := R) (X := M)).tendsto ((0 : R), (0 : M))
  obtain ⟨N, hN, V, hV, hNV⟩ := mem_prod_iff.mp (hsmul hC')
  have hV' : closure (((↑) : M → Completion M) '' V) ∈ 𝓝 (0 : Completion M) := by
    simpa using (isDenseInducing_coe (α := M)).closure_image_mem_nhds hV
  refine mem_map.mpr (mem_of_superset (prod_mem_prod hN hV') ?_)
  rintro ⟨a, x⟩ ⟨ha, hx⟩
  -- `{x | a • x ∈ C}` is closed and contains the image of `V`, hence its closure
  have hsub : closure (((↑) : M → Completion M) '' V) ⊆ (fun x ↦ a • x) ⁻¹' C := by
    refine closure_minimal ?_ (hCc.preimage (continuous_const_smul a))
    rintro _ ⟨v, hv, rfl⟩
    simpa [← coe_smul] using hNV (Set.mk_mem_prod ha hv)
  exact hCU (hsub hx)

/-- *The completion of a topological module is a topological module*: the action of {lean}`R` on the
separated completion $`\hat{M}` is jointly continuous. -/
instance continuousSMul [IsTopologicalRing R] : ContinuousSMul R (Completion M) := by
  refine .of_nhds_zero tendsto_smul_zero (fun x ↦ ?_) fun a ↦ ?_
  · intro U hU
    obtain ⟨U', hU', hU'U⟩ := exists_nhds_zero_half hU
    obtain ⟨N, hN, O, hO, hNO⟩ := mem_prod_iff.mp (tendsto_smul_zero (R := R) (M := M) hU')
    -- approximate `x` by some `m ∈ M` with `x - m ∈ O`
    have hx : (fun y ↦ x - y) ⁻¹' O ∈ 𝓝 x :=
      (continuous_const.sub continuous_id : Continuous fun y : Completion M ↦ x - y).continuousAt
        (by simpa using hO)
    obtain ⟨m, hm⟩ := (denseRange_coe (α := M)).mem_nhds hx
    have hm' : Tendsto (fun a : R ↦ ((a • m : M) : Completion M)) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((continuous_coe M).comp (continuous_id.smul (continuous_const (y := m)))).tendsto (0 : R)
    refine mem_map.mpr ?_
    filter_upwards [hN, hm'.eventually_mem hU'] with a haN ham
    have h : a • x = ((a • m : M) : Completion M) + a • (x - m) := by
      rw [coe_smul, ← smul_add, add_sub_cancel]
    rw [Set.mem_preimage, h]
    have hmem := hNO (Set.mk_mem_prod haN hm)
    exact hU'U _ ham _ hmem
  · simpa using (continuous_const_smul a).tendsto (0 : Completion M)

section Ring

variable {G α : Type*} [Monoid G] [Ring α] [UniformSpace α] [IsUniformAddGroup α]
  [IsTopologicalRing α] [MulSemiringAction G α] [UniformContinuousConstSMul G α]

/-- A uniformly continuous action by ring automorphisms extends to an action by ring
automorphisms of the completion. -/
noncomputable instance instMulSemiringAction : MulSemiringAction G (Completion α) where
  __ := (inferInstance : DistribMulAction G (Completion α))
  smul_one c := by rw [← coe_one, ← coe_smul, smul_one]
  smul_mul c x y := induction_on₂ x y
    (isClosed_eq ((continuous_const_smul c).comp continuous_mul)
      (((continuous_const_smul c).comp continuous_fst).mul
        ((continuous_const_smul c).comp continuous_snd)))
    fun a b ↦ by simp only [← coe_mul, ← coe_smul, smul_mul']

end Ring

/-- The extension of a faithful action on a separated uniform space to its completion is
faithful. -/
@[to_additive /-- The extension of a faithful additive action on a separated uniform space to its
completion is faithful. -/]
instance instFaithfulSMul {G X : Type*} [UniformSpace X] [T0Space X] [SMul G X]
    [UniformContinuousConstSMul G X] [FaithfulSMul G X] : FaithfulSMul G (Completion X) :=
  ⟨fun h ↦ eq_of_smul_eq_smul fun x ↦ coe_injective X <| by rw [coe_smul, coe_smul, h]⟩

/-- *Uniqueness of the extended action.* A continuous map on the completion that agrees with
$`c \cdot \cdot` on the image of {lean}`X` is the action of {lean}`c`. -/
@[to_additive /-- *Uniqueness of the extended additive action.* A continuous map on the completion
that agrees with $`c +_{v} \cdot` on the image of {lean}`X` is the action of {lean}`c`. -/]
theorem eq_smul_of_continuous {M X : Type*} [UniformSpace X] [SMul M X]
    [UniformContinuousConstSMul M X] (c : M) {f : Completion X → Completion X}
    (hf : Continuous f) (h : ∀ x : X, f x = ((c • x : X) : Completion X)) : f = (c • ·) :=
  ext hf (continuous_const_smul c) fun x ↦ by rw [h, coe_smul]

section AlgEquiv

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [UniformSpace A]

/-- An algebra automorphism {lean}`σ` acts on the completion by its extension
{lean}`UniformSpace.Completion.map σ`. -/
theorem algEquiv_smul_def (σ : A ≃ₐ[R] A) (x : Completion A) : σ • x = Completion.map σ x := by
  simp only [smul_def, AlgEquiv.smul_def]

/-- On the image of {lean}`A`, the action of an algebra automorphism {lean}`σ` on the completion is
{lean}`σ`. -/
@[simp]
theorem algEquiv_smul_coe [UniformContinuousConstSMul (A ≃ₐ[R] A) A] (σ : A ≃ₐ[R] A) (x : A) :
    σ • (x : Completion A) = ((σ x : A) : Completion A) := by
  rw [← coe_smul, AlgEquiv.smul_def]

/-- Restricting the scalars of an algebra automorphism {lean}`σ` does not change its action on the
completion. -/
@[simp]
theorem algEquiv_restrictScalars_smul {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S A]
    [IsScalarTower R S A] (σ : A ≃ₐ[S] A) (x : Completion A) :
    σ.restrictScalars R • x = σ • x := by
  rw [algEquiv_smul_def, algEquiv_smul_def, AlgEquiv.coe_restrictScalars]

end AlgEquiv

end UniformSpace.Completion
