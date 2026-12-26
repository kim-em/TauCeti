/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.PID
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariants of finite-dimensional representations

For a representation $`W : \operatorname{FDRep}(R, G)` of a group $`G` over a commutative ring $`R`,
equivariant morphisms out of the monoidal unit $`\mathbb{1}_{\operatorname{FDRep}(R, G)}` identify
$`R`-linearly with the submodule of $`G`-invariant vectors ({name}`Representation.invariants` of
{name}`FDRep.ρ` for $`W`) by evaluation at $`1 : R`
({forward}`FDRep.tensorUnitHomEquivInvariants`). Under this equivalence,
postcomposition with an endomorphism $`\varphi : W \longrightarrow W` corresponds to the restriction
of $`\varphi` to {name}`Representation.invariants` of {name}`FDRep.ρ` for $`W`
({forward}`FDRep.conj_tensorUnitHomEquivInvariants_rightComp`).

When $`R = k` is a field, $`G` is finite, and $`|G|` is invertible in $`k`, composing $`\varphi`
with the averaging projection {name}`Representation.averageMap` of {name}`FDRep.ρ` for $`W` extends
that restriction by zero on a complement, so the trace of postcomposition with $`\varphi` on
$`\mathbb{1}_{\operatorname{FDRep}(k, G)} \longrightarrow W` equals the group average
$`|G|^{-1} \sum_{g \in G} \operatorname{tr}_W(\varphi \circ \rho(g))`
({forward}`FDRep.trace_rightComp_tensorUnit`).

## Main definitions

* {forward}`FDRep.tensorUnitHomEquivInvariants`: the $`R`-linear equivalence between
  $`\mathbb{1}_{\operatorname{FDRep}(R, G)} \longrightarrow W` and {name}`Representation.invariants`
  of {name}`FDRep.ρ` for $`W`, built from {name}`FDRep.forget₂HomLinearEquiv` and
  {name}`Rep.trivialHomEquivInvariants`.

## Main results

* {forward}`FDRep.map_mem_invariants`: a morphism in $`\operatorname{FDRep}(R, G)` carries
  $`G`-invariant vectors to $`G`-invariant vectors.
* {forward}`FDRep.conj_tensorUnitHomEquivInvariants_rightComp`: postcomposition on
  $`\mathbb{1}_{\operatorname{FDRep}(R, G)} \longrightarrow W` conjugates across
  {forward}`FDRep.tensorUnitHomEquivInvariants` to the restriction to invariants.
* {forward}`FDRep.trace_rightComp_tensorUnit`: when $`|G|` is invertible in $`k`, the trace of
  postcomposition with $`\varphi : W \longrightarrow W` on
  $`\mathbb{1}_{\operatorname{FDRep}(k, G)} \longrightarrow W` equals
  $`|G|^{-1} \sum_{g \in G} \operatorname{tr}_W(\varphi \circ \rho(g))`.
-/

public section

open CategoryTheory MonoidalCategory

universe u v

namespace FDRep

section CommRing

variable {R : Type u} {G : Type v} [CommRing R] [Group G]

/-- An equivariant morphism in {lean}`FDRep R G` carries {lean}`G`-invariant vectors to
{lean}`G`-invariant vectors. -/
theorem map_mem_invariants {W W' : FDRep R G} (φ : W ⟶ W') {v : W}
    (hv : v ∈ Representation.invariants W.ρ) :
    φ.hom.hom.hom v ∈ Representation.invariants W'.ρ := fun g ↦ by
  rw [← LinearMap.comp_apply, ← hom_hom_hom_comm φ g, LinearMap.comp_apply, hv g]

/-- Morphisms out of the trivial representation {lean}`𝟙_ (FDRep R G)` identify {lean}`R`-linearly
with the submodule {lean}`Representation.invariants W.ρ` of {lean}`G`-invariant vectors by
evaluation at $`1 : R`. -/
noncomputable def tensorUnitHomEquivInvariants (W : FDRep R G) :
    (𝟙_ (FDRep R G) ⟶ W) ≃ₗ[R] Representation.invariants W.ρ :=
  (FDRep.forget₂HomLinearEquiv (𝟙_ (FDRep R G)) W).symm ≪≫ₗ
    Rep.trivialHomEquivInvariants ((forget₂ (FDRep R G) (Rep R G)).obj W)

/-- {name}`tensorUnitHomEquivInvariants` evaluates a morphism out of {lean}`𝟙_ (FDRep R G)` at
$`1 : R`. -/
@[simp]
theorem coe_tensorUnitHomEquivInvariants_apply (W : FDRep R G) (f : 𝟙_ (FDRep R G) ⟶ W) :
    (tensorUnitHomEquivInvariants W f : W) = f.hom.hom.hom 1 :=
  -- `forget₂ (FDRep R G) (Rep R G)` sends `𝟙_ (FDRep R G)` definitionally to `Rep.trivial R G R`
  -- and keeps underlying linear maps.
  Rep.coe_trivialHomEquivInvariants_apply ((forget₂ (FDRep R G) (Rep R G)).obj W)
    ((forget₂ (FDRep R G) (Rep R G)).map f)

/-- The inverse of {name}`tensorUnitHomEquivInvariants` sends an invariant vector {lean}`x` to
{lean}`LinearMap.toSpanSingleton R W x` on underlying modules. -/
@[simp]
theorem tensorUnitHomEquivInvariants_symm_apply_hom_hom_hom (W : FDRep R G)
    (x : Representation.invariants W.ρ) :
    ((tensorUnitHomEquivInvariants W).symm x).hom.hom.hom = LinearMap.toSpanSingleton R W x :=
  let W' : Rep R G := (forget₂ (FDRep R G) (Rep R G)).obj W
  have hg : ((forget₂ (FDRep R G) (Rep R G)).map ((tensorUnitHomEquivInvariants W).symm x) :
      Rep.trivial R G R ⟶ W') = (Rep.trivialHomEquivInvariants W').symm x :=
    -- `forget₂ (FDRep R G) (Rep R G)` sends `𝟙_ (FDRep R G)` definitionally to `Rep.trivial R G R`.
    FDRep.forget₂_map_forget₂HomLinearEquiv (𝟙_ (FDRep R G)) W
      ((Rep.trivialHomEquivInvariants W').symm x)
  LinearMap.ext fun r ↦
    (congrArg (fun φ : Rep.trivial R G R ⟶ W' ↦ (φ.hom r : W)) hg).trans
      ((Rep.trivialHomEquivInvariants_symm_apply_hom W' x r).trans
        (LinearMap.toSpanSingleton_apply R W x r).symm)

/-- Postcomposition with $`\varphi : W \longrightarrow W` on {lean}`𝟙_ (FDRep R G) ⟶ W` corresponds
under {name}`tensorUnitHomEquivInvariants` to the restriction of {lean}`φ` to
{lean}`Representation.invariants W.ρ`. -/
theorem conj_tensorUnitHomEquivInvariants_rightComp {W : FDRep R G} (φ : W ⟶ W) :
    (tensorUnitHomEquivInvariants W).conj (Linear.rightComp R (𝟙_ (FDRep R G)) φ) =
      φ.hom.hom.hom.restrict (fun _ hv ↦ map_mem_invariants φ hv) := by
  ext ⟨v, hv⟩
  simp only [LinearMap.restrict_apply, LinearEquiv.conj_apply_apply, Linear.rightComp_apply,
    coe_tensorUnitHomEquivInvariants_apply, Action.comp_hom, FGModuleCat.hom_hom_comp,
    LinearMap.comp_apply, tensorUnitHomEquivInvariants_symm_apply_hom_hom_hom]
  exact congrArg φ.hom.hom.hom (LinearMap.toSpanSingleton_apply_one R W v)

end CommRing

section Trace

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G] [Invertible (Nat.card G : k)]

/-- When $`|G|` is invertible in {lean}`k`, the trace of postcomposition with
$`\varphi : W \longrightarrow W` on {lean}`𝟙_ (FDRep k G) ⟶ W` equals the group average
$`|G|^{-1} \sum_{g \in G} \operatorname{tr}_W(\varphi \circ \rho(g))`. -/
theorem trace_rightComp_tensorUnit {W : FDRep k G} (φ : W ⟶ W) :
    LinearMap.trace k (𝟙_ (FDRep k G) ⟶ W) (Linear.rightComp k (𝟙_ (FDRep k G)) φ) =
      (Nat.card G : k)⁻¹ * ∑ g : G, LinearMap.trace k W (φ.hom.hom.hom ∘ₗ W.ρ g) := by
  have : Invertible (Fintype.card G : k) :=
    invertibleOfNonzero (Fintype.card_eq_nat_card (α := G) ▸ Invertible.ne_zero (Nat.card G : k))
  have hmem : ∀ w : W,
      (φ.hom.hom.hom ∘ₗ Representation.averageMap W.ρ) w ∈ Representation.invariants W.ρ :=
    fun w ↦ map_mem_invariants φ (Representation.averageMap_invariant W.ρ w)
  have hres : φ.hom.hom.hom.restrict (fun _ hv ↦ map_mem_invariants φ hv) =
      (φ.hom.hom.hom ∘ₗ Representation.averageMap W.ρ).restrict (fun w _ ↦ hmem w) := by
    ext ⟨v, hv⟩
    simp only [LinearMap.restrict_apply, LinearMap.comp_apply,
      Representation.averageMap_id W.ρ v hv]
  have havg : φ.hom.hom.hom ∘ₗ Representation.averageMap W.ρ =
      (Nat.card G : k)⁻¹ • ∑ g : G, (φ.hom.hom.hom ∘ₗ W.ρ g) := by
    rw [Representation.averageMap_eq_invOf_card_smul_norm, Representation.norm,
      LinearMap.comp_smul, invOf_eq_inv, Fintype.card_eq_nat_card]
    ext w
    simp [LinearMap.sum_apply]
  rw [← LinearMap.trace_conj' _ (tensorUnitHomEquivInvariants W),
    conj_tensorUnitHomEquivInvariants_rightComp, hres,
    LinearMap.trace_restrict_eq_of_forall_mem (Representation.invariants W.ρ) _ hmem, havg,
    map_smul, map_sum, smul_eq_mul]

end Trace

end FDRep
