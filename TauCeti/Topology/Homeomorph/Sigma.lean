/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The disjoint union of subspaces of the summands

For subsets $`t(i)` of spaces $`X(i)`, the subset {forward_lean}`Set.univ.sigma t` of the disjoint
union $`\Sigma i, X i`, which consists of the points $`\langle i, x\rangle` with $`x \in t i`, is
homeomorphic to the disjoint union $`\Sigma i, t i` of the subspaces
({forward}`Homeomorph.Set.univSigma`). This is the homeomorphism counterpart of Mathlib's
{name (scope := "Mathlib.Logic.Equiv.Sigma")}`Equiv.Set.sigma` for the full index set. It identifies
a disjoint union of subspaces, for instance of the bases of a family of relative CW complexes, with
the coproduct of the subspaces.

A function on a product $`(\Sigma i, X i) \times B` is continuous as soon as it is continuous on
each $`X i \times B` ({forward}`continuous_sigma_prod`), and likewise for
$`B \times (\Sigma i, X i)` ({forward}`continuous_prod_sigma`): Mathlib's
{name}`Homeomorph.sigmaProdDistrib` identifies the product with the disjoint union of the products
$`X i \times B`.

## Main definitions

* {forward}`Homeomorph.Set.univSigma`: the homeomorphism
  $`\operatorname{univ}.\operatorname{sigma}(t) \cong \Sigma i, t(i)`.
-/

public section

open Set Topology

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- For subsets $`t(i)` of the spaces $`X(i)`, the subspace {lean}`univ.sigma t` of {lean}`Σ i, X i`
is homeomorphic to the disjoint union {lean}`Σ i, t i` of the subspaces $`t(i)`. -/
noncomputable def Homeomorph.Set.univSigma (t : ∀ i, Set (X i)) :
    (_root_.Set.univ.sigma t) ≃ₜ Σ i, t i :=
  ((isEmbedding_sigmaMap (f₁ := id) (f₂ := fun i (x : t i) ↦ (x : X i)) Function.injective_id).2
      fun _ ↦ IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr <| (sigma_univ_range_eq (f := fun i (x : t i) ↦ (x : X i))).symm.trans <|
      by simp only [Subtype.range_coe])
    |>.symm

/-- The inverse of {name}`Homeomorph.Set.univSigma` sends the point {lean}`x` of the subspace
$`t(i)` to the point $`\langle i, x\rangle` of {lean}`Σ i, X i`. -/
@[simp]
theorem Homeomorph.Set.coe_univSigma_symm_apply (t : ∀ i, Set (X i)) (x : Σ i, t i) :
    ((Homeomorph.Set.univSigma t).symm x : Σ i, X i) = ⟨x.1, x.2⟩ :=
  (rfl)

/-- {name}`Homeomorph.Set.univSigma` sends the point $`\langle i, x\rangle` of {lean}`univ.sigma t`
to the point {lean}`x` of the subspace {lean}`t i`. -/
@[simp]
theorem Homeomorph.Set.univSigma_apply (t : ∀ i, Set (X i)) {i : ι} {x : X i}
    (hx : (⟨i, x⟩ : Σ i, X i) ∈ _root_.Set.univ.sigma t) :
    Homeomorph.Set.univSigma t ⟨⟨i, x⟩, hx⟩ = ⟨i, x, (mem_sigma_iff.1 hx).2⟩ :=
  (Homeomorph.Set.univSigma t).symm.injective (Subtype.ext (by simp))

/-- A function on {lean}`(Σ i, X i) × B` is continuous when it is continuous on each
$`X i \times B`. -/
theorem continuous_sigma_prod {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {F : (Σ i, X i) × B → Z} (h : ∀ i, Continuous fun q : X i × B ↦ F (⟨i, q.1⟩, q.2)) :
    Continuous F :=
  ((continuous_sigma (f := fun p : Σ i, X i × B ↦ F (⟨p.1, p.2.1⟩, p.2.2)) h).comp
    Homeomorph.sigmaProdDistrib.continuous).congr fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- A function on {lean}`B × (Σ i, X i)` is continuous when it is continuous on each
$`B \times X i`. -/
theorem continuous_prod_sigma {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {F : B × (Σ i, X i) → Z} (h : ∀ i, Continuous fun q : B × X i ↦ F (q.1, ⟨i, q.2⟩)) :
    Continuous F :=
  ((continuous_sigma_prod (F := F ∘ Prod.swap) fun i ↦ (h i).comp continuous_swap).comp
    continuous_swap).congr fun _ ↦ rfl
