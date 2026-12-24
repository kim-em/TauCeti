/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import scripts.DocRoles

set_option doc.verso true

/-!
# Square partitions of unity for cut-off frames

Over a compact subset $`K` of a manifold, a fibre bundle has finitely many trivializations $`t_i` of
its atlas and smooth cutoffs $`g_i` with compact supports in their base sets such that
$`\sum_i g_i^2 = 1` on $`K` ({forward}`IsCompact.exists_sum_sq_eq_one_trivializationAt`). For a
complex vector bundle and a basis $`(b_j)` of its model fibre, these give the cut-off frame sections
$`g_i t_i^{-1} b_j`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame")}`Bundle.Trivialization.cutoffFrameSection`)
in which sections supported in $`K` expand
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame")}`ContMDiffSection.eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection`).
-/

public section

open Bundle Set
open scoped ContDiff Manifold

universe u

/-- *A square partition of unity subordinate to trivializations.* Let {lean}`K` be a compact subset
of a Hausdorff manifold modelled on a finite-dimensional space, and {lean}`F₀` a fibre bundle over
it. There are finitely many points $`c_i` and smooth functions $`g_i` with compact supports in the
base sets of the trivializations of {lean}`F₀` at $`c_i` such that $`\sum_i g_i^2 = 1` on {lean}`K`.
-/
theorem IsCompact.exists_sum_sq_eq_one_trivializationAt {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {K : Set M} (hK : IsCompact K) (W₀ : Type*) [TopologicalSpace W₀] (F₀ : M → Type*)
    [TopologicalSpace (TotalSpace W₀ F₀)] [∀ x, TopologicalSpace (F₀ x)] [FiberBundle W₀ F₀] :
    ∃ (ι : Type u) (_ : Fintype ι) (c : ι → M) (g : ι → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
      (∀ i, IsCompact (tsupport (g i)) ∧
        tsupport (g i) ⊆ (trivializationAt W₀ F₀ (c i)).baseSet) ∧
        ∀ x ∈ K, ∑ i, g i x ^ 2 = 1 :=
  hK.exists_sum_sq_eq_one I fun x _ ↦
    (trivializationAt W₀ F₀ x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
