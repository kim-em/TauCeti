/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous functions on the cotangent bundle, read in charts

A function $`s(x, \xi)` of a point $`x` of a manifold $`M` modelled on $`\mathbb{R}^n` and a
covector $`\xi \in T^*_x M` is read in a chart $`e` as the function
$`(y, \eta) \mapsto s(e^{-1}(y), \langle \eta, \cdot \rangle \circ de)` on
$`\mathbb{R}^n \times \mathbb{R}^n` ({name}`TauCeti.chartCotangentSymbol`). The smooth homogeneous
functions of {name}`TauCeti.homogeneousCotangentSymbols` ask for smoothness of these readings in
every chart of the maximal atlas, and smoothness in one chart around each point suffices
({name}`TauCeti.mem_homogeneousCotangentSymbols_of_forall_exists`), because two readings differ by
the smooth change of variables $`(z, \eta) \mapsto (\tau(z), (d\tau_z^{-1})^\dagger \eta)` of the
transition $`\tau` ({name}`TauCeti.chartCotangentSymbol_eq_chartCotangentSymbol_trans`).

This file shows the same for continuity: a function on the cotangent bundle whose reading is
continuous on the chart target times all frequencies, in one chart of the maximal atlas around each
point, has continuous readings in every chart of the maximal atlas
({forward}`TauCeti.continuousOn_chartCotangentSymbol_of_forall_exists`). Continuity in charts is the
regularity of symbols that are only continuous, such as the lifts of homogeneous symbols from one
factor of a product manifold to the product, which are continuous but need not be smooth along the
covectors vanishing on that factor, and the homotopies of principal symbols along which the index is
invariant
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index.ContinuousHomotopy")}`TauCeti.index_sectionChartSobolevExtension_eq_of_continuous_homotopy`).

## Main results

* {forward}`TauCeti.continuousOn_chartCotangentSymbol_of_forall_exists`: continuity of the readings
  in one chart around each point gives continuity in every chart of the maximal atlas.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]

/-- *Continuity in one chart around each point suffices.* If every point of {lean}`M` lies in the
source of a chart of the maximal atlas in which the reading of a function {lean}`s` on the cotangent
bundle is continuous on the chart target times all frequencies, then the reading of {lean}`s` in
every chart of the maximal atlas is continuous there. -/
theorem continuousOn_chartCotangentSymbol_of_forall_exists
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
    (hloc : ∀ x, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M, x ∈ e.source ∧
      ContinuousOn (chartCotangentSymbol s e) (e.target ×ˢ univ))
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M) :
    ContinuousOn (chartCotangentSymbol s e) (e.target ×ˢ univ) := by
  intro p hp
  obtain ⟨e', he', hx, hs'⟩ := hloc (e.symm p.1)
  have hz : p.1 ∈ (e.symm.trans e').source := by simp [hp.1, hx]
  -- Near `p` the reading in `e` is the reading in `e'` after a smooth change of variables.
  exact (((hs'.continuousAt ((e'.open_target.prod isOpen_univ).mem_nhds
    ⟨((e.symm.trans e').map_source hz).1, mem_univ _⟩)).comp
    (contDiffAt_symm_trans_prodMk_adjoint_ringInverse_fderiv he he' hz).continuousAt).congr
    (chartCotangentSymbol_eventuallyEq_chartCotangentSymbol_trans s
      (IsManifold.maximalAtlas_subset_of_le (by simp) he)
      (IsManifold.maximalAtlas_subset_of_le (by simp) he') hz).symm).continuousWithinAt

end TauCeti
