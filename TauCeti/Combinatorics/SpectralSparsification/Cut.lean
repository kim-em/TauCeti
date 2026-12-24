/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SpectralSparsification.Network
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral approximation preserves cuts

For a set $`S` of vertices of an electrical network, the weight of the cut between $`S` and its
complement is $`\sum_{x \in S} \sum_{y \notin S} c(x, y)`. It is the Dirichlet energy of the
indicator of $`S` ({name}`TauCeti.ElectricalNetwork.dirichletEnergy_indicator`): the term
$`c x y (𝟙_S x - 𝟙_S y)^2` is $`c(x, y)` exactly when exactly one of $`x`, $`y` lies in $`S` (and
$`0` otherwise), and each such pair appears twice in the double sum of the energy. The cut weight is
{name}`TauCeti.WeightedGraph.cutWeight` of the conductance matrix.

Evaluating the energy bounds of an $`\varepsilon`-approximation at this indicator shows that every
cut of an $`\varepsilon`-approximation $`H` of $`N` weighs between $`1 - \varepsilon` and
$`1 + \varepsilon` times the same cut of $`N`
({forward}`TauCeti.SpectralSparsification.cutWeight_le_of_isApprox`). No hypothesis on
$`\varepsilon` is needed. So a spectral sparsifier is in particular a cut sparsifier.

## References

* D. A. Spielman, _Spectral and Algebraic Graph Theory_, 2019, §32.2, item 3.
-/

public section

open Finset

namespace TauCeti

namespace SpectralSparsification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- *An {lean}`ε`-approximation preserves cuts.* If {lean}`H` is an {lean}`ε`-approximation of
{lean}`N`, then for every set {lean}`S` of vertices the weight
$`\sum_{x \in S} \sum_{y \notin S} c(x, y)` of the cut between {lean}`S` and its complement in
{lean}`H` lies between $`1 - \varepsilon` and $`1 + \varepsilon` times its weight in {lean}`N`. -/
theorem cutWeight_le_of_isApprox {ε : ℝ} {N H : ElectricalNetwork V} (h : IsApprox ε N H)
    (S : Finset V) :
    (1 - ε) * ∑ x ∈ S, ∑ y ∈ Sᶜ, N.cond x y ≤ ∑ x ∈ S, ∑ y ∈ Sᶜ, H.cond x y ∧
      ∑ x ∈ S, ∑ y ∈ Sᶜ, H.cond x y ≤ (1 + ε) * ∑ x ∈ S, ∑ y ∈ Sᶜ, N.cond x y := by
  simpa only [ElectricalNetwork.dirichletEnergy_indicator, WeightedGraph.cutWeight_def,
    Matrix.of_apply] using
    isApprox_iff_dirichletEnergy.1 h fun x => if x ∈ S then 1 else 0

end SpectralSparsification

end TauCeti
