/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The vertex form of the dimer Gibbs property

Let $`\Lambda` be a finite set of vertices and $`F = E(\Lambda)` the edges with both endpoints in
$`\Lambda` ({name}`SimpleGraph.insideEdges`). A configuration $`\omega` matches $`\Lambda` inside
$`\Lambda` ({name}`SimpleGraph.IsMatchedIn`) when every vertex of $`\Lambda` lies in an edge of $`F`
of value {name}`true`.

For a dimer configuration $`\omega` matching $`\Lambda` inside $`\Lambda`, the edges leaving
$`\Lambda` have value {name}`false`, so the completion set of $`\omega` at $`F` consists of the
gluings to $`\omega` of the perfect matchings of the subgraph induced on $`\Lambda`
({name}`SimpleGraph.IsDimerConfiguration.isDimerConfiguration_updateFinset_insideEdges_iff`), and
the partition function $`Z^w_F(\omega)` is the same for all such $`\omega`
({forward}`SimpleGraph.dimerPartitionFunction_insideEdges_congr`): it is the partition function of
the dimer model on $`\Lambda`.

*Vertex form* ({forward}`SimpleGraph.IsDimerGibbs.measure_eq_of_isMatchedIn`): for a dimer Gibbs
measure $`\mu` with positive weights, conditionally on the configuration off $`F` (on a finite set
$`E \setminus F`, where $`E` contains every edge sharing a vertex with an edge of $`F`) and on all
vertices of $`\Lambda` being matched inside $`\Lambda`, the configuration on $`F` has the Boltzmann
law: for every dimer configuration $`\omega` matching $`\Lambda` inside $`\Lambda`,
$`\mu[\omega]_E = w(\omega \cap F) / Z^w_F(\omega) \cdot \mu([\omega]_{E \setminus F} \cap \{\Lambda \text{ matched inside } \Lambda\})`.
The event that $`\Lambda` is matched inside contains $`[\omega]_{E \setminus F}` up to a $`\mu`-null
set ({forward}`SimpleGraph.IsDimerGibbs.measure_inter_setOf_isMatchedIn`), so this is the cylinder
identity summed over the completion set
({name}`SimpleGraph.IsDimerGibbs.ofReal_mul_measure_setOf_forall_mem_notMem_eq`).

## References

* V. Gorin, _Lectures on random lozenge tilings_, Cambridge Stud. Adv. Math. 193 (2021),
  Definition 13.4.
-/

public section

open MeasureTheory Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- *The partition function inside {lean}`Λ` does not depend on the outside.* Two dimer
configurations matching every vertex of {lean}`Λ` inside {lean}`Λ` have the same partition function
on the edges inside {lean}`Λ`. -/
theorem dimerPartitionFunction_insideEdges_congr (w : G.edgeSet → ℝ) {Λ : Finset V}
    {ω₁ ω₂ : G.edgeSet → Bool} (h₁ : G.IsDimerConfiguration ω₁) (h₂ : G.IsDimerConfiguration ω₂)
    (hΛ₁ : G.IsMatchedIn Λ ω₁) (hΛ₂ : G.IsMatchedIn Λ ω₂) :
    G.dimerPartitionFunction w (G.insideEdges Λ) ω₁ =
      G.dimerPartitionFunction w (G.insideEdges Λ) ω₂ :=
  dimerPartitionFunction_congr_of_isDimerConfiguration w _ h₁ h₂ fun _ he hef =>
    h₁.eq_of_isMatchedIn h₂ hΛ₁ hΛ₂ he hef

variable {w : G.edgeSet → ℝ} {μ : Measure (G.edgeSet → Bool)}

/-- Let {lean}`ω` be a dimer configuration matching every vertex of {lean}`Λ` inside {lean}`Λ`, and
{lean}`E` a set containing every edge sharing a vertex with an edge inside {lean}`Λ`. Under a dimer
Gibbs measure, the configurations agreeing with {lean}`ω` on {lean}`E` off the edges inside
{lean}`Λ` almost surely match {lean}`Λ` inside {lean}`Λ`. -/
theorem IsDimerGibbs.measure_inter_setOf_isMatchedIn (hμ : G.IsDimerGibbs w μ) {Λ : Finset V}
    {E : Finset G.edgeSet}
    (hE : ∀ e ∈ G.insideEdges Λ, ∀ e' : G.edgeSet,
      (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) → e' ∈ E)
    {ω : G.edgeSet → Bool} (hω : G.IsDimerConfiguration ω) (hΛ : G.IsMatchedIn Λ ω) :
    μ ({η | ∀ e ∈ E, e ∉ G.insideEdges Λ → η e = ω e} ∩ {η | G.IsMatchedIn Λ η}) =
      μ {η | ∀ e ∈ E, e ∉ G.insideEdges Λ → η e = ω e} := by
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hμ.ae_isDimerConfiguration] with η hη
  classical
  refine ⟨fun h => h.1, fun h => ⟨h, isMatchedIn_iff_subset.2 fun v hv => ?_⟩⟩
  obtain ⟨⟨f, hf, hvf⟩, hout⟩ := hω.mem_dimerCoveredVertices_iff.1 (isMatchedIn_iff_subset.1 hΛ hv)
  refine hη.mem_dimerCoveredVertices_iff.2 ⟨⟨f, hf, hvf⟩, fun e he hηe hve => ?_⟩
  exact hout e he (h e (hE f hf e ⟨v, hvf, hve⟩) he ▸ hηe) hve

/-- *The vertex form of the dimer Gibbs property.* Let {lean}`μ` be dimer Gibbs for a positive
weight {lean}`w`, {lean}`Λ` a finite set of vertices, and {lean}`E` a finite set containing every
edge sharing a vertex with an edge inside {lean}`Λ`. For every dimer configuration {lean}`ω`
matching {lean}`Λ` inside {lean}`Λ`,
$`\mu[\omega]_E = w(\omega \cap E(\Lambda)) / Z^w_{E(\Lambda)}(\omega) \cdot \mu([\omega]_{E \setminus E(\Lambda)} \cap \{\Lambda \text{ is matched inside } \Lambda\})`:
conditionally on the configuration outside {lean}`Λ` and on all vertices of {lean}`Λ` being matched
inside {lean}`Λ`, the law on the edges inside {lean}`Λ` is the Boltzmann law of the perfect
matchings of {lean}`Λ`, whose partition function does not depend on {lean}`ω`
({name}`SimpleGraph.dimerPartitionFunction_insideEdges_congr`). -/
theorem IsDimerGibbs.measure_eq_of_isMatchedIn (hw : ∀ e, 0 < w e) (hμ : G.IsDimerGibbs w μ)
    {Λ : Finset V} {E : Finset G.edgeSet}
    (hE : ∀ e ∈ G.insideEdges Λ, ∀ e' : G.edgeSet,
      (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) → e' ∈ E)
    {ω : G.edgeSet → Bool} (hω : G.IsDimerConfiguration ω) (hΛ : G.IsMatchedIn Λ ω) :
    μ {η | ∀ e ∈ E, η e = ω e} =
      ENNReal.ofReal (G.dimerWeight w (G.insideEdges Λ) ω /
          G.dimerPartitionFunction w (G.insideEdges Λ) ω) *
        μ ({η | ∀ e ∈ E, e ∉ G.insideEdges Λ → η e = ω e} ∩ {η | G.IsMatchedIn Λ η}) := by
  rw [hμ.measure_inter_setOf_isMatchedIn hE hω hΛ,
    hμ.ofReal_mul_measure_setOf_forall_mem_notMem_eq hw hE hω]

end SimpleGraph
