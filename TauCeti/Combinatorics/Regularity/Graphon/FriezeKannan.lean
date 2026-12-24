/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Regularity.Graphon.CutDiscrepancy
public import TauCeti.Combinatorics.Regularity.Graph.FriezeKannan
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite Frieze–Kannan weak regularity as graphon weak regularity

For a graph $`G` on {forward_lean}`Fin m` with $`0 < m`, lifting a vertex partition $`P` to the
unit-interval cell partition {name}`Finpartition.cellPartition` of $`P` preserves the part count
($`\#\operatorname{parts}(\operatorname{cellPartition}(P)) = \#\operatorname{parts}(P)`), preserves
and reflects refinement, identifies the size-weighted energy {name}`SimpleGraph.weightedEnergy` of
$`G` and $`P` with
{name (full := TauCeti.DenseGraphLimits.graphonPartitionEnergy)}`graphonPartitionEnergy`, and
divides the count-scaled cut discrepancy {name}`SimpleGraph.cutDiscrepancy` of $`G` and $`P` by
$`m^2` to give the normalized graphon cut-norm error against
{name (full := TauCeti.DenseGraphLimits.stepGraphonAvg)}`stepGraphonAvg`.

Consequently, a vertex partition $`P` satisfies the finite Frieze–Kannan weak-regularity bound
$`\#\operatorname{parts}(P) \le k` and
$`\operatorname{cutDiscrepancy}(G, P) \le \varepsilon \cdot m^2` if and only if
{name}`Finpartition.cellPartition` of $`P` satisfies the analytic weak-regularity bound
$`\#\operatorname{parts}(\operatorname{cellPartition}(P)) \le k` and
$`\operatorname{cutNorm}(\operatorname{volume}, \operatorname{toSymmKernel}(\operatorname{finiteGraphGraphon}(G)) - \operatorname{toSymmKernel}(\operatorname{stepGraphonAvg}(\ldots))) \le \varepsilon`
({name}`Finpartition.card_parts_cellPartition`,
{name}`SimpleGraph.cutNorm_finiteGraphGraphon_sub_stepGraphonAvg_le_iff`).

Transporting the finite theorems {name}`SimpleGraph.exists_refinement_weightedEnergy_add_sq_lt`,
{name}`SimpleGraph.frieze_kannan_refining`, and {name}`SimpleGraph.frieze_kannan_cutDiscrepancy`
along {name}`Finpartition.cellPartition` yields the analytic weak-regularity statements for
$`\operatorname{finiteGraphGraphon}(G)` ({forward}`SimpleGraph.frieze_kannan_cellPartition`,
{forward}`SimpleGraph.frieze_kannan_stepGraphonOfFinpartition`), with the additional guarantee that
the approximating measurable partition of the unit interval is induced by a partition of the
vertices rather than splitting individual vertex cells.

## Main results

* {forward}`SimpleGraph.exists_cellPartition_refinement_energy_add_sq_lt`: a cut-norm defect above
  $`\varepsilon` over {name}`Finpartition.cellPartition` of $`P` yields a refining vertex partition
  $`Q \le P` whose lifted cell partition has at most
  $`4 \cdot \#\operatorname{parts}(\operatorname{cellPartition}(P))` parts and raises
  {name (full := TauCeti.DenseGraphLimits.graphonPartitionEnergy)}`graphonPartitionEnergy` by more
  than $`\varepsilon^2`.
* {forward}`SimpleGraph.frieze_kannan_cellPartition_refining`: for $`\varepsilon > 0`, every vertex
  partition $`P_0` of {forward_lean}`Fin m` ($`0 < m`) has a refinement $`P \le P_0` whose lifted
  partition {name}`Finpartition.cellPartition` of $`P` refines $`\operatorname{cellPartition}(P_0)`,
  has
  $`\#\operatorname{parts}(\operatorname{cellPartition}(P)) \le 4^{\lceil 1 / \varepsilon^2 \rceil} \cdot \#\operatorname{parts}(\operatorname{cellPartition}(P_0))`,
  and approximates $`\operatorname{finiteGraphGraphon}(G)` within $`\varepsilon` in cut norm.
* {forward}`SimpleGraph.frieze_kannan_cellPartition`: analytic Frieze–Kannan weak regularity for
  $`\operatorname{finiteGraphGraphon}(G)` ($`\varepsilon > 0`, $`0 < m`), witnessed by
  {name}`Finpartition.cellPartition` of $`P` with
  $`\#\operatorname{parts}(\operatorname{cellPartition}(P)) \le 4^{\lceil 1 / \varepsilon^2 \rceil}`.
* {forward}`SimpleGraph.frieze_kannan_stepGraphonOfFinpartition`: approximation of
  $`\operatorname{finiteGraphGraphon}(G)` within $`\varepsilon` in both
  {name (full := TauCeti.DenseGraphLimits.cutNorm)}`cutNorm` and
  {name (full := TauCeti.DenseGraphLimits.cutDist)}`cutDist` by
  $`\operatorname{stepGraphonOfFinpartition}(P)` at {name}`SimpleGraph.edgeDensityIcc` of $`G`.
* {forward}`SimpleGraph.frieze_kannan_cellPartition_comap_symm`: the same comparison on any finite
  vertex type, relabelled along an equivalence with {forward_lean}`Fin m`.

## References

* A. Frieze, R. Kannan, _Quick approximation to matrices and applications_, Combinatorica 19
  (1999), 175–220.
* L. Lovász, _Large Networks and Graph Limits_, AMS Colloquium Publications 60 (2012), §9.2.
-/

public section

open Finset MeasureTheory TauCeti.DenseGraphLimits
open scoped unitInterval

namespace SimpleGraph

variable {m : ℕ} [NeZero m]

/-- *Cell-preserving analytic energy increment.* If the block average of
{lean}`finiteGraphGraphon G` over {lean}`P.cellPartition` fails to approximate
{lean}`finiteGraphGraphon G` within {lean}`ε` in cut norm ($`0 \le \varepsilon`), there is a vertex
refinement $`Q \le P` whose lifted partition {name}`Finpartition.cellPartition` of $`Q` has at most
four times as many parts and increases {name}`graphonPartitionEnergy` by strictly more than
$`\varepsilon^2`. -/
theorem exists_cellPartition_refinement_energy_add_sq_lt (G : SimpleGraph (Fin m))
    (P : Finpartition (univ : Finset (Fin m))) {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ε < cutNorm volume ((finiteGraphGraphon G).toSymmKernel -
      (stepGraphonAvg (μ := volume) P.cellPartition P.measurableSet_of_mem_cellPartition
        (finiteGraphGraphon G)).toSymmKernel)) :
    ∃ Q : Finpartition (univ : Finset (Fin m)),
      Q.cellPartition ≤ P.cellPartition ∧
        #Q.cellPartition.parts ≤ 4 * #P.cellPartition.parts ∧
        graphonPartitionEnergy volume P.cellPartition P.measurableSet_of_mem_cellPartition
            (finiteGraphGraphon G) + ε ^ 2 <
          graphonPartitionEnergy volume Q.cellPartition Q.measurableSet_of_mem_cellPartition
            (finiteGraphGraphon G) := by
  classical
  have hm : (0 : ℝ) < (m : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos m)) 2
  rw [G.cutNorm_finiteGraphGraphon_sub_stepGraphonAvg P, lt_div_iff₀ hm] at hbad
  have hbad' : ε * (Fintype.card (Fin m) : ℝ) ^ 2 < G.cutDiscrepancy P := by simpa using hbad
  obtain ⟨Q, hQP, hcard, henergy⟩ := G.exists_refinement_weightedEnergy_add_sq_lt P hε hbad'
  refine ⟨Q, Finpartition.cellPartition_mono hQP, ?_, ?_⟩
  · simpa only [Finpartition.card_parts_cellPartition] using hcard
  · simpa only [G.graphonPartitionEnergy_finiteGraphGraphon] using henergy

/-- *Frieze–Kannan weak regularity for {name}`finiteGraphGraphon`, refining cell-partition form.*
For $`\varepsilon > 0`, every vertex partition {lean}`P₀` of {lean}`Fin m` ($`0 < m`) has a
refinement $`P \le P_0` whose lifted partition {name}`Finpartition.cellPartition` of $`P` refines
{lean}`P₀.cellPartition`, has at most
$`4^{\lceil 1 / \varepsilon^2 \rceil} \cdot \#\operatorname{parts}(\operatorname{cellPartition}(P_0))`
parts, and approximates {lean}`finiteGraphGraphon G` within {lean}`ε` in cut norm. -/
theorem frieze_kannan_cellPartition_refining (G : SimpleGraph (Fin m))
    (P₀ : Finpartition (univ : Finset (Fin m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (univ : Finset (Fin m)),
      P.cellPartition ≤ P₀.cellPartition ∧
        #P.cellPartition.parts ≤ 4 ^ ⌈1 / ε ^ 2⌉₊ * #P₀.cellPartition.parts ∧
        cutNorm volume ((finiteGraphGraphon G).toSymmKernel -
          (stepGraphonAvg (μ := volume) P.cellPartition P.measurableSet_of_mem_cellPartition
            (finiteGraphGraphon G)).toSymmKernel) ≤ ε := by
  classical
  obtain ⟨P, hP, hcard, hcut⟩ := G.frieze_kannan_refining P₀ hε
  rw [Fintype.card_fin] at hcut
  refine ⟨P, Finpartition.cellPartition_mono hP, ?_,
    (G.cutNorm_finiteGraphGraphon_sub_stepGraphonAvg_le_iff P).2 hcut⟩
  simpa only [Finpartition.card_parts_cellPartition] using hcard

/-- *Analytic Frieze–Kannan weak regularity specialized to {name}`finiteGraphGraphon`.* For
$`\varepsilon > 0` and $`0 < m`, {lean}`finiteGraphGraphon G` admits a weak-regular measurable
partition of $`(I, \operatorname{volume})` of the form {name}`Finpartition.cellPartition` of $`P`,
with
$`\#\operatorname{parts}(\operatorname{cellPartition}(P)) \le 4^{\lceil 1 / \varepsilon^2 \rceil}`
and cut-norm defect at most {lean}`ε`. -/
theorem frieze_kannan_cellPartition (G : SimpleGraph (Fin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (univ : Finset (Fin m)),
      #P.cellPartition.parts ≤ 4 ^ ⌈1 / ε ^ 2⌉₊ ∧
        cutNorm volume ((finiteGraphGraphon G).toSymmKernel -
          (stepGraphonAvg (μ := volume) P.cellPartition P.measurableSet_of_mem_cellPartition
            (finiteGraphGraphon G)).toSymmKernel) ≤ ε := by
  classical
  obtain ⟨P, hcard, hcut⟩ := G.frieze_kannan_cutDiscrepancy hε
  rw [Fintype.card_fin] at hcut
  exact ⟨P, P.card_parts_cellPartition.trans_le hcard,
    (G.cutNorm_finiteGraphGraphon_sub_stepGraphonAvg_le_iff P).2 hcut⟩

/-- *Step-graphon approximation of {name}`finiteGraphGraphon` via
{name}`stepGraphonOfFinpartition`.* For $`\varepsilon > 0` and $`0 < m`, there is a vertex partition
$`P` of {lean}`Fin m` into at most $`4^{\lceil 1 / \varepsilon^2 \rceil}` parts such that
$`\operatorname{stepGraphonOfFinpartition}(P)` at {lean}`G.edgeDensityIcc` approximates
{lean}`finiteGraphGraphon G` within {lean}`ε` in both rectangle cut norm and graphon cut distance.
-/
theorem frieze_kannan_stepGraphonOfFinpartition (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (univ : Finset (Fin m)),
      #P.parts ≤ 4 ^ ⌈1 / ε ^ 2⌉₊ ∧
        cutNorm volume ((finiteGraphGraphon G).toSymmKernel -
          (stepGraphonOfFinpartition P (fun A B => G.edgeDensityIcc A.val B.val)
            (fun A B => G.edgeDensityIcc_comm A.val B.val)).toSymmKernel) ≤ ε ∧
        cutDist (finiteGraphGraphon G)
          (stepGraphonOfFinpartition P (fun A B => G.edgeDensityIcc A.val B.val)
            (fun A B => G.edgeDensityIcc_comm A.val B.val)) ≤ ε := by
  obtain ⟨P, hcard, hcut⟩ := G.frieze_kannan_cellPartition hε
  rw [P.card_parts_cellPartition] at hcard
  rw [G.stepGraphonAvg_finiteGraphGraphon_eq_stepGraphonOfFinpartition P] at hcut
  exact ⟨P, hcard, hcut, (cutDist_le_cutNorm_sub (finiteGraphGraphon G) _).trans hcut⟩

/-- *Analytic Frieze–Kannan comparison on any finite vertex type.* For $`\varepsilon > 0`, along
{lean}`e : V ≃ Fin m` with $`0 < m`, {lean}`G` has a vertex partition $`P` into at most
$`4^{\lceil 1 / \varepsilon^2 \rceil}` parts whose relabelled cell partition approximates
{lean}`finiteGraphGraphon (G.comap e.symm)` within {lean}`ε` in cut norm. -/
theorem frieze_kannan_cellPartition_comap_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : V ≃ Fin m) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finpartition (univ : Finset V),
      #P.parts ≤ 4 ^ ⌈1 / ε ^ 2⌉₊ ∧
        cutNorm volume ((finiteGraphGraphon (G.comap e.symm)).toSymmKernel -
          (stepGraphonAvg (μ := volume)
            ((P.copy (image_univ_equiv e.symm).symm).comap e.symm).cellPartition
            (Finpartition.measurableSet_of_mem_cellPartition _)
            (finiteGraphGraphon (G.comap e.symm))).toSymmKernel) ≤ ε := by
  classical
  obtain ⟨P, hcard, hcut⟩ := G.frieze_kannan_cutDiscrepancy hε
  exact ⟨P, hcard, (G.cutNorm_finiteGraphGraphon_sub_stepGraphonAvg_comap_symm_le_iff e P).2 hcut⟩

end SimpleGraph
