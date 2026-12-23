/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Curves.Node.DeltaInvariant
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# The arithmetic genus of a prestable curve and its dual graph

Let $`X` be a prestable curve over a field $`K`, a proper connected curve with at worst nodes, and
let $`\nu : X^{\nu} \longrightarrow X` be the blowup of its singular subscheme, the finite
modification separating the branches at every node
({name}`AlgebraicGeometry.Scheme.isModification_blowupToBase_singularLocus`). The structure sheaf
sequence
$`0 \longrightarrow \mathcal{O}_X \longrightarrow \nu_* \mathcal{O}_{X^{\nu}} \longrightarrow Q \longrightarrow 0`
compares the cohomology of $`X` with that of the regular curve $`X^{\nu}`, whose components are the
vertices of the dual graph of $`X` ({name}`AlgebraicGeometry.Scheme.dualGraph`). Its cokernel $`Q`
is supported at the nodes, and the dimension $`\delta = \dim_K \Gamma(X, Q)` of its global sections
is the total $`\delta`-invariant of $`X`.

This file proves:

* {forward}`AlgebraicGeometry.Scheme.genus_add_card_vertex_dualGraph`: over an algebraically closed
  field, the *genus formula with $`\delta`-invariant*

  $`p_a(X) + \#V = \Sigma_v g_v + 1 + \delta`,

  where $`V` is the set of vertices of the dual graph and $`g_v` the genus of the component of
  $`X^{\nu}` at $`v`. The global functions on $`X` and on each component of $`X^{\nu}` are the
  constants, so $`\chi(\mathcal{O}_X) = 1 - p_a(X)` and
  $`\chi(\mathcal{O}_{X^{\nu}}) = \Sigma_v (1 - g_v)`, and the structure sheaf sequence gives
  $`\chi(\mathcal{O}_{X^{\nu}}) = \chi(\mathcal{O}_X) + \delta`.
* {forward}`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus_dualGraph`: the *genus formula*
  $`p_a(X) = \Sigma_v g_v + b_1`, the arithmetic genus {name}`TauCeti.DualGraph.arithmeticGenus` of
  the dual graph. Each node contributes one to $`\delta`
  ({name (full := AlgebraicGeometry.Scheme.finrank_globalSections_cokernel_blowupToBase_singularLocus_eq_natCard)}`Scheme.finrank_globalSections_cokernel_blowupToBase_singularLocus_eq_natCard`),
  so that $`\delta` is the number of edges of the dual graph, and $`b_1 = \#E - \#V + 1`.

## References

* [The Stacks Project, Lemma 53.19.3](https://stacks.math.columbia.edu/tag/0CE4) and
  [Lemma 33.41.1](https://stacks.math.columbia.edu/tag/0C45).
* R. Hartshorne, _Algebraic Geometry_, Exercise IV.1.8.
* J.-P. Serre, _Algebraic Groups and Class Fields_, Chapter IV, §1, Proposition 1.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

variable {ι : Type v} (p : ι → (X ↘ Spec (.of K)).smoothLocus)

/-- Over an algebraically closed field, the Euler characteristic of the structure sheaf of the
blowup is the sum of $`1 - g_v` over the vertices of the dual graph. -/
private theorem eulerCharBelow_blowup [IsAlgClosed K] :
    let := X.singularLocusBlowupOver K
    Modules.eulerCharBelow K (X.singularLocus K).blowup
        (InvertibleSheaf.trivial (X.singularLocus K).blowup).obj 2 =
      ∑ v, (1 - ((X.dualGraph p).genus v : ℤ)) := by
  intro
  let e := X.dualGraphVertexEquiv p
  have hcover : ⨆ v, X.blowupComponent (e v) = ⊤ := by
    rw [e.iSup_comp (g := X.blowupComponent), X.iSup_blowupComponent_eq_top K]
  have hdisj : Pairwise (Function.onFun Disjoint fun v ↦ X.blowupComponent (e v)) :=
    fun v w hvw ↦ X.pairwise_disjoint_blowupComponent K (e.injective.ne hvw)
  rw [eulerCharBelow_eq_sum_clopenCover _ K hcover hdisj _ 2 fun i _ v ↦ Module.Finite.equiv
    (Modules.cohomologyBaseLinearEquivOfIso K (InvertibleSheaf.restrictTrivialObjIso
      (X.blowupComponent (e v)).ι) i).symm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine (Modules.eulerCharBelow_congr K (InvertibleSheaf.restrictTrivialObjIso
      (X.blowupComponent (e v)).ι) 2).trans ?_
  -- the global functions on a component are integral over `K`, hence constants
  rw [dualGraph_genus]
  exact eulerCharBelow_trivial_eq_one_sub_genus_of_surjective K
    (IsAlgClosed.ringHom_bijective_of_isIntegral _
      (Modules.isIntegral_baseRingToGlobalSections _ K)).2

/-- *The genus formula with $`\delta`-invariant.* For a prestable curve {lean}`X` over an
algebraically closed field {lean}`K`, with dual graph of vertex set $`V` and vertex genera $`g_v`,
let $`\nu : X^{\nu} \longrightarrow X` be the blowup of the singular subscheme and
$`\delta = \dim_K \Gamma(X, Q)` for the cokernel $`Q` of
$`\mathcal{O}_X \longrightarrow \nu_* \mathcal{O}_{X^{\nu}}`. Then
$`p_a(X) + \#V = \Sigma_v g_v + 1 + \delta`. -/
theorem genus_add_card_vertex_dualGraph [IsAlgClosed K] :
    X.genus K + Fintype.card (X.dualGraph p).Vertex =
      ∑ v, (X.dualGraph p).genus v + 1 +
        Module.finrank K Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit
          (X.singularLocus K).blowupToBase.toRingCatSheafHom) : X.Modules), ⊤) := by
  let := X.singularLocusBlowupOver K
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : IsReduced X := hnodal.isReduced
  have : Surjective (X.singularLocus K).blowupToBase :=
    X.surjective_blowupToBase_singularLocus hnodal
  have : IsFinite (X.singularLocus K).blowupToBase := X.isFinite_blowupToBase_singularLocus hnodal
  have : IsModification (X.singularLocus K).blowupToBase :=
    X.isModification_blowupToBase_singularLocus hnodal
  have : IsSchemeTheoreticallyDominant (X.singularLocus K).blowupToBase := .of_isDominant _
  have := X.isOver_blowupToBase_singularLocus (K := K)
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have := X.isProper_blowup_singularLocus hnodal
  have : Nonempty X := (X ↘ Spec (.of K)).surjective.nonempty
  have hχ := Modules.eulerCharBelow_trivial_eq_add_of_isModification K
    (X.topologicalKrullDim_le_one_of_atWorstNodal hnodal) (X.singularLocus K).blowupToBase
  -- the global functions on `X` are the constants, as `X` is geometrically reduced and
  -- geometrically connected
  have : GeometricallyReduced (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne.geometricallyReduced
  rw [X.eulerCharBelow_blowup p, eulerCharBelow_trivial_eq_one_sub_genus_of_surjective K
    (X.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected K).2]
    at hχ
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    at hχ
  zify
  linarith

/-- *The genus formula.* For a prestable curve {lean}`X` over an algebraically closed field
{lean}`K`, the arithmetic genus $`p_a(X) = \dim_K H^1(X, \mathcal{O}_X)` is the arithmetic genus
$`\Sigma_v g_v + b_1` of its dual graph, where $`g_v` is the genus of the component of the
normalization at the vertex $`v` and $`b_1` is the first Betti number of the graph. -/
theorem genus_eq_arithmeticGenus_dualGraph [IsAlgClosed K] :
    X.genus K = (X.dualGraph p).arithmeticGenus := by
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  -- the `δ`-invariant is the number of nodes, which are the edges of the dual graph
  have hE : Nat.card ↥(((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) =
      Fintype.card (X.dualGraph p).Edge :=
    (Nat.card_congr (X.dualGraphEdgeEquiv p)).symm.trans Nat.card_eq_fintype_card
  have hδ := (X.finrank_globalSections_cokernel_blowupToBase_singularLocus_eq_natCard hnodal).trans
    hE
  have h := X.genus_add_card_vertex_dualGraph p
  rw [hδ] at h
  have hb := (X.dualGraph p).firstBetti_add_card_vertex
  rw [DualGraph.arithmeticGenus_def]
  omega

end AlgebraicGeometry.Scheme
