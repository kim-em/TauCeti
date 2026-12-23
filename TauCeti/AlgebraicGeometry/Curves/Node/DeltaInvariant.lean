/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.Blowup
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Pushforward
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Conductor
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\delta`-invariant of a nodal curve

Let $`X` be a proper nodal curve over a field $`K`, with singular subscheme $`\Sigma`, and let
$`\nu : X^{\nu} \longrightarrow X` be the blowup of $`\Sigma`, the finite modification separating
the branches at every node. The *$`\delta`-invariant* of $`X` is $`\delta = \dim_K \Gamma(X, Q)` for
the cokernel $`Q` of $`\mathcal{O}_X \longrightarrow \nu_* \mathcal{O}_{X^{\nu}}`; it is the
correction term $`\chi(\mathcal{O}_{X^{\nu}}) = \chi(\mathcal{O}_X) + \delta` comparing the Euler
characteristics of $`X` and of $`X^{\nu}`
({name}`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_trivial_eq_add_of_isModification`), used in
the genus formula
{name (scope := "TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Genus")}`AlgebraicGeometry.Scheme.genus_add_card_vertex_dualGraph`.

This file proves that $`\delta` is the degree $`\dim_K \Gamma(\Sigma, \mathcal{O}_{\Sigma})` of the
singular subscheme
({forward}`AlgebraicGeometry.Scheme.finrank_globalSections_cokernel_blowupToBase_singularLocus`):
every node contributes the degree of its residue field. The conductor of $`\nu` is the ideal of
$`\Sigma` ({name}`AlgebraicGeometry.Scheme.conductor_blowupToBase_singularLocus`), and its inverse
image cuts out the branch scheme of $`X`, which is finite étale of rank two over $`\Sigma`
({name}`AlgebraicGeometry.Scheme.finrank_branchSchemeToSingularLocus`). The conductor count
$`\delta + \dim_K \Gamma(\Sigma, \mathcal{O}_{\Sigma}) = \dim_K \Gamma(\mathrm{branches})`
({name}`AlgebraicGeometry.Scheme.Hom.finrank_globalSections_cokernel_add_finrank_conductor`) then
reads $`\delta + \deg \Sigma = 2 \deg \Sigma`. Over a separably closed field every node is a
rational point, and $`\delta` is the number of nodes
({forward}`AlgebraicGeometry.Scheme.finrank_globalSections_cokernel_blowupToBase_singularLocus_eq_natCard`).

The proof uses that a nodal curve over a field has dimension at most one
({name}`AlgebraicGeometry.Scheme.topologicalKrullDim_le_one_of_atWorstNodal`), and that the blowup
$`X^{\nu}`, made a scheme over $`K` through $`\nu`
({name}`AlgebraicGeometry.Scheme.singularLocusBlowupOver`), is proper over $`K` when $`X` is
({name}`AlgebraicGeometry.Scheme.isProper_blowup_singularLocus`).

## References

* J.-P. Serre, _Algebraic Groups and Class Fields_, GTM 117, Chapter IV, §1.
* [The Stacks Project, Section 53.19, Tag 0C46](https://stacks.math.columbia.edu/tag/0C46): nodal
  curves.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]

variable [IsProper (X ↘ Spec (.of K))]

/-- *The $`\delta`-invariant of a proper nodal curve is the degree of its singular subscheme.* Let
{lean}`X` be a proper nodal curve over a field {lean}`K`, with singular subscheme $`\Sigma`, and let
$`Q` be the cokernel of $`\mathcal{O}_X \longrightarrow \nu_* \mathcal{O}` for the blowup $`\nu` of
$`\Sigma`. Then $`\dim_K \Gamma(X, Q) = \dim_K \Gamma(\Sigma, \mathcal{O}_{\Sigma})`, the dimension
of $`\Gamma(\Sigma, \mathcal{O}_{\Sigma})` written as the rank of $`\Sigma` over
$`\operatorname{Spec} K` at its point {lean}`s`. -/
theorem finrank_globalSections_cokernel_blowupToBase_singularLocus
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) (s : Spec (.of K)) :
    letI := hnodal.syntomic
    Module.finrank K Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit
        (X.singularLocus K).blowupToBase.toRingCatSheafHom) : X.Modules), ⊤) =
      ((X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K)).finrank s := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  let := X.singularLocusBlowupOver K
  have : IsFinite (X.singularLocus K).blowupToBase := X.isFinite_blowupToBase_singularLocus hnodal
  have : IsModification (X.singularLocus K).blowupToBase :=
    X.isModification_blowupToBase_singularLocus hnodal
  have : IsReduced X := hnodal.isReduced
  have : IsSchemeTheoreticallyDominant (X.singularLocus K).blowupToBase := .of_isDominant _
  have := X.isOver_blowupToBase_singularLocus (K := K)
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have := X.isProper_blowup_singularLocus hnodal
  have h := (X.singularLocus K).blowupToBase.finrank_globalSections_cokernel_add_finrank_conductor
    K (X.topologicalKrullDim_le_one_of_atWorstNodal hnodal) s
  rw [X.conductor_blowupToBase_singularLocus hnodal] at h
  -- The inverse image of `Σ` in the blowup is the branch scheme, of rank two over `Σ`.
  have : IsFinite (X.branchSchemeToSingularLocus K) := X.isFinite_branchSchemeToSingularLocus hnodal
  have : Etale (X.branchSchemeToSingularLocus K) := X.etale_branchSchemeToSingularLocus hnodal
  have := X.isFinite_singularLocus_subschemeι_comp hnodal
  have := X.etale_singularLocus_subschemeι_comp hnodal
  have hcomp : ((X.singularLocus K).comap (X.singularLocus K).blowupToBase).subschemeι ≫
        (X.singularLocus K).blowup ↘ Spec (.of K) =
      ((X.singularLocus K).comapIso (X.singularLocus K).blowupToBase ≪≫
          pullbackSymmetry _ _ ≪≫ (X.isPullback_branchScheme K).isoPullback.symm).hom ≫
        X.branchSchemeToSingularLocus K ≫ (X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K) := by
    rw [← comp_over (X.singularLocus K).blowupToBase (Spec (.of K))]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst_assoc,
      pullbackSymmetry_hom_comp_fst_assoc, IdealSheafData.comapIso_hom_snd_assoc,
      IdealSheafData.subschemeMap_subschemeι_assoc]
  rw [hcomp, Scheme.Hom.finrank_comp_left_of_isIso _
      (X.branchSchemeToSingularLocus K ≫ (X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K)),
    Scheme.Hom.finrank_comp (X.branchSchemeToSingularLocus K) _
      (X.finrank_branchSchemeToSingularLocus hnodal)] at h
  omega

/-- *Over a separably closed field, the $`\delta`-invariant counts the nodes.* For a proper nodal
curve {lean}`X` over a separably closed field {lean}`K`, with $`Q` as in
{name}`AlgebraicGeometry.Scheme.finrank_globalSections_cokernel_blowupToBase_singularLocus`,
$`\dim_K \Gamma(X, Q)` is the number of points of {lean}`X` outside its smooth locus: each node
contributes one. -/
theorem finrank_globalSections_cokernel_blowupToBase_singularLocus_eq_natCard [IsSepClosed K]
    (hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    letI := hnodal.syntomic
    Module.finrank K Γ((cokernel (SheafOfModules.unitToPushforwardObjUnit
        (X.singularLocus K).blowupToBase.toRingCatSheafHom) : X.Modules), ⊤) =
      Nat.card ↥(((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) := by
  have : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) := hnodal.syntomic
  let s : Spec (.of K) := IsLocalRing.closedPoint K
  have := X.isFinite_singularLocus_subschemeι_comp hnodal
  have := X.etale_singularLocus_subschemeι_comp hnodal
  -- the points of the singular subscheme are the nodes of `X`
  rw [X.finrank_globalSections_cokernel_blowupToBase_singularLocus hnodal s,
    ← Scheme.Hom.natCard_source_eq_finrank_of_etale
      ((X.singularLocus K).subschemeι ≫ X ↘ Spec (.of K)) s,
    ← Nat.card_range_of_injective (X.singularLocus K).subschemeι.isClosedEmbedding.injective,
    IdealSheafData.range_subschemeι, X.support_singularLocus_eq_compl_smoothLocus]

end AlgebraicGeometry.Scheme
