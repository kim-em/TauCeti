/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FinitePresentation
public import TauCeti.RingTheory.Huber.NoetherianType.Quotient
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Complete
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Discrete

import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Noetherian
import scripts.DocRoles

set_option doc.verso true

/-!
# Noetherian type and Huber's standing class ascend along homomorphisms topologically of finite type

Let $`A` be a Huber ring of noetherian type (or in Huber's standing class) and $`\varphi : A \to B`
a ring homomorphism topologically of finite type, so that $`B` is an open quotient of the completion
of a weighted restricted power-series ring $`A\langle X_1, \ldots, X_k\rangle_T` with finite weights
$`T_i`. Then $`B` is again of noetherian type, and stays in Huber's standing class when $`A` is
(Huber 1994, Corollary 3.4; Huber 1996, (1.1.1); Wedhorn, Proposition 6.35 and Remark 6.37(1)). This
is the form in which the finiteness hypotheses of Huber's theory reach rational localisations and
algebras topologically of finite type.

The defining alternatives are treated separately.

* If $`A` is a strongly noetherian Tate ring, $`B` is Tate, complete and Hausdorff, and strongly
  noetherian ({name}`TauCeti.Huber.IsTopologicallyFiniteType.isStronglyNoetherian`).
* If $`A` has a noetherian ring of definition $`A_0` with ideal of definition $`I`, the ring of
  definition $`A_0\langle X\rangle_T` of $`A\langle X\rangle_T` is not noetherian in general, but
  modulo its ideal of definition $`I\langle X\rangle_T` it is a quotient of the polynomial ring over
  $`A_0` in one variable for each weighted variable $`t X_i` with $`t \in T_i`. Since the weights
  are finite, $`A_0\langle X\rangle_T / I\langle X\rangle_T` is noetherian, so the completed ring of
  definition $`\hat{A}_{0,T}` is noetherian
  ({name}`TauCeti.Huber.PairOfDefinition.isNoetherianRing_weighted_completion_ringOfDefinition`). If
  $`A` is also finite type over $`A_0`, adjoining the images of a finite generating set of $`A`
  together with the variables $`X_1, \ldots, X_k` to $`\hat{A}_{0,T}` produces an open subring
  containing the constants and variables, hence the whole completed weighted algebra
  ({name}`TauCeti.Huber.mem_of_mem_nhds_of_forall_weightedX_mem`). Passing along the open quotient
  map to $`B` preserves both noetherianity of the ring of definition and finite generation over it.
* If $`A` is discrete, $`A\langle X\rangle_T` and its completion are discrete, so any open quotient
  $`B` is discrete as well ({name}`TauCeti.Huber.IsTopologicallyFiniteType.discreteTopology`, from
  {module}`TauCeti.RingTheory.Huber.TopologicallyFiniteType.Discrete`).

No completeness is assumed of $`A` or of $`B`.

## Main results

* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.exists_pairOfDefinition_isNoetherianRing`: an
  algebra topologically of finite type over a Huber ring with a noetherian ring of definition has a
  noetherian ring of definition.
* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.exists_pairOfDefinition_isNoetherianRing_and_finiteType`:
  finite generation over a noetherian ring of definition likewise ascends along homomorphisms
  topologically of finite type.
* {forward}`TauCeti.Huber.IsNoetherianType.of_isTopologicallyFiniteType`: noetherian type ascends
  along homomorphisms topologically of finite type.
* {forward}`TauCeti.Huber.IsHuberStandard.of_isTopologicallyFiniteType`: Huber's standing class
  ascends along homomorphisms topologically of finite type.
* {forward}`TauCeti.Huber.IsHuberStandard.discreteTopology_or_isNoetherianRing_of_isTopologicallyFiniteType`:
  over a Huber ring in Huber's standing class, along any homomorphism topologically of finite type
  either the base is discrete or the target is a noetherian ring.
* {forward}`TauCeti.Huber.IsTopologicallyFiniteType.finitePresentation_of_comp`: when two composable
  maps are topologically of finite type over a base in Huber's standing class and the intermediate
  ring is discrete, finite presentation of their composite over a discrete base gives finite
  presentation of the second map.

## References

* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217
  (1994), §3, Corollary 3.4.
* R. Huber, _Étale Cohomology of Rigid Analytic Varieties and Adic Spaces_, (1.1.1) and §1.2.
* T. Wedhorn, _Adic Spaces_, Proposition 6.35 and Remark 6.37.
-/

public section

open UniformSpace

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] {φ : A →+* B}

omit [IsTopologicalRing B] in
/-- *A noetherian ring of definition ascends along a homomorphism topologically of finite type*
(Huber, Corollary 3.4(iii); Wedhorn, Proposition 6.35). If {lean}`A` has a noetherian ring of
definition and $`\varphi : A \to B` is topologically of finite type, then {lean}`B` has a noetherian
ring of definition. -/
theorem IsTopologicallyFiniteType.exists_pairOfDefinition_isNoetherianRing
    (P : PairOfDefinition A) [IsNoetherianRing P.ringOfDefinition]
    (hφ : IsTopologicallyFiniteType φ) :
    ∃ Q : PairOfDefinition B, IsNoetherianRing Q.ringOfDefinition := by
  obtain ⟨k, T, hTfin, hT, π, hπ, -⟩ := isTopologicallyFiniteType_iff.mp hφ
  have := P.isNoetherianRing_weighted_completion_ringOfDefinition hT hTfin
  exact ⟨(P.weighted hT).completion.map π hπ, inferInstance⟩

omit [IsTopologicalRing B] in
/-- *Finite generation over a noetherian ring of definition ascends along a homomorphism
topologically of finite type*: if {lean}`A` is finite type over a noetherian ring of definition and
$`\varphi : A \to B` is topologically of finite type, then {lean}`B` is finite type over a
noetherian ring of definition. -/
theorem IsTopologicallyFiniteType.exists_pairOfDefinition_isNoetherianRing_and_finiteType
    (P : PairOfDefinition A) [IsNoetherianRing P.ringOfDefinition]
    [Algebra.FiniteType P.ringOfDefinition A] (hφ : IsTopologicallyFiniteType φ) :
    ∃ Q : PairOfDefinition B,
      IsNoetherianRing Q.ringOfDefinition ∧ Algebra.FiniteType Q.ringOfDefinition B := by
  obtain ⟨k, T, hTfin, hT, π, hπ, -⟩ := isTopologicallyFiniteType_iff.mp hφ
  have := P.isNoetherianRing_weighted_completion_ringOfDefinition hT hTfin
  have := P.finiteType_weighted_completion hT
  exact ⟨(P.weighted hT).completion.map π hπ, inferInstance, inferInstance⟩

/-- *Noetherian type ascends along homomorphisms topologically of finite type* (Huber, Corollary
3.4; Wedhorn, Proposition 6.35 and Remark 6.37(1)). If {lean}`A` is a Huber ring of noetherian type
and $`\varphi : A \to B` is topologically of finite type, then {lean}`B` is of noetherian type.
Neither {lean}`A` nor {lean}`B` needs to be complete. -/
theorem IsNoetherianType.of_isTopologicallyFiniteType [IsHuberRing A] [IsNoetherianType A]
    [IsHuberRing B] (hφ : IsTopologicallyFiniteType φ) : IsNoetherianType B := by
  refine IsNoetherianType.elim ‹_› (fun P _ ↦ ?_) fun _ _ ↦ ?_
  · obtain ⟨Q, hQ⟩ := hφ.exists_pairOfDefinition_isNoetherianRing P
    exact .of_pairOfDefinition Q hQ
  · have := hφ.isTateRing
    let _ : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
    have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
    have := hφ.completeSpace; have := hφ.t2Space; have := hφ.isStronglyNoetherian
    infer_instance

/-- *Huber's standing class ascends along homomorphisms topologically of finite type* (Huber 1996,
(1.1.1) and §1.2). If {lean}`A` is in Huber's standing class and $`\varphi : A \to B` is
topologically of finite type into a Huber ring {lean}`B`, then {lean}`B` is in Huber's standing
class. Neither {lean}`A` nor {lean}`B` needs to be complete. -/
theorem IsHuberStandard.of_isTopologicallyFiniteType [IsHuberRing A] [IsHuberStandard A]
    [IsHuberRing B] (hφ : IsTopologicallyFiniteType φ) : IsHuberStandard B := by
  refine IsHuberStandard.elim ‹_› (fun P _ _ ↦ ?_) (fun _ _ ↦ ?_) fun _ ↦ ?_
  · obtain ⟨Q, hQ, hfg⟩ := hφ.exists_pairOfDefinition_isNoetherianRing_and_finiteType P
    exact .of_pairOfDefinition Q hQ hfg
  · have := hφ.isTateRing
    let _ : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
    have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
    have := hφ.completeSpace; have := hφ.t2Space; have := hφ.isStronglyNoetherian
    infer_instance
  · have := hφ.discreteTopology; infer_instance

omit [IsTopologicalRing B] in
/-- *Standing-class dichotomy along homomorphisms topologically of finite type*: if {lean}`A` is in
Huber's standing class and {lean}`γ : A →+* C` is topologically of finite type, then either
{lean}`A` is discrete or {lean}`C` is a noetherian ring. Indeed, in the two non-discrete
alternatives of {lean}`IsHuberStandard A`, {lean}`C` is either finite type over a noetherian ring of
definition or a strongly noetherian Tate ring, and hence noetherian in both cases. -/
theorem IsHuberStandard.discreteTopology_or_isNoetherianRing_of_isTopologicallyFiniteType
    [IsHuberRing A] [hA : IsHuberStandard A] {C : Type*} [CommRing C] [TopologicalSpace C]
    {γ : A →+* C} (hγ : IsTopologicallyFiniteType γ) :
    DiscreteTopology A ∨ IsNoetherianRing C := by
  refine hA.elim (fun Q _ _ ↦ Or.inr ?_) (fun _ _ ↦ Or.inr hγ.isNoetherianRing) Or.inl
  obtain ⟨Q', _, _⟩ := hγ.exists_pairOfDefinition_isNoetherianRing_and_finiteType Q
  exact Algebra.FiniteType.isNoetherianRing Q'.ringOfDefinition C

omit [IsTopologicalRing B] in
/-- *Right-cancellation of discrete finite presentation over Huber's standing class*: suppose
{lean}`A` lies in Huber's standing class, {lean}`ψ : A →+* C` and {lean}`φ : C →+* D` are
topologically of finite type, {lean}`C` is discrete, and {lean}`φ.comp ψ` is algebraically of finite
presentation whenever {lean}`A` is discrete. Then {lean}`φ` is algebraically of finite presentation.
By the standing-class dichotomy, either {lean}`A` is discrete (so finite-type {lean}`ψ` is cancelled
on the right from {lean}`φ.comp ψ` to deduce finite presentation of {lean}`φ`), or {lean}`C` is
noetherian (so algebraic finite type of {lean}`φ` upgrades to finite presentation). -/
theorem IsTopologicallyFiniteType.finitePresentation_of_comp [IsHuberRing A] [IsHuberStandard A]
    {C : Type*} [CommRing C] [TopologicalSpace C] [NonarchimedeanRing C]
    {D : Type*} [CommRing D] [TopologicalSpace D] {ψ : A →+* C} {φ : C →+* D}
    (hψ : IsTopologicallyFiniteType ψ) (hφ : IsTopologicallyFiniteType φ)
    (hfp : DiscreteTopology A → (φ.comp ψ).FinitePresentation) [DiscreteTopology C] :
    φ.FinitePresentation := by
  rcases IsHuberStandard.discreteTopology_or_isNoetherianRing_of_isTopologicallyFiniteType hψ with
    hDiscA | _
  · exact RingHom.FinitePresentation.of_comp_finiteType ψ (hfp hDiscA) hψ.finiteType
  · exact RingHom.FinitePresentation.of_finiteType.mp hφ.finiteType

end TauCeti.Huber
