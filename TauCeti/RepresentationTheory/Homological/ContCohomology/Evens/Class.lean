/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Cochain
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialF2.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The index-two graph class of the Evens norm

For an open subgroup $`U` of index two and a continuous homomorphism
$`\alpha : U \to \operatorname{Multiplicative}(\mathbb{Z}/2)`, the two-point graph cochain
constructed in {module}`TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Cochain` is a
continuous $`2`-cocycle. This file takes its class in continuous cohomology.

The cochain formula uses an element $`s \notin U`, but its class does not. The difference between
the formulas attached to two such elements is the explicit continuous coboundary proved in
{name}`TauCeti.ContCohomology.evensGraphCochain_sub_evensGraphCochain`. Thus
{forward (full := TauCeti.ContCohomology.graphClass)}`graphClass` only takes the index-two
hypothesis, while
{forward (full := TauCeti.ContCohomology.graphClass_eq_cochainClass)}`graphClass_eq_cochainClass`
identifies it with the class of the graph cochain, read in Mathlib's homogeneous complex through
{name (full := TauCeti.ContCohomology.inhomogeneousCochain2)}`inhomogeneousCochain2`, for every
possible $`s`.

The raw formula is {lean}`ZMod 2`-valued. The coefficient object {name}`TauCeti.trivialF2` applied
to $`G` uses a universe lift, so {name}`TauCeti.trivialF2Equiv` crosses that lift before the
explicit degree-two comparison places the class in Mathlib's canonical continuous cohomology.

## Main definitions

* {forward}`TauCeti.ContCohomology.evensHomCocycleAmbient`: a continuous homomorphism $`\alpha` on a
  subgroup $`U`, as a continuous $`1`-cocycle of $`U` with the lifted trivial $`\mathbb{F}_2`
  coefficients of the ambient group. It represents the class of $`\alpha` to which the restriction,
  corestriction and cup products of the ambient group apply. On the whole group the corresponding
  cocycle is {name}`TauCeti.ContCohomology.evensHomCocycle` of
  {module}`TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialF2.Character`.
* {forward}`TauCeti.ContCohomology.evensGraphCocycle`: the lifted continuous graph $`2`-cocycle.
* {forward}`TauCeti.ContCohomology.explicitGraphClass`: the choice-free class of the graph cocycle
  in the explicit inhomogeneous model $`H^2`, which carries the explicit restriction, corestriction,
  cup and inflation operations.
* {forward}`TauCeti.ContCohomology.evensGraphCochainClass`: its canonical continuous-cohomology
  class for a specified $`s \notin U`.
* {forward}`TauCeti.ContCohomology.graphClass`: the choice-free graph class.

## Main results

* {forward}`TauCeti.ContCohomology.evensGraphCocycle_class_eq`: in explicit $`H^2`, the graph
  cocycles attached to two elements outside $`U` have the same class. This is the
  choice-independence fact behind both
  {forward (full := TauCeti.ContCohomology.graphClass)}`graphClass` and
  {forward (full := TauCeti.ContCohomology.explicitGraphClass)}`explicitGraphClass`.
* {forward}`TauCeti.ContCohomology.graphClass_eq_evensGraphCochainClass`:
  {forward (full := TauCeti.ContCohomology.graphClass)}`graphClass` is the class of the graph
  cochain, through the explicit comparison, for every element outside $`U`.
* {forward}`TauCeti.ContCohomology.graphClass_eq_cochainClass`: the same class read on Mathlib's
  homogeneous complex, as the {name}`TopRep.cochainClass` of the graph cochain placed there by
  {name (full := TauCeti.ContCohomology.inhomogeneousCochain2)}`inhomogeneousCochain2`.
* {forward}`TauCeti.ContCohomology.graphClass_eq_explicitGraphClass`: the canonical class is the
  image of the explicit one under the degree-two comparison.
* {forward}`TauCeti.ContCohomology.evensGraphCocycle_class_eq_graphClass`: the degree-two comparison
  for the discrete coefficient object $`\operatorname{trivialF2}(G)` sends every graph cocycle to
  {forward (full := TauCeti.ContCohomology.graphClass)}`graphClass`.

## References

* L. Evens, _A generalization of the transfer map in the cohomology of groups_, Trans. Amer.
  Math. Soc. *108* (1963), 54–65.
* A. Kozlowski, _The Evens–Kahn formula for the total Stiefel–Whitney class_, Proc. Amer. Math.
  Soc. *91* (1984), 309–313.
-/

public section

open CategoryTheory

namespace TauCeti.ContCohomology

universe u

section Choice

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- An element outside an index-two open subgroup, used only to define {forward}`graphClass`. -/
private noncomputable def graphElement (U : OpenSubgroup G)
    (hU : U.toSubgroup.index = 2) : G :=
  Classical.choose (Subgroup.index_eq_two_iff_exists_notMem_and.mp hU)

private theorem graphElement_not_mem (U : OpenSubgroup G)
    (hU : U.toSubgroup.index = 2) : graphElement U hU ∉ U :=
  (Classical.choose_spec (Subgroup.index_eq_two_iff_exists_notMem_and.mp hU)).1

end Choice

section HomCocycle

variable {G : Type u} [Group G] [TopologicalSpace G]

attribute [local instance] TopRep.distribMulAction

private theorem evensHomCochainAmbient_mem_Z1 (U : Subgroup G)
    (α : U →* Multiplicative (ZMod 2)) (hα : Continuous α) :
    (fun h : U => (trivialF2Equiv G).symm (Multiplicative.toAdd (α h))) ∈
      Z1 U (trivialF2 G).V := by
  refine mem_Z1_iff.2 ⟨?_, fun g h => ?_⟩
  · exact (continuous_of_discreteTopology : Continuous (trivialF2Equiv G).symm).comp
      (continuous_toAdd.comp hα)
  · apply (trivialF2Equiv G).injective
    simp only [Subgroup.smul_def, TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply, map_add,
      AddEquiv.apply_symm_apply, map_mul, toAdd_mul]
    exact add_comm _ _

/-- A continuous homomorphism {lean}`α : U → Multiplicative (ZMod 2)` on a subgroup {lean}`U`, as a
continuous $`1`-cocycle of {lean}`U` with coefficients in the lifted trivial $`\mathbb{F}_2` object
of the ambient group {lean}`G`. This is the representative of the class of {lean}`α` to which
restriction, corestriction and the cup products of the ambient group apply. -/
noncomputable def evensHomCocycleAmbient (U : Subgroup G)
    (α : U →* Multiplicative (ZMod 2)) (hα : Continuous α) : Z1 U (trivialF2 G).V :=
  ⟨fun h => (trivialF2Equiv G).symm (Multiplicative.toAdd (α h)),
    evensHomCochainAmbient_mem_Z1 U α hα⟩

/-- The underlying cochain of {name}`evensHomCocycleAmbient`. -/
@[simp]
theorem coe_evensHomCocycleAmbient (U : Subgroup G)
    (α : U →* Multiplicative (ZMod 2)) (hα : Continuous α) :
    (evensHomCocycleAmbient U α hα : U → (trivialF2 G).V) =
      fun h => (trivialF2Equiv G).symm (Multiplicative.toAdd (α h)) :=
  (rfl)

end HomCocycle

section GraphClass

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

private theorem evensGraphCochain_mem_Z2 (U : OpenSubgroup G) (s : G)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hU : U.toSubgroup.index = 2)
    (hs : s ∉ U) (hα : Continuous α) :
    (fun p => (trivialF2Equiv G).symm (evensGraphCochain U.toSubgroup s α p)) ∈
      Z2 G (trivialF2 G).V := by
  refine mem_Z2_iff.2 ⟨?_, ?_⟩
  · exact (continuous_of_discreteTopology : Continuous (trivialF2Equiv G).symm).comp
      (continuous_evensGraphCochain U.toSubgroup s α U.isOpen' hα)
  · intro g h j
    apply (trivialF2Equiv G).injective
    simp only [map_add, AddEquiv.apply_symm_apply, TopRep.distribMulAction_smul,
      trivialF2_ρ_apply_apply]
    exact evensGraphCochain_cocycle_identity hU hs g h j

/-- The two-point graph cochain as a continuous $`2`-cocycle with coefficients in
{lean}`trivialF2 G`.

The inverse of {name}`trivialF2Equiv` is applied pointwise because the canonical coefficient object
has carrier {lean}`ULift (ZMod 2)`, while the explicit formula naturally takes values in
{lean}`ZMod 2`. -/
noncomputable def evensGraphCocycle (U : OpenSubgroup G) (s : G)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hU : U.toSubgroup.index = 2)
    (hs : s ∉ U) (hα : Continuous α) : Z2 G (trivialF2 G).V :=
  ⟨fun p => (trivialF2Equiv G).symm (evensGraphCochain U.toSubgroup s α p),
    evensGraphCochain_mem_Z2 U s α hU hs hα⟩

/-- The underlying function of {name}`evensGraphCocycle` is the graph cochain, transported across
the universe lift in {name}`trivialF2`. -/
@[simp]
theorem coe_evensGraphCocycle (U : OpenSubgroup G) (s : G)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hU : U.toSubgroup.index = 2)
    (hs : s ∉ U) (hα : Continuous α) :
    (evensGraphCocycle U s α hU hs hα : G × G → (trivialF2 G).V) =
      fun p => (trivialF2Equiv G).symm (evensGraphCochain U.toSubgroup s α p) :=
  (rfl)

/-- *The class of the graph cocycle does not depend on the element chosen outside {lean}`U`.* The
two cochain formulas differ by the explicit continuous coboundary computed in
{name}`TauCeti.ContCohomology.evensGraphCochain_sub_evensGraphCochain`. -/
theorem evensGraphCocycle_class_eq (U : OpenSubgroup G) (s s' : G)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hU : U.toSubgroup.index = 2)
    (hs : s ∉ U) (hs' : s' ∉ U) (hα : Continuous α) :
    (evensGraphCocycle U s' α hU hs' hα : H2 G (trivialF2 G).V) =
      (evensGraphCocycle U s α hU hs hα : H2 G (trivialF2 G).V) := by
  rw [H2pi_eq_iff]
  refine mem_B2_iff'.2 ⟨fun g => (trivialF2Equiv G).symm
      (evensExtend U.toSubgroup α (s⁻¹ * s') * evensExtend U.toSubgroup α g), ?_, ?_⟩
  · exact (continuous_of_discreteTopology : Continuous (trivialF2Equiv G).symm).comp
      ((continuous_of_discreteTopology : Continuous (fun x : ZMod 2 =>
        evensExtend U.toSubgroup α (s⁻¹ * s') * x)).comp
          (continuous_evensExtend U.toSubgroup α U.isOpen' hα))
  · intro g h
    apply (trivialF2Equiv G).injective
    simp only [TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply, map_sub, map_add,
      AddEquiv.apply_symm_apply, coe_evensGraphCocycle, Pi.sub_apply]
    exact (evensGraphCochain_sub_evensGraphCochain hU hs hs' g h).symm

/-- The choice-free class of the two-point graph cocycle in the explicit inhomogeneous model
$`H^2(G, \mathbb{F}_2)`.

An element outside {lean}`U` is chosen only in the body. The theorem
{forward}`explicitGraphClass_eq_evensGraphCocycle` identifies the result with the graph cocycle
formed from every possible such element, so no choice occurs in the public interface. Unlike
{forward}`graphClass`, this class lives in the model that carries the explicit low-degree
restriction, corestriction, cup and inflation operations;
{forward}`graphClass_eq_explicitGraphClass` compares the two. -/
noncomputable def explicitGraphClass (U : OpenSubgroup G) (hU : U.toSubgroup.index = 2)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hα : Continuous α) :
    H2 G (trivialF2 G).V :=
  (evensGraphCocycle U (graphElement U hU) α hU (graphElement_not_mem U hU) hα :
    H2 G (trivialF2 G).V)

/-- The choice-free explicit graph class is represented by the graph cocycle formed using every
element outside {lean}`U`. -/
theorem explicitGraphClass_eq_evensGraphCocycle (U : OpenSubgroup G)
    (hU : U.toSubgroup.index = 2) (s : G) (hs : s ∉ U)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hα : Continuous α) :
    explicitGraphClass U hU α hα =
      (evensGraphCocycle U s α hU hs hα : H2 G (trivialF2 G).V) :=
  evensGraphCocycle_class_eq U s (graphElement U hU) α hU hs (graphElement_not_mem U hU) hα

/-- The canonical continuous-cohomology class of the graph cochain attached to a specified
element $`s \notin U`.

This named intermediate is the right-hand side of {forward}`graphClass_eq_evensGraphCochainClass`;
unlike {forward}`graphClass`, it records the cochain representative used to present the class. -/
noncomputable def evensGraphCochainClass [LocallyCompactSpace G] (U : OpenSubgroup G) (s : G)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hU : U.toSubgroup.index = 2)
    (hs : s ∉ U) (hα : Continuous α) : continuousCohomology 2 (trivialF2 G) :=
  (eqToHom (congrArg (continuousCohomology 2)
    (ofDiscreteModule_trivialF2 G))).hom
    (explicitH2AddEquivContinuousCohomology G (trivialF2 G).V
      (evensGraphCocycle U s α hU hs hα))

/-- The class of the graph cochain is obtained by applying the explicit degree-two comparison,
then identifying its discrete coefficient object with {lean}`trivialF2 G`. -/
theorem evensGraphCochainClass_def [LocallyCompactSpace G] (U : OpenSubgroup G) (s : G)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hU : U.toSubgroup.index = 2)
    (hs : s ∉ U) (hα : Continuous α) :
    evensGraphCochainClass U s α hU hs hα =
      (eqToHom (congrArg (continuousCohomology 2)
        (ofDiscreteModule_trivialF2 G))).hom
        (explicitH2AddEquivContinuousCohomology G (trivialF2 G).V
          (evensGraphCocycle U s α hU hs hα)) := by
  -- The unfolded body has an auxiliary `_proof_1` where the statement has the
  -- `DiscreteTopology` instance. A default-transparency `rfl` unfolds `eqToHom` and fails to
  -- reduce its cast before reaching that argument (6 s); at reducible transparency the
  -- arguments are compared directly and the proofs agree by proof irrelevance.
  unfold evensGraphCochainClass
  with_reducible rfl

private theorem evensGraphCochainClass_eq [LocallyCompactSpace G] (U : OpenSubgroup G)
    (s s' : G) (α : U.toSubgroup →* Multiplicative (ZMod 2))
    (hU : U.toSubgroup.index = 2) (hs : s ∉ U) (hs' : s' ∉ U) (hα : Continuous α) :
    evensGraphCochainClass U s' α hU hs' hα =
      evensGraphCochainClass U s α hU hs hα := by
  rw [evensGraphCochainClass_def, evensGraphCochainClass_def]
  exact congrArg _ (congrArg (explicitH2AddEquivContinuousCohomology G (trivialF2 G).V)
    (evensGraphCocycle_class_eq U s s' α hU hs hs' hα))

/-- The choice-free class of the two-point graph cocycle at an index-two open subgroup.

An element outside {lean}`U` is chosen internally. The theorems
{forward}`graphClass_eq_evensGraphCochainClass` and {forward}`graphClass_eq_cochainClass` prove that
the result is the class of the graph cochain for every such element, so no choice occurs in the
public signature. -/
noncomputable def graphClass [LocallyCompactSpace G] (U : OpenSubgroup G)
    (hU : U.toSubgroup.index = 2) (α : U.toSubgroup →* Multiplicative (ZMod 2))
    (hα : Continuous α) : continuousCohomology 2 (trivialF2 G) :=
  evensGraphCochainClass U (graphElement U hU) α hU (graphElement_not_mem U hU) hα

/-- The choice-free graph class is the class of the graph cochain formed using every element
outside {lean}`U`, through the explicit degree-two comparison. -/
theorem graphClass_eq_evensGraphCochainClass [LocallyCompactSpace G] (U : OpenSubgroup G)
    (hU : U.toSubgroup.index = 2) (s : G) (hs : s ∉ U)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hα : Continuous α) :
    graphClass U hU α hα = evensGraphCochainClass U s α hU hs hα := by
  unfold graphClass
  exact evensGraphCochainClass_eq U s (graphElement U hU) α hU hs
    (graphElement_not_mem U hU) hα

/-- The canonical graph class is the image of the choice-free explicit graph class under the
degree-two comparison. -/
theorem graphClass_eq_explicitGraphClass [LocallyCompactSpace G] (U : OpenSubgroup G)
    (hU : U.toSubgroup.index = 2) (α : U.toSubgroup →* Multiplicative (ZMod 2))
    (hα : Continuous α) :
    graphClass U hU α hα =
      (eqToHom (congrArg (continuousCohomology 2)
        (ofDiscreteModule_trivialF2 G))).hom
        (explicitH2AddEquivContinuousCohomology G (trivialF2 G).V
          (explicitGraphClass U hU α hα)) := by
  rw [graphClass_eq_evensGraphCochainClass U hU (graphElement U hU)
      (graphElement_not_mem U hU) α hα,
    evensGraphCochainClass_def, explicitGraphClass_eq_evensGraphCocycle U hU (graphElement U hU)
      (graphElement_not_mem U hU) α hα]

/-- *The graph class is the class of the graph cochain,* at every element $`s \notin U`, read on
Mathlib's homogeneous complex: the graph cochain enters it through {name}`inhomogeneousCochain2`,
and {name}`TopRep.cochainClass` takes its class. -/
theorem graphClass_eq_cochainClass [LocallyCompactSpace G] (U : OpenSubgroup G)
    (hU : U.toSubgroup.index = 2) (s : G) (hs : s ∉ U)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hα : Continuous α) :
    graphClass U hU α hα =
      (trivialF2 G).cochainClass 2
        (inhomogeneousCochain2 (evensGraphCochain U.toSubgroup s α)
          (continuous_evensGraphCochain U.toSubgroup s α U.isOpen' hα))
        (inhomogeneousCochain2_d_eq_zero _ _ (evensGraphCochain_cocycle_identity hU hs)) := by
  rw [graphClass_eq_evensGraphCochainClass U hU s hs, evensGraphCochainClass_def]
  exact eqToHom_explicitH2AddEquivContinuousCohomology_eq_cochainClass _ _ _
    (fun p => by rw [coe_evensGraphCocycle]) _

/-- The degree-two comparison for the discrete representation {lean}`trivialF2 G` sends the explicit
graph cocycle formed using any element outside {lean}`U` to the choice-free canonical graph class.
-/
theorem evensGraphCocycle_class_eq_graphClass [LocallyCompactSpace G] (U : OpenSubgroup G)
    (hU : U.toSubgroup.index = 2) (s : G) (hs : s ∉ U)
    (α : U.toSubgroup →* Multiplicative (ZMod 2)) (hα : Continuous α) :
    (trivialF2 G).explicitH2AddEquivContinuousCohomologyOfDiscrete
      (evensGraphCocycle U s α hU hs hα : H2 G (trivialF2 G).V) =
        graphClass U hU α hα := by
  rw [graphClass_eq_cochainClass U hU s hs α hα]
  refine (trivialF2 G).explicitH2AddEquivContinuousCohomologyOfDiscrete_eq_cochainClass
    (evensGraphCocycle U s α hU hs hα)
    (inhomogeneousCochain2 (evensGraphCochain U.toSubgroup s α)
      (continuous_evensGraphCochain U.toSubgroup s α U.isOpen' hα))
    (inhomogeneousCochain2_d_eq_zero _ _ (evensGraphCochain_cocycle_identity hU hs)) ?_
  intro g h
  rw [coe_evensGraphCocycle]
  simpa only [inv_one, one_mul, inv_mul_cancel_left] using
    (inhomogeneousCochain2_apply (evensGraphCochain U.toSubgroup s α)
      (continuous_evensGraphCochain U.toSubgroup s α U.isOpen' hα) 1 g (g * h)).symm

end GraphClass

end TauCeti.ContCohomology
