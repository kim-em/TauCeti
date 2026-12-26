/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialGroup
import TauCeti.RepresentationTheory.Continuous.TopRep.EqToHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction after inflation in continuous cohomology

For a normal subgroup $`N` of a topological group $`G` and a topological representation $`X` of
$`G`, inflation $`H^n(G / N, X^N) \to H^n(G, X)` followed by restriction $`H^n(G, X) \to H^n(N, X)`
vanishes in every positive degree. The composite is the map of the compatible pair formed by the
trivial homomorphism $`N \to G / N` and the inclusion $`X^N \hookrightarrow X`; it factors through
the cohomology of the trivial group, which vanishes in positive degrees
({name}`TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_succ_of_subsingleton`).

No hypothesis is placed on $`X`. The statement is the inclusion
$`\operatorname{im}(\operatorname{inf}) \subseteq \ker(\operatorname{res})` of the
inflation–restriction sequence; exactness in degree one is proved for discrete coefficients on the
explicit model
({name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Basic")}`TauCeti.ContCohomology.explicitInfRes_exact`).

## Main results

* {forward}`TauCeti.ContinuousCohomology.infl_comp_res`: restriction after inflation is zero in
  positive degrees.
* {forward}`TauCeti.ContinuousCohomology.res_infl_apply`: its elementwise form.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.6.6) and
  (1.6.7).
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

universe u v w

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] (X : TopRep.{max v w} R G)

/-- The inclusion of the {lean}`N`-invariants into {lean}`X`, as a morphism of
{lean}`N`-representations, where the invariants are a representation of {lean}`N` through the
trivial homomorphism $`N \to 1 \to G / N`. -/
private def invariantsToResOne :
    TopRep.res ((1 : N →ₜ* PUnit.{v + 1}) : N →* PUnit.{v + 1})
      (TopRep.res ((1 : PUnit.{v + 1} →ₜ* G ⧸ N) : PUnit.{v + 1} →* G ⧸ N)
        (TopRep.quotientToInvariants X N)) ⟶
      TopRep.res (N.subtype : N →* G) X :=
  TopRep.ofHom
    { toContinuousLinearMap := (X.ρ.restrict N.subtype).invariants.subtypeL
      isIntertwining' n := by
        ext v
        -- The invariants carry the trivial action of `N`, and `N` fixes every invariant vector.
        simpa [ContRepresentation.restrict_apply_apply] using
          ((ContRepresentation.mem_invariants _).mp v.property n).symm }

omit [IsTopologicalGroup G] in
/-- The inclusion of the {lean}`N`-invariants sends an invariant vector to itself. -/
private theorem invariantsToResOne_apply (v : (X.ρ.restrict N.subtype).invariants) :
    (invariantsToResOne N X).hom v = (v : X) :=
  (rfl)

/-- *Restriction after inflation vanishes* in positive degrees: the composite of the quotient map
$`G \to G / N` with the inclusion $`N \hookrightarrow G` is trivial, so the composite of inflation
and restriction factors through the cohomology of the trivial group. -/
@[reassoc (attr := simp)]
theorem infl_comp_res (n : ℕ) : infl N X (n + 1) ≫ res N X (n + 1) = 0 := by
  have hφ : (Subgroup.quotientMkContinuousMonoidHom N).comp
      (ContinuousMonoidHom.subgroupSubtype N) =
      (1 : PUnit.{v + 1} →ₜ* G ⧸ N).comp (1 : N →ₜ* PUnit.{v + 1}) := by
    ext n
    simp [Subgroup.quotientMkContinuousMonoidHom_apply, QuotientGroup.eq_one_iff]
  -- Both composites are maps of compatible pairs over `N → G ⧸ N`; their coefficient maps agree,
  -- as both send an invariant vector to itself.
  have h : infl N X (n + 1) ≫ res N X (n + 1) =
      _root_.ContinuousCohomology.resMap (1 : PUnit.{v + 1} →ₜ* G ⧸ N) (𝟙 _) (n + 1) ≫
        _root_.ContinuousCohomology.resMap (1 : N →ₜ* PUnit.{v + 1}) (invariantsToResOne N X)
          (n + 1) := by
    rw [infl_def, res_def]
    refine (_root_.ContinuousCohomology.resMap_comp (X := TopRep.quotientToInvariants X N)
      (Subgroup.quotientMkContinuousMonoidHom N) (ContinuousMonoidHom.subgroupSubtype N)
      (eqToHom (congrArg (fun ψ => TopRep.res ψ (TopRep.quotientToInvariants X N))
        (Subgroup.coe_quotientMkContinuousMonoidHom N)) ≫ TopRep.quotientToInvariantsι X N)
      (𝟙 (TopRep.res (N.subtype : N →* G) X)) (n + 1)).symm.trans
      ((map_congr_of_hom_apply hφ _ _ (fun x ↦ ?_) (n + 1)).trans
        (_root_.ContinuousCohomology.resMap_comp (X := TopRep.quotientToInvariants X N)
          (1 : PUnit.{v + 1} →ₜ* G ⧸ N) (1 : N →ₜ* PUnit.{v + 1}) (𝟙 _)
          (invariantsToResOne N X) (n + 1)))
    -- Evaluate the composite of the bundled morphisms, exposing the `eqToHom` transport so that
    -- `TopRep.eqToHom_hom_apply` can remove it.
    change (TopRep.quotientToInvariantsι X N).hom ((eqToHom (congrArg (fun ψ =>
      TopRep.res ψ (TopRep.quotientToInvariants X N))
        (Subgroup.coe_quotientMkContinuousMonoidHom N))).hom x) = (invariantsToResOne N X).hom x
    rw [TopRep.eqToHom_hom_apply, cast_eq, TopRep.quotientToInvariantsι_apply,
      invariantsToResOne_apply]
  rw [h]
  ext x
  rw [ConcreteCategory.comp_apply, Subsingleton.elim
    (_root_.ContinuousCohomology.resMap (1 : PUnit.{v + 1} →ₜ* G ⧸ N) (𝟙 _) (n + 1) x) 0,
    _root_.map_zero, TopModuleCat.hom_zero_apply]

/-- *Restriction kills inflated classes* in positive degrees. -/
@[simp]
theorem res_infl_apply (n : ℕ)
    (x : continuousCohomology (n + 1) (TopRep.quotientToInvariants X N)) :
    res N X (n + 1) (infl N X (n + 1) x) = 0 := by
  rw [← ConcreteCategory.comp_apply, infl_comp_res, TopModuleCat.hom_zero_apply]

end TauCeti.ContinuousCohomology
