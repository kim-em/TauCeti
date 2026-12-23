/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Unramified
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.RestrictedLocalization
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricted localization for an isogeny

For an isogeny $`\varphi` over a number field $`K`, the diagonal restriction map from global kernel
cohomology takes values in the restricted product of local kernel cohomology over every place
of $`K`, relative to the local Kummer conditions. Indeed, a global class is unramified at all but
finitely many finite places, and these conditions agree with unramified cohomology away from a
finite set. The infinite places form a finite set as well.

{forward (full := TauCeti.Isogeny.restrictedKerLocalization)}`restrictedKerLocalization` constructs
this diagonal homomorphism with the caller's embeddings of separable closures. Its target uses the
canonical local coefficient kernels, so the carrier is independent of those embeddings. The Selmer
group is the pullback of the subgroup satisfying the local conditions at every place.
{forward (full := TauCeti.Isogeny.restrictedDualKerLocalization)}`restrictedDualKerLocalization` is
the analogous localization of $`H^1(K, E_2[\hat{\varphi}])` into the restricted product of the local
cohomology of the kernels of the duals of the base changes of $`\varphi`, the groups paired with
those of $`\varphi` by local Tate duality, and the $`\hat{\varphi}`-Selmer group is again a pullback
({forward (full := TauCeti.Isogeny.selmerGroup_dual_eq_comap_restrictedDualKerLocalization)}`selmerGroup_dual_eq_comap_restrictedDualKerLocalization`).
This is the restricted-product localization used in the global duality approach to Cassels' isogeny
formula.

## References

* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Chapter I, §4.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
-/

public noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology
open Hom (ofIsogeny)
open scoped RestrictedProduct

variable {K : Type*} [Field K] [NumberField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)
  (τ : ∀ v : GlobalNumberFields.Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion)

private theorem eventually_localization_mem_localKummerCondition
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :
    ∀ᶠ v in Filter.cofinite,
      (φ.selmerStructure τ).localization v c ∈
        (φ.baseChange v.Completion).localKummerCondition := by
  simpa only [selmerStructure_localization] using
    φ.eventually_kerRes_mem_localKummerCondition τ c

/-- The diagonal localization of global kernel cohomology into the all-place restricted
product relative to the local Kummer conditions. -/
def restrictedKerLocalization :
    H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff →+
      Πʳ v : GlobalNumberFields.Place K,
        [H1 (AbsoluteGaloisGroup v.Completion) (ofIsogeny (φ.baseChange v.Completion)).KerCoeff,
          ((φ.baseChange v.Completion).localKummerCondition : Set _)] :=
  addRationalDiagonal (φ.selmerStructure τ).localization
    (fun v ↦ (φ.baseChange v.Completion).localKummerCondition)
    (eventually_localization_mem_localKummerCondition φ τ)

/-- Restricted kernel localization is the generic diagonal of the caller's restriction maps
relative to the canonical local Kummer conditions. -/
theorem restrictedKerLocalization_def :
    φ.restrictedKerLocalization τ =
      addRationalDiagonal (fun v ↦ φ.kerRes (τ v))
        (fun v ↦ (φ.baseChange v.Completion).localKummerCondition)
        (φ.eventually_kerRes_mem_localKummerCondition τ) := by
  apply AddMonoidHom.ext
  intro c
  apply RestrictedProduct.ext
  intro v
  simp only [restrictedKerLocalization, addRationalDiagonal_apply, selmerStructure_localization]

/-- The coordinate of {name}`restrictedKerLocalization` at {lean}`v` is the restriction
{name}`kerRes`. -/
@[simp]
theorem restrictedKerLocalization_apply
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) (v : GlobalNumberFields.Place K) :
    φ.restrictedKerLocalization τ c v = φ.kerRes (τ v) c := by
  rw [restrictedKerLocalization_def, addRationalDiagonal_apply]

/-- The Selmer group is the pullback, along restricted localization, of the subgroup satisfying
the local Kummer condition at every place. -/
theorem selmerGroup_eq_comap_restrictedKerLocalization :
    φ.selmerGroup τ =
      (integralAddSubgroup fun v : GlobalNumberFields.Place K ↦
        (φ.baseChange v.Completion).localKummerCondition).comap
          (φ.restrictedKerLocalization τ) := by
  have hcond := funext (selmerStructure_localCondition φ τ)
  rw [selmerGroup_def, restrictedKerLocalization, ← integralAddSubgroupOf_self]
  have h := (φ.selmerStructure τ).selmerGroup_eq_comap_addRationalDiagonal _
    (eventually_localization_mem_localKummerCondition φ τ)
  rw [hcond] at h
  exact h

/-- Every class of $`H^1(K, E_2[\hat{\varphi}])`, restricted into the kernels of the duals of the
base changes of {lean}`φ`, satisfies the local Kummer condition of the dual at almost every place.
-/
theorem eventually_dualKerRes_mem_localKummerCondition
    (d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    ∀ᶠ v in Filter.cofinite,
      φ.dualKerRes (τ v) d ∈ (φ.baseChange v.Completion).dual.localKummerCondition := by
  filter_upwards [φ.dual.eventually_kerRes_mem_localKummerCondition τ d] with v hv
  exact (φ.dualKerRes_mem_localKummerCondition_iff τ v d).mpr hv

/-- The diagonal localisation of $`H^1(K, E_2[\hat{\varphi}])` into the all-place restricted product
of the cohomology of the kernels of the duals of the base changes of {lean}`φ`, relative to their
local Kummer conditions. These are the local groups paired with those of {lean}`φ` by local Tate
duality. -/
def restrictedDualKerLocalization :
    H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff →+
      Πʳ v : GlobalNumberFields.Place K,
        [H1 (AbsoluteGaloisGroup v.Completion)
            (ofIsogeny (φ.baseChange v.Completion).dual).KerCoeff,
          ((φ.baseChange v.Completion).dual.localKummerCondition : Set _)] :=
  addRationalDiagonal (fun v ↦ φ.dualKerRes (τ v))
    (fun v ↦ (φ.baseChange v.Completion).dual.localKummerCondition)
    (φ.eventually_dualKerRes_mem_localKummerCondition τ)

/-- The coordinate of {name}`restrictedDualKerLocalization` at {lean}`v` is the restriction
{name}`dualKerRes`. -/
@[simp]
theorem restrictedDualKerLocalization_apply
    (d : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) (v : GlobalNumberFields.Place K) :
    φ.restrictedDualKerLocalization τ d v = φ.dualKerRes (τ v) d :=
  addRationalDiagonal_apply _ _ _ d v

/-- The $`\hat{\varphi}`-Selmer group is the pullback, along {name}`restrictedDualKerLocalization`,
of the subgroup satisfying the local Kummer condition of the dual at every place. -/
theorem selmerGroup_dual_eq_comap_restrictedDualKerLocalization :
    φ.dual.selmerGroup τ =
      (integralAddSubgroup fun v : GlobalNumberFields.Place K ↦
        (φ.baseChange v.Completion).dual.localKummerCondition).comap
          (φ.restrictedDualKerLocalization τ) := by
  ext d
  simp only [AddSubgroup.mem_comap, mem_integralAddSubgroup, restrictedDualKerLocalization_apply,
    dualKerRes_mem_localKummerCondition_iff]
  exact φ.dual.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ

end TauCeti.Isogeny
