/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Units.CoeffMap
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction and corestriction of Brauer classes along a field extension

Let $`L/K` be an extension and $`\sigma`, a $`K`-algebra homomorphism from $`L` to $`K^s`, a
$`K`-embedding into a separable closure of $`K`. Through $`\sigma`, the absolute Galois group $`G_L`
is the subgroup $`\operatorname{Gal}(K^s/\sigma(L))` of $`G_K` fixing $`\sigma(L)`
({name}`TauCeti.absoluteGaloisGroupEquivFixingSubgroup`), and the identification of separable
closures carries the units of $`K^s`, with the action of this subgroup, to the units of $`L^s`, with
the action of $`G_L` ({name}`TauCeti.unitsCoeffMap`, {name}`TauCeti.unitsCoeffMapSymm`). This file
defines the two maps between the Brauer groups $`\operatorname{Br} K = H^2(G_K, (K^s)^x)` and
$`\operatorname{Br} L` that they induce:

* restriction
  {forward (full := TauCeti.ClassFieldTheory.brRes)}`brRes`, an additive homomorphism
  $`\operatorname{Br} K \to \operatorname{Br} L`, restriction to
  $`\operatorname{Gal}(K^s/\sigma(L))` followed by the transport to $`G_L`;
* corestriction
  {forward (full := TauCeti.ClassFieldTheory.brCor)}`brCor`, an additive homomorphism
  $`\operatorname{Br} L \to \operatorname{Br} K`, for a finite $`L/K`: the transport to
  $`\operatorname{Gal}(K^s/\sigma(L))`, an open subgroup of index $`[L : K]`, followed by
  corestriction to $`G_K`.

Both are computed on the explicit model $`H^2(\operatorname{Gal}(K^s/K), (K^s)^x)` of
$`\operatorname{Br} K` ({forward_lean (ns := TauCeti.ClassFieldTheory)}`unitsRepH2Equiv`), exactly
as {name (scope := "TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic")}`TauCeti.kummerRes` and
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic")}`TauCeti.kummerCor` are on
$`H^1(\cdot, \mu_n)`. Restriction is the pullback along the single compatible pair $`G_L \to G_K`,
$`(K^s)^x \to (L^s)^x`
({forward (full := TauCeti.ClassFieldTheory.brRes_eq_explicitMap2)}`brRes_eq_explicitMap2`), and
corestriction after restriction is multiplication by the degree
({forward (full := TauCeti.ClassFieldTheory.brCor_brRes)}`brCor_brRes`). Together with the
restriction square
$`\operatorname{inv}_L(\operatorname{brRes}(x)) = [L : K] \cdot \operatorname{inv}_K(x)` of a local
invariant, the latter gives the corestriction square
$`\operatorname{inv}_K(\operatorname{brCor}(y)) = \operatorname{inv}_L(y)`, since restriction is
then surjective.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.brRes`: restriction
  $`\operatorname{Br} K \to \operatorname{Br} L`.
* {forward}`TauCeti.ClassFieldTheory.brCor`: corestriction
  $`\operatorname{Br} L \to \operatorname{Br} K`, for a finite $`L/K`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.brRes_eq_explicitMap2`: restriction is the pullback along
  $`G_L \to G_K` and $`(K^s)^x \to (L^s)^x`.
* {forward}`TauCeti.ClassFieldTheory.brCor_brRes`:
  $`\operatorname{brCor}(\operatorname{brRes}(x)) = [L : K] \cdot x`.

## References

* J.-P. Serre, _Local Fields_, Chapter VII, §7 and Chapter XIII, §3.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter I, §5,
  and (1.5.7).
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

universe u v

variable (K : Type u) [Field K] (L : Type v) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K)

/-- *Restriction of Brauer classes* {lean}`Br K → Br L` along the extension $`L/K` embedded in
$`K^s` by {lean}`σ`: restriction from $`G_K` to the subgroup $`\operatorname{Gal}(K^s/\sigma(L))`
fixing $`\sigma(L)`, followed by the pullback along the isomorphism of topological groups
$`G_L \simeq \operatorname{Gal}(K^s/\sigma(L))` with the coefficient identification
{lean}`TauCeti.unitsCoeffMap K L σ : (SeparableClosure K)ˣ → (SeparableClosure L)ˣ`. -/
def brRes : Br K →+ Br L :=
  ((unitsRepH2Equiv L : H2 (AbsoluteGaloisGroup L) (UnitsCoeff L) →+ Br L).comp
    (explicitMap2 (↥σ.fieldRange.fixingSubgroup) (UnitsCoeff K) (AbsoluteGaloisGroup L)
      (UnitsCoeff L)
      (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom
      (unitsCoeffMap K L σ) continuous_of_discreteTopology (unitsCoeffMap_smul K L σ))).comp
    ((explicitRes2 (AbsoluteGaloisGroup K) (UnitsCoeff K) σ.fieldRange.fixingSubgroup).comp
      ((unitsRepH2Equiv K).symm : Br K →+ H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)))

/-- {lean}`brRes K L σ` is restriction to the subgroup fixing $`\sigma(L)` followed by the transport
to $`G_L`, read on the explicit models of {lean}`Br K` and {lean}`Br L`. -/
theorem brRes_apply (x : Br K) :
    brRes K L σ x =
      unitsRepH2Equiv L (explicitMap2 (↥σ.fieldRange.fixingSubgroup) (UnitsCoeff K)
        (AbsoluteGaloisGroup L) (UnitsCoeff L)
        (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom
        (unitsCoeffMap K L σ) continuous_of_discreteTopology (unitsCoeffMap_smul K L σ)
        (explicitRes2 (AbsoluteGaloisGroup K) (UnitsCoeff K) σ.fieldRange.fixingSubgroup
          ((unitsRepH2Equiv K).symm x))) :=
  (rfl)

/-- *Restriction is a pullback along a compatible pair*: on the explicit models, {lean}`brRes K L σ`
pulls a class back along the composite
$`G_L \simeq \operatorname{Gal}(K^s/\sigma(L)) \hookrightarrow G_K`, with coefficients carried by
{lean}`TauCeti.unitsCoeffMap K L σ : (SeparableClosure K)ˣ → (SeparableClosure L)ˣ`. -/
theorem brRes_eq_explicitMap2 (x : Br K) :
    brRes K L σ x =
      unitsRepH2Equiv L (explicitMap2 (AbsoluteGaloisGroup K) (UnitsCoeff K)
        (AbsoluteGaloisGroup L) (UnitsCoeff L)
        ((ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup).comp
          (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom)
        (unitsCoeffMap K L σ) continuous_of_discreteTopology
        (fun g x => unitsCoeffMap_smul K L σ g x) ((unitsRepH2Equiv K).symm x)) := by
  rw [brRes_apply, explicitRes2_eq_explicitMap2]
  -- `explicitMap2_comp` composes the two pullbacks; its composite coefficient map
  -- `(unitsCoeffMap K L σ).comp (AddMonoidHom.id _)` is `unitsCoeffMap K L σ` by definition of
  -- `AddMonoidHom.comp`.
  exact congrArg (unitsRepH2Equiv L) (DFunLike.congr_fun (explicitMap2_comp _ _ _ _
    (ContinuousMonoidHom.subgroupSubtype σ.fieldRange.fixingSubgroup)
    (AddMonoidHom.id _) continuous_id (ContinuousMonoidHom.id_subgroupSubtype_smul _ _) _ _
    (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom
    (unitsCoeffMap K L σ) continuous_of_discreteTopology (unitsCoeffMap_smul K L σ)) _).symm

/-- *The transport of $`H^2` from $`\operatorname{Gal}(K^s/\sigma(L))` to $`G_L` and back is the
identity*: the transport used by {forward}`brCor` is a left inverse of the transport used by
{name}`brRes`. Both are the two directions of {name}`explicitMap2Equiv` for the coefficient
identification $`(K^s)^x \simeq (L^s)^x`. -/
theorem explicitMap2_unitsCoeffMapSymm_explicitMap2_unitsCoeffMap
    (x : H2 ↥σ.fieldRange.fixingSubgroup (UnitsCoeff K)) :
    explicitMap2 (AbsoluteGaloisGroup L) (UnitsCoeff L) ↥σ.fieldRange.fixingSubgroup
        (UnitsCoeff K)
        ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm).toContinuousMonoidHom
        (unitsCoeffMapSymm K L σ) continuous_of_discreteTopology (unitsCoeffMapSymm_smul K L σ)
        (explicitMap2 (↥σ.fieldRange.fixingSubgroup) (UnitsCoeff K) (AbsoluteGaloisGroup L)
          (UnitsCoeff L)
          (absoluteGaloisGroupEquivFixingSubgroup K L σ).toContinuousMonoidHom
          (unitsCoeffMap K L σ) continuous_of_discreteTopology (unitsCoeffMap_smul K L σ) x) =
      x := by
  let e : UnitsCoeff K ≃+ UnitsCoeff L :=
    (unitsCoeffMap K L σ).toAddEquiv (unitsCoeffMapSymm K L σ)
      (unitsCoeffMapSymm_comp_unitsCoeffMap K L σ) (unitsCoeffMap_comp_unitsCoeffMapSymm K L σ)
  let F := explicitMap2Equiv _ _ _ _ (absoluteGaloisGroupEquivFixingSubgroup K L σ) e
    continuous_of_discreteTopology continuous_of_discreteTopology (unitsCoeffMap_smul K L σ)
  -- Both transports are the two directions of `F`, so the composite cancels.
  have hforward : F x = explicitMap2 (↥σ.fieldRange.fixingSubgroup) (UnitsCoeff K)
      (AbsoluteGaloisGroup L) (UnitsCoeff L) (absoluteGaloisGroupEquivFixingSubgroup K L
          σ).toContinuousMonoidHom
      (unitsCoeffMap K L σ) continuous_of_discreteTopology (unitsCoeffMap_smul K L σ) x :=
    explicitMap2Equiv_apply _ _ _ _ (absoluteGaloisGroupEquivFixingSubgroup K L σ) e
      continuous_of_discreteTopology continuous_of_discreteTopology (unitsCoeffMap_smul K L σ) x
  rw [← hforward]
  exact (explicitMap2Equiv_symm_apply _ _ _ _ (absoluteGaloisGroupEquivFixingSubgroup K L σ) e
    continuous_of_discreteTopology continuous_of_discreteTopology (unitsCoeffMap_smul K L σ)
    (F x)).symm.trans (F.symm_apply_apply x)

variable [FiniteDimensional K L]

/-- *Corestriction of Brauer classes* {lean}`Br L → Br K` along the finite extension $`L/K` embedded
in $`K^s` by {lean}`σ`: the pullback along the isomorphism of topological groups
$`\operatorname{Gal}(K^s/\sigma(L)) \simeq G_L` with the coefficient identification
{lean}`TauCeti.unitsCoeffMapSymm K L σ : (SeparableClosure L)ˣ → (SeparableClosure K)ˣ`,
followed by corestriction from the open subgroup $`\operatorname{Gal}(K^s/\sigma(L))` to $`G_K`. -/
def brCor : Br L →+ Br K :=
  ((unitsRepH2Equiv K : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K) →+ Br K).comp
    (explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K) σ.fieldRange.fixingSubgroup
      (isOpen_fixingSubgroup_fieldRange K L σ))).comp
    ((explicitMap2 (AbsoluteGaloisGroup L) (UnitsCoeff L) ↥σ.fieldRange.fixingSubgroup
      (UnitsCoeff K)
      ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm).toContinuousMonoidHom
      (unitsCoeffMapSymm K L σ) continuous_of_discreteTopology
      (unitsCoeffMapSymm_smul K L σ)).comp
      ((unitsRepH2Equiv L).symm : Br L →+ H2 (AbsoluteGaloisGroup L) (UnitsCoeff L)))

/-- {lean}`brCor K L σ` is the transport to the subgroup fixing $`\sigma(L)` followed by
corestriction to $`G_K`, read on the explicit models of {lean}`Br L` and {lean}`Br K`. -/
theorem brCor_apply (y : Br L) :
    brCor K L σ y =
      unitsRepH2Equiv K (explicitCor2 (AbsoluteGaloisGroup K) (UnitsCoeff K)
        σ.fieldRange.fixingSubgroup (isOpen_fixingSubgroup_fieldRange K L σ)
        (explicitMap2 (AbsoluteGaloisGroup L) (UnitsCoeff L) ↥σ.fieldRange.fixingSubgroup
          (UnitsCoeff K)
          ((absoluteGaloisGroupEquivFixingSubgroup K L σ).symm).toContinuousMonoidHom
          (unitsCoeffMapSymm K L σ) continuous_of_discreteTopology
          (unitsCoeffMapSymm_smul K L σ) ((unitsRepH2Equiv L).symm y))) :=
  (rfl)

/-- *Corestriction after restriction is multiplication by the degree*:
$`\operatorname{brCor}(\operatorname{brRes}(x)) = [L : K] \cdot x` for every Brauer class {lean}`x`
of {lean}`K`. -/
@[simp]
theorem brCor_brRes (x : Br K) : brCor K L σ (brRes K L σ x) = Module.finrank K L • x := by
  -- Cancel the coefficient transports, leaving corestriction after restriction on `H²`.
  simp only [brCor_apply, brRes_apply, AddEquiv.symm_apply_apply,
    explicitMap2_unitsCoeffMapSymm_explicitMap2_unitsCoeffMap]
  -- `cor ∘ res` is multiplication by the index `[G_K : Gal(Kˢ/σ(L))] = [L : K]`.
  rw [explicitCor2_comp_res2, ← galoisSubgroup_toSubgroup K L σ, galoisSubgroup_index]
  simp

end TauCeti.ClassFieldTheory
