/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.SMulCommClass
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
public import TauCeti.Topology.Algebra.MulAction.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Discrete Galois modules as {name}`TopRep` objects

Continuous Galois cohomology on {name}`Field.absoluteGaloisGroup` $`F` uses bundled representations
objects $`A` of {name}`TopRep` over $`R` for {name}`Field.absoluteGaloisGroup` $`F` (and in
particular $`A` of type {forward}`TauCeti.GalRep` with $`n` and $`F`, that is, {name}`TopRep` over
{name}`ZMod` $`n` for {name}`Field.absoluteGaloisGroup` $`F`) with Mathlib's
{name}`continuousCohomology`. Arithmetic applications—such as $`(F^s)^x` for the Brauer group,
Kummer modules, elliptic-curve torsion, and unramified local duality—instead work with discrete
{name}`TauCeti.AbsoluteGaloisGroup` $`F`-modules $`M` equipped with a {name}`Module` $`R` $`M`
instance and explicit low-degree cohomology $`H^0`, $`H^1`, $`H^2`.

This file builds the shared bridge between the two for an arbitrary field $`F` and topological
scalar ring $`R`:

* {forward}`TauCeti.GalRep`: {name}`TopRep` over {name}`ZMod` $`n` for
  {name}`Field.absoluteGaloisGroup` $`F`.
* {forward}`TauCeti.galRepOfModule`: restricts the {name}`TauCeti.AbsoluteGaloisGroup` $`F`-action
  on a discrete $`R`-module $`M` along {name}`TauCeti.absoluteGaloisGroupRestrictEquiv` $`F` to
  obtain an object of {name}`TopRep` over $`R` for {name}`Field.absoluteGaloisGroup` $`F`, together
  with {forward (full := TauCeti.galRepOfModuleEquiv)}`galRepOfModuleEquiv`,
  {forward (full := TauCeti.galRepOfModuleEquiv_smul)}`galRepOfModuleEquiv_smul`,
  {forward (full := TauCeti.galRepOfModuleH0Equiv)}`galRepOfModuleH0Equiv`,
  {forward (full := TauCeti.galRepOfModuleH1Equiv)}`galRepOfModuleH1Equiv`, and
  {forward (full := TauCeti.galRepOfModuleH2Equiv)}`galRepOfModuleH2Equiv`.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology

universe u

/-- *Coefficient objects for the absolute Galois group with {lean}`ZMod n` scalars*: topological
representations of $`G_F` = {lean}`Field.absoluteGaloisGroup F` over {lean}`ZMod n`, on which
Mathlib's {name}`continuousCohomology` is defined. -/
abbrev GalRep (n : ℕ) (F : Type u) [Field F] : Type (u + 1) :=
  TopRep.{u} (ZMod n) (Field.absoluteGaloisGroup F)

section Module

variable (R : Type*) [Ring R] [TopologicalSpace R] (F : Type u) [Field F]
  (M : Type u) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup F) M] [SMulCommClass (AbsoluteGaloisGroup F) R M]
  [ContinuousSMul R M]

/-- *Bundle a discrete {lean}`AbsoluteGaloisGroup F`-module with an {lean}`R`-module structure as an
object of {lean}`TopRep R (Field.absoluteGaloisGroup F)`*, restricting the Galois action along
{lean}`TauCeti.absoluteGaloisGroupRestrictEquiv F`. -/
def galRepOfModule : TopRep.{u} R (Field.absoluteGaloisGroup F) :=
  TopRep.res
    (absoluteGaloisGroupRestrictEquiv F : Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)
    (ofDiscreteModule R (AbsoluteGaloisGroup F) M)

/-- The carrier of {lean}`galRepOfModule R F M` has the discrete topology. -/
instance : DiscreteTopology (galRepOfModule R F M).V :=
  inferInstanceAs (DiscreteTopology M)

/-- The coefficient dictionary {lean}`M ≃+ (galRepOfModule R F M).V`. -/
def galRepOfModuleEquiv : M ≃+ (galRepOfModule R F M).V :=
  AddEquiv.refl M

/-- Finiteness of {lean}`(galRepOfModule R F M).V` when {lean}`M` is finite. -/
instance [Finite M] : Finite (galRepOfModule R F M).V :=
  Finite.of_equiv M (galRepOfModuleEquiv R F M).toEquiv

/-- *The coefficient dictionary is equivariant*: {lean}`(g : Field.absoluteGaloisGroup F)` acts on
{lean}`galRepOfModule R F M` as its restriction to the separable closure acts on {lean}`M`. -/
@[simp]
theorem galRepOfModuleEquiv_smul (g : Field.absoluteGaloisGroup F) (x : M) :
    galRepOfModuleEquiv R F M (absoluteGaloisGroupRestrictEquiv F g • x) =
      (galRepOfModule R F M).ρ g (galRepOfModuleEquiv R F M x) :=
  (ofDiscreteModule_ρ_apply_apply (R := R)
      (absoluteGaloisGroupRestrictEquiv F g) x).symm.trans
    (ContRepresentation.restrict_apply_apply
      (ofDiscreteModule R (AbsoluteGaloisGroup F) M).ρ
      (absoluteGaloisGroupRestrictEquiv F :
        Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F) g x).symm

attribute [local instance] TopRep.distribMulAction

/-- *Degree-zero cohomology comparison* between explicit
$`H^0(\operatorname{AbsoluteGaloisGroup}(F), M)` and
{lean}`continuousCohomology 0 (galRepOfModule R F M)`. -/
def galRepOfModuleH0Equiv :
    H0 (AbsoluteGaloisGroup F) M ≃+ continuousCohomology 0 (galRepOfModule R F M) :=
  ((AddEquiv.ofBijective
      (explicitMap0 (AbsoluteGaloisGroup F) M
        (absoluteGaloisGroupRestrictEquiv F :
          Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)
        (galRepOfModuleEquiv R F M).toAddMonoidHom
        fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
          (TopRep.distribMulAction_smul _ g _).symm)
      (explicitMap0_bijective (AbsoluteGaloisGroup F) M
        (absoluteGaloisGroupRestrictEquiv F :
          Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)
        (absoluteGaloisGroupRestrictEquiv F).surjective
        (galRepOfModuleEquiv R F M).toAddMonoidHom
        (galRepOfModuleEquiv R F M).bijective
        fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
          (TopRep.distribMulAction_smul _ g _).symm)).trans
    (explicitH0IsoContinuousCohomology (Field.absoluteGaloisGroup F)
      (galRepOfModule R F M).V).toContinuousLinearEquiv.toAddEquiv).trans
    (ofDiscreteModuleRestrictScalarsIntEquiv (galRepOfModule R F M) 0)

/-- {name}`galRepOfModuleH0Equiv` is pullback along {lean}`absoluteGaloisGroupRestrictEquiv F`
followed by the degree-zero comparison with canonical continuous cohomology. -/
theorem galRepOfModuleH0Equiv_apply (x : H0 (AbsoluteGaloisGroup F) M) :
    galRepOfModuleH0Equiv R F M x =
      ofDiscreteModuleRestrictScalarsIntEquiv (galRepOfModule R F M) 0
        ((explicitH0IsoContinuousCohomology (Field.absoluteGaloisGroup F)
            (galRepOfModule R F M).V).hom
          (explicitMap0 (AbsoluteGaloisGroup F) M
            (absoluteGaloisGroupRestrictEquiv F :
              Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)
            (galRepOfModuleEquiv R F M).toAddMonoidHom
            (fun g m ↦ (galRepOfModuleEquiv_smul R F M g m).trans
              (TopRep.distribMulAction_smul _ g _).symm) x)) :=
  (rfl)

variable [ContinuousSMul (AbsoluteGaloisGroup F) M]

/-- {lean}`galRepOfModule R F M` is smooth and discrete when {lean}`AbsoluteGaloisGroup F` acts
continuously on {lean}`M`. -/
theorem isSmoothDiscrete_galRepOfModule :
    IsSmoothDiscrete R (galRepOfModule R F M) :=
  (ofDiscreteModule_isSmoothDiscrete R (AbsoluteGaloisGroup F) M).res
    (absoluteGaloisGroupRestrictEquiv F).continuous

/-- {name}`Fact` instance for {name}`isSmoothDiscrete_galRepOfModule`. -/
instance : Fact (IsSmoothDiscrete R (galRepOfModule R F M)) :=
  ⟨isSmoothDiscrete_galRepOfModule R F M⟩

attribute [local instance] TopRep.distribMulAction

/-- The action of {lean}`Field.absoluteGaloisGroup F` on {lean}`galRepOfModule R F M` is continuous.
-/
instance : ContinuousSMul (Field.absoluteGaloisGroup F) (galRepOfModule R F M).V :=
  (isSmoothDiscrete_galRepOfModule R F M).continuousSMul

/-- *Degree-one cohomology comparison* between explicit
$`H^1(\operatorname{AbsoluteGaloisGroup}(F), M)` and
{lean}`continuousCohomology 1 (galRepOfModule R F M)`. -/
def galRepOfModuleH1Equiv :
    H1 (AbsoluteGaloisGroup F) M ≃+ continuousCohomology 1 (galRepOfModule R F M) :=
  (explicitMap1Equiv (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
      (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F)
      (galRepOfModuleEquiv R F M) continuous_of_discreteTopology
      continuous_of_discreteTopology
      fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
        (TopRep.distribMulAction_smul _ g _).symm).trans
    (galRepOfModule R F M).explicitH1AddEquivContinuousCohomologyOfDiscrete

/-- {name}`galRepOfModuleH1Equiv` is degree-one pullback along
{lean}`absoluteGaloisGroupRestrictEquiv F` followed by the comparison with canonical continuous
cohomology. -/
theorem galRepOfModuleH1Equiv_apply (x : H1 (AbsoluteGaloisGroup F) M) :
    galRepOfModuleH1Equiv R F M x =
      (galRepOfModule R F M).explicitH1AddEquivContinuousCohomologyOfDiscrete
        (explicitMap1 (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
          (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F).toContinuousMonoidHom
          (galRepOfModuleEquiv R F M).toAddMonoidHom continuous_of_discreteTopology
          (fun g m ↦ (galRepOfModuleEquiv_smul R F M g m).trans
            (TopRep.distribMulAction_smul _ g _).symm) x) := by
  rw [galRepOfModuleH1Equiv, AddEquiv.trans_apply, explicitMap1Equiv_apply]

/-- *Degree-two cohomology comparison* between explicit
$`H^2(\operatorname{AbsoluteGaloisGroup}(F), M)` and
{lean}`continuousCohomology 2 (galRepOfModule R F M)`. -/
def galRepOfModuleH2Equiv :
    H2 (AbsoluteGaloisGroup F) M ≃+ continuousCohomology 2 (galRepOfModule R F M) :=
  (explicitMap2Equiv (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
      (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F)
      (galRepOfModuleEquiv R F M) continuous_of_discreteTopology
      continuous_of_discreteTopology
      fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
        (TopRep.distribMulAction_smul _ g _).symm).trans
    (galRepOfModule R F M).explicitH2AddEquivContinuousCohomologyOfDiscrete

/-- {name}`galRepOfModuleH2Equiv` is degree-two pullback along
{lean}`absoluteGaloisGroupRestrictEquiv F` followed by the comparison with canonical continuous
cohomology. -/
theorem galRepOfModuleH2Equiv_apply (x : H2 (AbsoluteGaloisGroup F) M) :
    galRepOfModuleH2Equiv R F M x =
      (galRepOfModule R F M).explicitH2AddEquivContinuousCohomologyOfDiscrete
        (explicitMap2 (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
          (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F).toContinuousMonoidHom
          (galRepOfModuleEquiv R F M).toAddMonoidHom continuous_of_discreteTopology
          (fun g m ↦ (galRepOfModuleEquiv_smul R F M g m).trans
            (TopRep.distribMulAction_smul _ g _).symm) x) := by
  rw [galRepOfModuleH2Equiv, AddEquiv.trans_apply, explicitMap2Equiv_apply]

end Module

end TauCeti
