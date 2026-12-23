/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Map
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernels of an isogeny, of its dual, and of their degree

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a field $`K`, with dual
$`\hat{\varphi} : W_2 \to W_1` and degree $`m = \deg \varphi`, so that
$`\hat{\varphi} \circ \varphi = [m]`. A point of $`E_1(K^s)` killed by $`\varphi` is killed by $`m`,
and $`\varphi` sends $`E_1(K^s)[m]` into the kernel of $`\hat{\varphi}`. When $`\varphi` is
separable it is onto on points over $`K^s`, and this gives the short exact sequence of discrete
$`G_K`-modules

```
0 ⟶ E₁(Kˢ)[φ] ⟶ E₁(Kˢ)[m] ⟶ E₂(Kˢ)[φ̂] ⟶ 0.
```

This file records its two consequences in degree one, which relate the cohomology of the kernels of
$`\varphi`, of $`[m]` and of $`\hat{\varphi}`, and so the Selmer groups
$`\operatorname{Sel}_{\varphi}`, $`\operatorname{Sel}_m` and $`\operatorname{Sel}_{\hat{\varphi}}`:

* the sequence $`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1[m]) \to H^1(G_K, E_2[\hat{\varphi}])` is
  exact;
* the kernel of $`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1[m])` consists of the Kummer classes of the
  points of $`E_2(K)` killed by $`\hat{\varphi}`. Indeed the connecting map
  $`H^0(G_K, E_2[\hat{\varphi}]) \to H^1(G_K, E_1[\varphi])` is the Kummer map of $`\varphi` on
  $`E_2(K)[\hat{\varphi}]`, since a preimage under $`\varphi` of a point of $`E_2(K)[\hat{\varphi}]`
  is automatically $`m`-torsion.

## Main definitions

* {forward}`TauCeti.Isogeny.kerCoeffToTorsionCoeff`: the inclusion
  $`E_1(K^s)[\varphi] \to E_1(K^s)[\deg \varphi]`.
* {forward}`TauCeti.Isogeny.torsionCoeffToDualKerCoeff`: the map
  $`E_1(K^s)[\deg \varphi] \to E_2(K^s)[\hat{\varphi}]` induced by $`\varphi`.
* {forward}`TauCeti.Isogeny.torsionShortExact`: for separable $`\varphi`, the short exact sequence
  $`0 \to E_1(K^s)[\varphi] \to E_1(K^s)[\deg \varphi] \to E_2(K^s)[\hat{\varphi}] \to 0`.
* {forward}`TauCeti.Isogeny.finite_kerCoeff_ofIsogeny`: $`E_1(K^s)[\varphi]` is finite.

## Main results

* {forward}`TauCeti.Isogeny.degree_nsmul_kerCoeff_eq_zero`: $`E_1(K^s)[\varphi]` is killed by
  $`\deg \varphi`.
* {forward}`TauCeti.Isogeny.degree_nsmul_H1_kerCoeff_dual_eq_zero`: $`H^1(K, E_2[\hat{\varphi}])` is
  killed by $`\deg \varphi`, and
  {forward}`TauCeti.Isogeny.degree_nsmul_H1_kerCoeff_baseChange_dual_eq_zero`: so is
  $`H^1(L, E_2[\hat{\varphi}])` for every extension $`L` of $`K`.
* {forward}`TauCeti.Isogeny.range_explicitCoeff1_kerCoeffToTorsionCoeff`: exactness of
  $`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1[\deg \varphi]) \to H^1(G_K, E_2[\hat{\varphi}])`.
* {forward}`TauCeti.Isogeny.explicitCoeff1_kerCoeffToTorsionCoeff_eq_zero_iff`: a class of
  $`H^1(G_K, E_1[\varphi])` dies in $`H^1(G_K, E_1[\deg \varphi])` exactly when it is the Kummer
  class of a point of $`E_2(K)` killed by $`\hat{\varphi}`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.6.1 and X.4.
-/

public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.ContCohomology

namespace TauCeti.Isogeny

open Hom

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- *$`\hat{\varphi} \circ \varphi = [\deg \varphi]` on the points over $`K^s`.* -/
@[simp]
theorem pointCoeffMap_dual_pointCoeffMap (P : W₁.PointCoeff) :
    (ofIsogeny φ.dual).pointCoeffMap ((ofIsogeny φ).pointCoeffMap P) = φ.degree • P := by
  rw [← DistribMulActionHom.comp_apply, ← pointCoeffMap_comp, ofIsogeny_dual_comp_ofIsogeny,
    pointCoeffMap_nsmul, pointCoeffMap_id, DistribMulActionHom.id_apply]

/-! ### The coefficient maps -/

/-- *The inclusion $`E_1(K^s)[\varphi] \to E_1(K^s)[\deg \varphi]`*: a point killed by {lean}`φ` is
killed by $`\deg \varphi`, since $`\hat{\varphi} \circ \varphi = [\deg \varphi]`. -/
def kerCoeffToTorsionCoeff :
    (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup K] W₁.TorsionCoeff φ.degree where
  toFun P := ⟨P, by
    have hP : (ofIsogeny φ).pointCoeffMap (P : W₁.PointCoeff) = 0 := P.property
    rw [AddSubgroup.torsionBy.nsmul_iff, ← pointCoeffMap_dual_pointCoeffMap, hP, map_zero]⟩
  map_smul' σ P := Subtype.ext <| by rw [coe_smul_torsionCoeff, coe_smul_kerCoeff]; rfl
  map_zero' := (rfl)
  map_add' _ _ := (rfl)

/-- The inclusion $`E_1(K^s)[\varphi] \to E_1(K^s)[\deg \varphi]` does not move points of
$`E_1(K^s)`. -/
@[simp]
theorem coe_kerCoeffToTorsionCoeff (P : (ofIsogeny φ).KerCoeff) :
    (φ.kerCoeffToTorsionCoeff P : W₁.PointCoeff) = P :=
  (rfl)

/-- *The kernel of an isogeny is killed by its degree*: $`\deg \varphi \cdot P = 0` for
$`P \in E_1(K^s)[\varphi]`, since $`\hat{\varphi} \circ \varphi = [\deg \varphi]`. -/
theorem degree_nsmul_kerCoeff_eq_zero (P : (ofIsogeny φ).KerCoeff) : φ.degree • P = 0 := by
  have h := congrArg Subtype.val (AddSubgroup.torsionBy.nsmul (φ.kerCoeffToTorsionCoeff P))
  rw [AddSubgroup.coe_nsmul, coe_kerCoeffToTorsionCoeff, ZeroMemClass.coe_zero] at h
  exact Subtype.ext (by rw [AddSubgroup.coe_nsmul, h, ZeroMemClass.coe_zero])

/-- $`H^1(K, E_1[\varphi])` is killed by $`\deg \varphi`, since $`E_1(K^s)[\varphi]` is. -/
theorem degree_nsmul_H1_kerCoeff_eq_zero
    (x : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) : φ.degree • x = 0 :=
  nsmul_H1_eq_zero φ.degree_nsmul_kerCoeff_eq_zero x

/-- For every extension {lean}`L` of {lean}`K`, $`H^1(L, E_1[\varphi])` is killed by
$`\deg \varphi`: this is {name}`TauCeti.Isogeny.degree_nsmul_H1_kerCoeff_eq_zero` for the base
change of {lean}`φ` to {lean}`L`. -/
theorem degree_nsmul_H1_kerCoeff_baseChange_eq_zero {L : Type*} [Field L] [Algebra K L]
    (x : H1 (AbsoluteGaloisGroup L) (ofIsogeny (φ.baseChange L)).KerCoeff) :
    φ.degree • x = 0 := by
  simpa only [degree_baseChange] using (φ.baseChange L).degree_nsmul_H1_kerCoeff_eq_zero x

/-- $`H^1(K, E_2[\hat{\varphi}])` is killed by $`\deg \varphi`, since $`E_2(K^s)[\hat{\varphi}]` is
killed by $`\deg \hat{\varphi} = \deg \varphi`. -/
theorem degree_nsmul_H1_kerCoeff_dual_eq_zero
    (y : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) : φ.degree • y = 0 :=
  nsmul_H1_eq_zero (fun Q ↦ by simpa only [degree_dual] using
    degree_nsmul_kerCoeff_eq_zero φ.dual Q) y

/-- For every extension {lean}`L` of {lean}`K`, $`H^1(L, E_2[\hat{\varphi}])` is killed by
$`\deg \varphi`: this is {name}`TauCeti.Isogeny.degree_nsmul_H1_kerCoeff_dual_eq_zero` for the base
change of {lean}`φ` to {lean}`L`. -/
theorem degree_nsmul_H1_kerCoeff_baseChange_dual_eq_zero {L : Type*} [Field L] [Algebra K L]
    (y : H1 (AbsoluteGaloisGroup L) (ofIsogeny (φ.baseChange L).dual).KerCoeff) :
    φ.degree • y = 0 := by
  simpa only [degree_baseChange] using (φ.baseChange L).degree_nsmul_H1_kerCoeff_dual_eq_zero y

/-- $`E_1(K^s)[\varphi]` is finite: it lies in the finite group $`E_1(K^s)[\deg \varphi]`. Unlike
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Finiteness.Basic")}`TauCeti.Isogeny.Hom.finite_kerCoeff`,
which covers every nonzero morphism, this needs no input beyond the degree. It is an instance
because the continuity of the Galois action on the internal dual
$`\operatorname{Hom}(E_1(K^s)[\varphi], \mu_n)` is inferred from it. -/
instance finite_kerCoeff_ofIsogeny : Finite (ofIsogeny φ).KerCoeff :=
  Finite.of_injective (φ.kerCoeffToTorsionCoeff : _ → W₁.TorsionCoeff φ.degree) fun _ _ h ↦
    Subtype.ext (by simpa using congrArg Subtype.val h)

/-- *The map $`E_1(K^s)[\deg \varphi] \to E_2(K^s)[\hat{\varphi}]` induced by {lean}`φ`*: the image
under {lean}`φ` of a point killed by $`\deg \varphi` is killed by $`\hat{\varphi}`, since
$`\hat{\varphi} \circ \varphi = [\deg \varphi]`. -/
def torsionCoeffToDualKerCoeff :
    W₁.TorsionCoeff φ.degree →+[AbsoluteGaloisGroup K] (ofIsogeny φ.dual).KerCoeff where
  toFun P := ⟨(ofIsogeny φ).pointCoeffMap P, by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, pointCoeffMap_dual_pointCoeffMap]
    exact AddSubgroup.torsionBy.nsmul_iff.1 P.property⟩
  map_smul' σ P := Subtype.ext <| by
    simp only [MonoidHom.id_apply, coe_smul_kerCoeff, coe_smul_torsionCoeff, map_smul]
  map_zero' := Subtype.ext <| by simp only [ZeroMemClass.coe_zero, map_zero]
  map_add' _ _ := Subtype.ext <| by simp only [AddSubgroup.coe_add, _root_.map_add]

/-- The map $`E_1(K^s)[\deg \varphi] \to E_2(K^s)[\hat{\varphi}]` is {lean}`φ` on points of
$`E_1(K^s)`. -/
@[simp]
theorem coe_torsionCoeffToDualKerCoeff (P : W₁.TorsionCoeff φ.degree) :
    (φ.torsionCoeffToDualKerCoeff P : W₂.PointCoeff) = (ofIsogeny φ).pointCoeffMap P :=
  (rfl)

/-- *$`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1[\deg \varphi]) \to H^1(G_K, E_1)` is the map induced
by the inclusion $`E_1(K^s)[\varphi] \to E_1(K^s)`.* -/
@[simp]
theorem explicitCoeff1_torsionCoeffIncl_kerCoeffToTorsionCoeff
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :
    explicitCoeff1 _ _ (W₁.torsionCoeffIncl φ.degree) continuous_of_discreteTopology
        (explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology c) =
      explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology c := by
  have h : (W₁.torsionCoeffIncl φ.degree).comp φ.kerCoeffToTorsionCoeff =
      (ofIsogeny φ).kerCoeffIncl := by
    ext
    rw [DistribMulActionHom.comp_apply, torsionCoeffIncl_apply, kerCoeffIncl_apply,
      coe_kerCoeffToTorsionCoeff]
  rw [← AddMonoidHom.comp_apply, ← explicitCoeff1_comp]
  simp only [h]

/-- *$`H^1(G_K, E_1[\deg \varphi]) \to H^1(G_K, E_2[\hat{\varphi}]) \to H^1(G_K, E_2)` is the map
induced by {lean}`φ` on $`H^1(G_K, E_1)`*, after the map induced by the inclusion
$`E_1(K^s)[\deg \varphi] \to E_1(K^s)`. -/
@[simp]
theorem explicitCoeff1_kerCoeffIncl_torsionCoeffToDualKerCoeff
    (c : H1 (AbsoluteGaloisGroup K) (W₁.TorsionCoeff φ.degree)) :
    explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology
        (explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology c) =
      (ofIsogeny φ).pointH1Map
        (explicitCoeff1 _ _ (W₁.torsionCoeffIncl φ.degree) continuous_of_discreteTopology c) := by
  rw [pointH1Map_def, explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1,
    explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl (by ext; simp) c

/-! ### The short exact sequence of a separable isogeny -/

section Separable

variable [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]

/-- *$`E_1(K^s)[\deg \varphi] \to E_2(K^s)[\hat{\varphi}]` is onto* for a separable isogeny
{lean}`φ`: a preimage under {lean}`φ` of a point killed by $`\hat{\varphi}` is killed by
$`\hat{\varphi} \circ \varphi = [\deg \varphi]`. -/
theorem torsionCoeffToDualKerCoeff_surjective :
    Function.Surjective φ.torsionCoeffToDualKerCoeff := by
  rintro ⟨Q, hQ⟩
  obtain ⟨P, hP⟩ := φ.pointCoeffMap_ofIsogeny_surjective Q
  refine ⟨⟨P, ?_⟩, Subtype.ext hP⟩
  rw [AddSubgroup.torsionBy.nsmul_iff, ← pointCoeffMap_dual_pointCoeffMap, hP]
  exact hQ

/-- *The short exact sequence
$`0 \to E_1(K^s)[\varphi] \to E_1(K^s)[\deg \varphi] \to E_2(K^s)[\hat{\varphi}] \to 0`* of a
separable isogeny {lean}`φ` (Silverman X.4). -/
def torsionShortExact :
    DiscreteShortExact (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff (W₁.TorsionCoeff φ.degree)
      (ofIsogeny φ.dual).KerCoeff where
  incl := φ.kerCoeffToTorsionCoeff
  proj := φ.torsionCoeffToDualKerCoeff
  incl_equivariant := map_smul φ.kerCoeffToTorsionCoeff
  proj_equivariant := map_smul φ.torsionCoeffToDualKerCoeff
  incl_injective _ _ h := Subtype.ext (congrArg Subtype.val h :)
  proj_surjective := φ.torsionCoeffToDualKerCoeff_surjective
  exact P := by
    refine ⟨fun h ↦ ⟨⟨P, congrArg Subtype.val h⟩, rfl⟩, ?_⟩
    rintro ⟨Q, rfl⟩
    exact Subtype.ext Q.property

/-- The inclusion of {lean}`torsionShortExact φ` is {name}`TauCeti.Isogeny.kerCoeffToTorsionCoeff`.
-/
@[simp]
theorem torsionShortExact_inclDistribMulActionHom :
    φ.torsionShortExact.inclDistribMulActionHom = φ.kerCoeffToTorsionCoeff := by
  ext
  rw [DiscreteShortExact.inclDistribMulActionHom_apply]
  rfl

/-- The projection of {lean}`torsionShortExact φ` is
{name}`TauCeti.Isogeny.torsionCoeffToDualKerCoeff`. -/
@[simp]
theorem torsionShortExact_projDistribMulActionHom :
    φ.torsionShortExact.projDistribMulActionHom = φ.torsionCoeffToDualKerCoeff := by
  ext
  rw [DiscreteShortExact.projDistribMulActionHom_apply]
  rfl

/-- *$`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1[\deg \varphi]) \to H^1(G_K, E_2[\hat{\varphi}])` is
exact* for a separable isogeny {lean}`φ`. -/
theorem range_explicitCoeff1_kerCoeffToTorsionCoeff :
    (explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology).range =
      (explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology).ker := by
  have := φ.torsionShortExact.explicitLongExact_H1B
  rwa [torsionShortExact_inclDistribMulActionHom, torsionShortExact_projDistribMulActionHom] at this

variable [DecidableEq K]

/-- *The connecting map of {lean}`torsionShortExact φ` is the Kummer map of {lean}`φ`*: on an
invariant of $`E_2(K^s)[\hat{\varphi}]` coming from $`Q \in E_2(K)`, the connecting map
$`H^0(G_K, E_2[\hat{\varphi}]) \to H^1(G_K, E_1[\varphi])` takes the value {lean}`φ.kummerMap Q`. -/
theorem explicitDelta0_torsionShortExact {Q : W₂.toAffine.Point}
    {d : H0 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff}
    (hd : ((d : (ofIsogeny φ.dual).KerCoeff) : W₂.PointCoeff) = W₂.basePointCoeff Q) :
    φ.torsionShortExact.explicitDelta0 d = φ.kummerMap Q := by
  obtain ⟨P, hP⟩ := φ.pointCoeffMap_ofIsogeny_surjective (W₂.basePointCoeff Q)
  have hPm : P ∈ AddSubgroup.torsionBy W₁.PointCoeff φ.degree := by
    have hd' : (ofIsogeny φ.dual).pointCoeffMap ((d : (ofIsogeny φ.dual).KerCoeff) :
        W₂.PointCoeff) = 0 := (d : (ofIsogeny φ.dual).KerCoeff).property
    rw [AddSubgroup.torsionBy.nsmul_iff, ← pointCoeffMap_dual_pointCoeffMap, hP, ← hd, hd']
  rw [φ.torsionShortExact.explicitDelta0_apply d (b := ⟨P, hPm⟩) (Subtype.ext (hP.trans hd.symm))
    (a := kummerCocycle hP) fun σ ↦ Subtype.ext (by
      rw [AddSubgroup.coe_sub, coe_smul_torsionCoeff]
      exact coe_kummerCocycle hP σ), kummerMap_eq_H1pi hP]

/-- *The kernel of $`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1[\deg \varphi])` consists of the Kummer
classes of the points of $`E_2(K)` killed by $`\hat{\varphi}`*, for a separable isogeny {lean}`φ`.
-/
theorem explicitCoeff1_kerCoeffToTorsionCoeff_eq_zero_iff
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology c = 0 ↔
      ∃ Q : W₂.toAffine.Point, (ofIsogeny φ.dual).pointMap Q = 0 ∧ φ.kummerMap Q = c := by
  rw [← AddMonoidHom.mem_ker, ← torsionShortExact_inclDistribMulActionHom,
    ← φ.torsionShortExact.explicitLongExact_H1A]
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨Q, hQ⟩ := W₂.mem_H0_pointCoeff_iff.1 <| (FixedPoints.mem_addSubgroup _ _ _).2
      fun σ ↦ (coe_smul_kerCoeff σ _).symm.trans
        (congrArg Subtype.val ((FixedPoints.mem_addSubgroup _ _ _).1 d.property σ))
    refine ⟨Q, W₁.basePointCoeff_injective ?_, (φ.explicitDelta0_torsionShortExact hQ.symm).symm⟩
    rw [← pointCoeffMap_basePointCoeff, hQ, map_zero]
    exact (d : (ofIsogeny φ.dual).KerCoeff).property
  · rintro ⟨Q, hQ, rfl⟩
    have hmem : W₂.basePointCoeff Q ∈
        ((ofIsogeny φ.dual).pointCoeffMap : W₂.PointCoeff →+ W₁.PointCoeff).ker := by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass, pointCoeffMap_basePointCoeff, hQ,
        map_zero]
    refine ⟨⟨⟨W₂.basePointCoeff Q, hmem⟩, (FixedPoints.mem_addSubgroup _ _ _).2 fun σ ↦
      Subtype.ext ?_⟩, φ.explicitDelta0_torsionShortExact rfl⟩
    rw [coe_smul_kerCoeff, smul_basePointCoeff]

end Separable

end TauCeti.Isogeny
