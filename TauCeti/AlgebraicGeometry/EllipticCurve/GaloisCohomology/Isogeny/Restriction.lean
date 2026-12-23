/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Map
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of the Galois cohomology of the kernel of an isogeny

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a field $`K`, let $`L/K` be a
field extension, and let $`\tau`, a $`K`-algebra map from $`K^s` to $`L^s`, be a $`K`-embedding of
separable closures. Applying $`\tau` to coordinates ({name}`WeierstrassCurve.pointCoeffBaseChange`)
carries the kernel $`E_1(K^s)[\varphi]` into the kernel $`E_1(L^s)[\varphi]` of the base change of
$`\varphi` to $`L`, equivariantly along $`\operatorname{absoluteGaloisGroupMap}(\tau) : G_L \to G_K`
({name}`TauCeti.absoluteGaloisGroupMap`), and so induces a restriction map

```
φ.kerRes τ : H¹(G_K, E₁(Kˢ)[φ]) → H¹(G_L, E₁(Lˢ)[φ]).
```

This is the isogeny analogue of {name}`WeierstrassCurve.torsionRes` in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Restriction`, and like it,
restriction commutes with the map induced by the inclusion $`E_1[\varphi] \to E_1` and, for
separable $`\varphi`, with the Kummer maps of $`\varphi` of
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Descent`. This is what
lets the image of a local Kummer map of $`\varphi` serve as the local condition of the
$`\varphi`-Selmer group.

## Main definitions

* {forward}`TauCeti.Isogeny.kerCoeffBaseChange`: the equivariant map
  $`E_1(K^s)[\varphi] \to E_1(L^s)[\varphi]` along $`\tau`.
* {forward}`TauCeti.Isogeny.kerRes`: restriction
  $`H^1(G_K, E_1[\varphi]) \to H^1(G_L, E_1[\varphi])`.
* {forward}`TauCeti.Isogeny.dualKerRes`: restriction
  $`H^1(G_K, E_2[\hat{\varphi}]) \to H^1(G_L, E_2[\widehat{\varphi_L}])` into the kernel of the dual
  of the base change $`\varphi_L` of $`\varphi`, which agrees with the base change of
  $`\hat{\varphi}` only propositionally.

## Main results

* {forward}`TauCeti.Isogeny.pointCoeffMap_baseChange_pointCoeffBaseChange`: the action of an isogeny
  over $`K` on the points over the separable closures commutes with restriction along $`\tau`.
* {forward}`TauCeti.Isogeny.pointRes_kerCoeffIncl`,
  {forward}`TauCeti.Isogeny.pointRes_dualKerCoeffIncl`: restriction commutes with
  $`H^1(G, E_1[\varphi]) \to H^1(G, E_1)` and $`H^1(G, E_2[\hat{\varphi}]) \to H^1(G, E_2)`.
* {forward}`TauCeti.Isogeny.dualKerRes_eq_explicitMap1`:
  {forward (full := TauCeti.Isogeny.dualKerRes)}`dualKerRes` is the pullback along $`\tau` and
  {forward (full := TauCeti.Isogeny.dualKerCoeffBaseChange)}`dualKerCoeffBaseChange`.
* {forward}`TauCeti.Isogeny.kerRes_kummerMap`: restriction commutes with the Kummer maps of
  $`\varphi`.
* {forward}`TauCeti.Isogeny.explicitCoeff1_kerCoeffIncl_dualKerRes`:
  {forward (full := TauCeti.Isogeny.dualKerRes)}`dualKerRes` and the restriction
  {forward}`TauCeti.Isogeny.kerRes` of $`\hat{\varphi}` agree after inclusion into $`H^1(G_L, E_2)`.
* {forward}`TauCeti.Isogeny.dualKerRes_eq_zero_iff`:
  {forward (full := TauCeti.Isogeny.dualKerRes)}`dualKerRes` and the restriction of $`\hat{\varphi}`
  have the same kernel.
* {forward}`TauCeti.Isogeny.dualKerRes_kummerMap`:
  {forward (full := TauCeti.Isogeny.dualKerRes)}`dualKerRes` carries Kummer classes of
  $`\hat{\varphi}` to Kummer classes of the dual of $`\varphi_L`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.
-/

public section

noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.ContCohomology

open Hom (ofIsogeny)

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

variable {L : Type*} [Field L] [Algebra K L]
  (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

variable (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- *The isogeny over {lean}`K` commutes with restriction along {lean}`τ`*, as
{name}`TauCeti.Isogeny.Hom.pointCoeffBaseChange_pointCoeffMap`, with the base change of {lean}`φ`
read as an isogeny. -/
theorem pointCoeffMap_baseChange_pointCoeffBaseChange (P : W₁.PointCoeff) :
    (ofIsogeny (φ.baseChange L)).pointCoeffMap (W₁.pointCoeffBaseChange τ P) =
      W₂.pointCoeffBaseChange τ ((ofIsogeny φ).pointCoeffMap P) := by
  rw [Hom.pointCoeffBaseChange_pointCoeffMap τ, Hom.ofIsogeny_map]
  rfl

/-- *The coordinate map along {lean}`τ` carries $`E_1(K^s)[\varphi]` into $`E_1(L^s)[\varphi]`.* -/
theorem pointCoeffBaseChange_mem_kerCoeff {P : W₁.PointCoeff}
    (hP : P ∈ ((ofIsogeny φ).pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker) :
    W₁.pointCoeffBaseChange τ P ∈
      ((ofIsogeny (φ.baseChange L)).pointCoeffMap :
        (W₁⁄L).PointCoeff →+ (W₂⁄L).PointCoeff).ker := by
  rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_ofClass] at hP ⊢
  rw [pointCoeffMap_baseChange_pointCoeffBaseChange, hP, map_zero]

/-- *The map $`E_1(K^s)[\varphi] \to E_1(L^s)[\varphi]`* along {lean}`τ`, the restriction of
$`\operatorname{pointCoeffBaseChange}(\tau)` to the kernel of {lean}`φ`. -/
def kerCoeffBaseChange :
    (ofIsogeny φ).KerCoeff →+ (ofIsogeny (φ.baseChange L)).KerCoeff :=
  ((W₁.pointCoeffBaseChange τ).comp
      ((ofIsogeny φ).pointCoeffMap : W₁.PointCoeff →+ W₂.PointCoeff).ker.subtype).codRestrict _
    fun P ↦ φ.pointCoeffBaseChange_mem_kerCoeff τ P.property

@[simp]
theorem coe_kerCoeffBaseChange (P : (ofIsogeny φ).KerCoeff) :
    (φ.kerCoeffBaseChange τ P : (W₁⁄L).PointCoeff) = W₁.pointCoeffBaseChange τ P :=
  (rfl)

/-- *{lean}`φ.kerCoeffBaseChange τ` is equivariant* along
$`\operatorname{absoluteGaloisGroupMap}(\tau) : G_L \to G_K`. -/
@[simp]
theorem kerCoeffBaseChange_smul (g : AbsoluteGaloisGroup L) (P : (ofIsogeny φ).KerCoeff) :
    φ.kerCoeffBaseChange τ (absoluteGaloisGroupMap τ g • P) = g • φ.kerCoeffBaseChange τ P :=
  Subtype.ext <| by
    rw [coe_kerCoeffBaseChange, Hom.coe_smul_kerCoeff, Hom.coe_smul_kerCoeff,
      coe_kerCoeffBaseChange, pointCoeffBaseChange_smul]

/-- *Restriction $`H^1(G_K, E_1[\varphi]) \to H^1(G_L, E_1[\varphi])`* along {lean}`τ`: pullback
along the compatible pair
$`(\operatorname{absoluteGaloisGroupMap}(\tau), \operatorname{kerCoeffBaseChange}(\tau))`. -/
def kerRes :
    H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff →+
      H1 (AbsoluteGaloisGroup L) (ofIsogeny (φ.baseChange L)).KerCoeff :=
  explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (φ.kerCoeffBaseChange τ)
    continuous_of_discreteTopology (φ.kerCoeffBaseChange_smul τ)

/-- {name}`kerRes` {lean}`τ` is the pullback along
$`(\operatorname{absoluteGaloisGroupMap}(\tau), \operatorname{kerCoeffBaseChange}(\tau))`. -/
theorem kerRes_eq_explicitMap1 :
    φ.kerRes τ = explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (φ.kerCoeffBaseChange τ)
      continuous_of_discreteTopology (φ.kerCoeffBaseChange_smul τ) :=
  (rfl)

/-- *Restriction commutes with $`H^1(G, E_1[\varphi]) \to H^1(G, E_1)`*, the map induced by the
inclusion $`E_1[\varphi] \to E_1`. -/
@[simp]
theorem pointRes_kerCoeffIncl (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :
    W₁.pointRes τ
        (explicitCoeff1 _ _ (ofIsogeny φ).kerCoeffIncl continuous_of_discreteTopology c) =
      explicitCoeff1 _ _ (ofIsogeny (φ.baseChange L)).kerCoeffIncl continuous_of_discreteTopology
        (φ.kerRes τ c) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1, pointRes_eq_explicitMap1,
    kerRes_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by ext; simp) c

/-! ### Restriction to the kernel of the dual of the base change -/

/-- *The kernels of $`\hat{\varphi}_L` and $`\widehat{\varphi_L}` agree* as subgroups of
$`E_2(L^s)`: the base change of the dual of {lean}`φ` is the dual of its base change, by
{name}`TauCeti.Isogeny.dual_map`.
-/
theorem ker_pointCoeffMap_dual_baseChange :
    ((ofIsogeny (φ.dual.baseChange L)).pointCoeffMap :
        (W₂⁄L).PointCoeff →+ (W₁⁄L).PointCoeff).ker =
      ((ofIsogeny (φ.baseChange L).dual).pointCoeffMap :
        (W₂⁄L).PointCoeff →+ (W₁⁄L).PointCoeff).ker := by
  rw [baseChange, dual_map φ (algebraMap K L)]
  -- The dual produced by `dual_map` lives over the curves `W.toAffine.map (algebraMap K L)`, which
  -- are `(W⁄L).toAffine` by definition of `WeierstrassCurve.baseChange`. These curves occur in the
  -- types, so they are identified definitionally rather than by rewriting.
  rfl

/-- *The coordinate map along {lean}`τ` carries $`E_2(K^s)[\hat{\varphi}]` into
$`E_2(L^s)[\widehat{\varphi_L}]`*, the kernel of the dual of the base change of {lean}`φ`. -/
theorem pointCoeffBaseChange_mem_kerCoeff_dual {Q : W₂.PointCoeff}
    (hQ : Q ∈ ((ofIsogeny φ.dual).pointCoeffMap : W₂.PointCoeff →+ W₁.PointCoeff).ker) :
    W₂.pointCoeffBaseChange τ Q ∈
      ((ofIsogeny (φ.baseChange L).dual).pointCoeffMap :
        (W₂⁄L).PointCoeff →+ (W₁⁄L).PointCoeff).ker := by
  rw [← ker_pointCoeffMap_dual_baseChange]
  exact φ.dual.pointCoeffBaseChange_mem_kerCoeff τ hQ

/-- *The map $`E_2(K^s)[\hat{\varphi}] \to E_2(L^s)[\widehat{\varphi_L}]`* along {lean}`τ`, the
restriction of $`\operatorname{pointCoeffBaseChange}(\tau)` to the kernel of $`\hat{\varphi}`. -/
def dualKerCoeffBaseChange :
    (ofIsogeny φ.dual).KerCoeff →+ (ofIsogeny (φ.baseChange L).dual).KerCoeff :=
  ((W₂.pointCoeffBaseChange τ).comp
      ((ofIsogeny φ.dual).pointCoeffMap : W₂.PointCoeff →+ W₁.PointCoeff).ker.subtype).codRestrict
    _ fun Q ↦ φ.pointCoeffBaseChange_mem_kerCoeff_dual τ Q.property

@[simp]
theorem coe_dualKerCoeffBaseChange (Q : (ofIsogeny φ.dual).KerCoeff) :
    (φ.dualKerCoeffBaseChange τ Q : (W₂⁄L).PointCoeff) = W₂.pointCoeffBaseChange τ Q :=
  (rfl)

/-- *{lean}`φ.dualKerCoeffBaseChange τ` is equivariant* along
$`\operatorname{absoluteGaloisGroupMap}(\tau) : G_L \to G_K`. -/
@[simp]
theorem dualKerCoeffBaseChange_smul (g : AbsoluteGaloisGroup L)
    (Q : (ofIsogeny φ.dual).KerCoeff) :
    φ.dualKerCoeffBaseChange τ (absoluteGaloisGroupMap τ g • Q) =
      g • φ.dualKerCoeffBaseChange τ Q :=
  Subtype.ext <| by
    rw [coe_dualKerCoeffBaseChange, Hom.coe_smul_kerCoeff, Hom.coe_smul_kerCoeff,
      coe_dualKerCoeffBaseChange, pointCoeffBaseChange_smul]

/-- *Restriction $`H^1(G_K, E_2[\hat{\varphi}]) \to H^1(G_L, E_2[\widehat{\varphi_L}])`* along
{lean}`τ`: pullback along the compatible pair
$`(\operatorname{absoluteGaloisGroupMap}(\tau), \operatorname{dualKerCoeffBaseChange}(\tau))`. Its
target is the first cohomology of the kernel of the dual of $`\varphi_L`, on which the local Tate
pairings of $`\varphi_L` are defined. -/
def dualKerRes :
    H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff →+
      H1 (AbsoluteGaloisGroup L) (ofIsogeny (φ.baseChange L).dual).KerCoeff :=
  explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (φ.dualKerCoeffBaseChange τ)
    continuous_of_discreteTopology (φ.dualKerCoeffBaseChange_smul τ)

/-- {lean}`φ.dualKerRes τ` is the pullback along
$`(\operatorname{absoluteGaloisGroupMap}(\tau), \operatorname{dualKerCoeffBaseChange}(\tau))`. -/
theorem dualKerRes_eq_explicitMap1 :
    φ.dualKerRes τ = explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ)
      (φ.dualKerCoeffBaseChange τ) continuous_of_discreteTopology
      (φ.dualKerCoeffBaseChange_smul τ) :=
  (rfl)

/-- *{lean}`φ.dualKerRes τ` agrees with the restriction of $`\hat{\varphi}` in $`H^1(G_L, E_2)`*:
after inclusion of the kernels into the points, the restriction {lean}`φ.dualKerRes τ c` into
$`E_2(L^s)[\widehat{\varphi_L}]` and the restriction {lean}`φ.dual.kerRes τ c` of $`\hat{\varphi}`
into $`E_2(L^s)[\hat{\varphi}_L]` have the same image. In particular {lean}`φ.dualKerRes τ` carries
a class satisfying the local condition of the $`\hat{\varphi}`-Selmer structure at {lean}`L` to a
class that is trivial in $`H^1(G_L, E_2)`. -/
@[simp]
theorem explicitCoeff1_kerCoeffIncl_dualKerRes
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    explicitCoeff1 _ _ (ofIsogeny (φ.baseChange L).dual).kerCoeffIncl
        continuous_of_discreteTopology (φ.dualKerRes τ c) =
      explicitCoeff1 _ _ (ofIsogeny (φ.dual.baseChange L)).kerCoeffIncl
        continuous_of_discreteTopology (φ.dual.kerRes τ c) := by
  rw [← pointRes_kerCoeffIncl, explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1,
    pointRes_eq_explicitMap1, dualKerRes_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by ext; simp) c

/-- *Restriction of the dual kernel commutes with $`H^1(G, E_2[\hat{\varphi}]) \to H^1(G, E_2)`*, by
{name}`pointRes_kerCoeffIncl` for $`\hat{\varphi}`. This identifies the local Selmer conditions of
$`\hat{\varphi}` with the kernel conditions of the dual of the base change of {lean}`φ`. Not
{attr}`@[simp]`: {name}`pointRes_kerCoeffIncl` already rewrites its left-hand side, into the kernel
of the base change of $`\hat{\varphi}`. -/
theorem pointRes_dualKerCoeffIncl (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff) :
    W₂.pointRes τ
        (explicitCoeff1 _ _ (ofIsogeny φ.dual).kerCoeffIncl continuous_of_discreteTopology c) =
      explicitCoeff1 _ _ (ofIsogeny (φ.baseChange L).dual).kerCoeffIncl
        continuous_of_discreteTopology (φ.dualKerRes τ c) := by
  rw [pointRes_kerCoeffIncl, explicitCoeff1_kerCoeffIncl_dualKerRes]

/-- *{lean}`φ.dualKerRes τ` and the restriction of $`\hat{\varphi}` have the same kernel.* The
kernels $`E_2(L^s)[\hat{\varphi}_L]` and $`E_2(L^s)[\widehat{\varphi_L}]` are the same subgroup of
$`E_2(L^s)`, and {lean}`φ.dualKerRes τ` is the restriction {name}`kerRes` {lean}`τ` of
$`\hat{\varphi}` followed by the isomorphism this equality induces on $`H^1`. So a class satisfies
the strict local condition of $`\hat{\varphi}` at {lean}`L` exactly when {lean}`φ.dualKerRes τ`
kills it. -/
theorem dualKerRes_eq_zero_iff {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ.dual).KerCoeff} :
    φ.dualKerRes τ c = 0 ↔ φ.dual.kerRes τ c = 0 := by
  have h := φ.ker_pointCoeffMap_dual_baseChange (L := L)
  -- The inclusion between the two equal kernels is a bijective coefficient map.
  let f : (ofIsogeny (φ.dual.baseChange L)).KerCoeff →+[AbsoluteGaloisGroup L]
      (ofIsogeny (φ.baseChange L).dual).KerCoeff :=
    { AddSubgroup.inclusion h.le with map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hf : Function.Bijective f :=
    ⟨AddSubgroup.inclusion_injective h.le, fun y ↦ ⟨⟨y, h.ge y.property⟩, rfl⟩⟩
  -- On coefficients, `dualKerCoeffBaseChange τ` is `kerCoeffBaseChange τ` of `φ̂` followed by `f`:
  -- both send `Q` to `pointCoeffBaseChange τ Q`.
  have hqf : (AddMonoidHom.id (ofIsogeny (φ.baseChange L).dual).KerCoeff).comp
      (φ.dualKerCoeffBaseChange τ) = f.toAddMonoidHom.comp (φ.dual.kerCoeffBaseChange τ) :=
    AddMonoidHom.ext fun Q ↦ Subtype.ext <|
      (φ.coe_dualKerCoeffBaseChange τ Q).trans (φ.dual.coe_kerCoeffBaseChange τ Q).symm
  have hT : φ.dualKerRes τ c =
      explicitCoeff1 _ _ f continuous_of_discreteTopology (φ.dual.kerRes τ c) := by
    refine (DFunLike.congr_fun (explicitCoeff1_id _ _) (φ.dualKerRes τ c)).symm.trans ?_
    rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1, kerRes_eq_explicitMap1,
      dualKerRes_eq_explicitMap1]
    -- On groups both sides pull back along `absoluteGaloisGroupMap τ` followed by the identity.
    -- The remaining arguments are the types and the continuity and equivariance proofs of the goal.
    exact explicitMap1_explicitMap1_of_comp_eq
      (φ := absoluteGaloisGroupMap τ) (f := φ.dualKerCoeffBaseChange τ)
      (ψ := ContinuousMonoidHom.id _) (q := AddMonoidHom.id _)
      (φ' := absoluteGaloisGroupMap τ) (f' := φ.dual.kerCoeffBaseChange τ)
      (ψ' := ContinuousMonoidHom.id _) (q' := f.toAddMonoidHom) (hφ := rfl) (hqf := hqf) (x := c) ..
  rw [hT]
  exact map_eq_zero_iff _ (explicitCoeff1_bijective _ _ hf).1

variable [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField]
  [DecidableEq K] [DecidableEq L]

/-- *Restriction carries Kummer classes to Kummer classes*: the restriction to {lean}`L` of the
Kummer class of $`P \in E_2(K)` is the Kummer class of the image of {lean}`P` in $`E_2(L)` under the
base change of {lean}`φ`. -/
theorem kerRes_kummerMap (P : W₂.toAffine.Point) :
    φ.kerRes τ (φ.kummerMap P) = (φ.baseChange L).kummerMap (W₂.toAffine.pointMap L P) := by
  obtain ⟨Q, hQ⟩ := φ.pointCoeffMap_ofIsogeny_surjective (W₂.basePointCoeff P)
  have hQ' : (ofIsogeny (φ.baseChange L)).pointCoeffMap (W₁.pointCoeffBaseChange τ Q) =
      (W₂⁄L).basePointCoeff (W₂.toAffine.pointMap L P) := by
    rw [pointCoeffMap_baseChange_pointCoeffBaseChange, hQ, pointCoeffBaseChange_basePointCoeff]
  rw [kummerMap_eq_H1pi hQ, kummerMap_eq_H1pi hQ', kerRes_eq_explicitMap1, H1pi,
    QuotientAddGroup.mk'_apply, explicitMap1_mk]
  congr 1
  refine Subtype.ext <| funext fun g ↦ Subtype.ext ?_
  rw [cocyclesMap1_apply, coe_kerCoeffBaseChange, Hom.coe_kummerCocycle, Hom.coe_kummerCocycle,
    _root_.map_sub, pointCoeffBaseChange_smul]

omit [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField] in
/-- *{name}`dualKerRes` carries Kummer classes to Kummer classes*: the restriction to {lean}`L` of
the Kummer class of $`P \in E_1(K)` under $`\hat{\varphi}` is the Kummer class of the image of
{lean}`P` in $`E_1(L)` under the dual of the base change of {lean}`φ`. -/
theorem dualKerRes_kummerMap
    [Algebra.IsSeparable φ.dual.fieldPullback.fieldRange W₂.toAffine.FunctionField]
    [Algebra.IsSeparable (φ.baseChange L).dual.fieldPullback.fieldRange
      (W₂⁄L).toAffine.FunctionField]
    (P : W₁.toAffine.Point) :
    φ.dualKerRes τ (φ.dual.kummerMap P) =
      (φ.baseChange L).dual.kummerMap (W₁.toAffine.pointMap L P) := by
  obtain ⟨Q, hQ⟩ := φ.dual.pointCoeffMap_ofIsogeny_surjective (W₁.basePointCoeff P)
  have hQ' : (ofIsogeny (φ.baseChange L).dual).pointCoeffMap (W₂.pointCoeffBaseChange τ Q) =
      (W₁⁄L).basePointCoeff (W₁.toAffine.pointMap L P) := by
    have h := φ.dual.pointCoeffMap_baseChange_pointCoeffBaseChange τ Q
    rwa [baseChange, dual_map φ (algebraMap K L), hQ, pointCoeffBaseChange_basePointCoeff] at h
  rw [kummerMap_eq_H1pi hQ, kummerMap_eq_H1pi hQ', dualKerRes_eq_explicitMap1, H1pi,
    QuotientAddGroup.mk'_apply, explicitMap1_mk]
  congr 1
  refine Subtype.ext <| funext fun g ↦ Subtype.ext ?_
  rw [cocyclesMap1_apply, coe_dualKerCoeffBaseChange, Hom.coe_kummerCocycle,
    Hom.coe_kummerCocycle, _root_.map_sub, pointCoeffBaseChange_smul]

end TauCeti.Isogeny
