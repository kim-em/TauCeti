/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Restriction
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Separability
import TauCeti.NumberTheory.LocalField.NatCastValuation
import scripts.DocRoles

set_option doc.verso true

/-!
# Unramified Galois cohomology and the unramified local condition of an isogeny

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a nonarchimedean local field
$`K`. The *unramified kernel cohomology*

```
φ.unramifiedKerCohomology = unramifiedH1 K (ofIsogeny φ).KerCoeff ≤ H¹(G_K, E₁[φ])
```

consists of the degree-one classes vanishing on the inertia subgroup $`I_K`. This is the isogeny
analogue of {name}`WeierstrassCurve.unramifiedTorsionCohomology` and
{name}`WeierstrassCurve.unramifiedOutsideTorsionCohomology` in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified`. Downstream, these
local identifications and order formulas feed finite-support ramification control for
$`\operatorname{Sel}_{\varphi}`
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Unramified`)
and local Tate duality comparisons between $`\operatorname{Sel}_{\varphi}` and
$`\operatorname{Sel}_{\hat{\varphi}}` (such as Cassels' isogeny-invariance formula for the
Birch–Swinnerton-Dyer quotient).

Since $`E_1(K^s)[\varphi]` is finite ({name}`TauCeti.Isogeny.finite_kerCoeff_ofIsogeny`), the
Frobenius order formula ({name}`TauCeti.natCard_unramifiedH1_eq_natCard_H0`) and the invariant
identification $`H^0(G_K, E_1[\varphi]) \simeq_{+} E_1(K)[\varphi]`
({name}`TauCeti.Isogeny.Hom.kerPointMapEquivInvariants`) give

```
#φ.unramifiedKerCohomology = #E₁(K)[φ]
```

for every isogeny $`\varphi`, with no separability, good-reduction, or residue-characteristic
assumption ({forward}`TauCeti.Isogeny.natCard_unramifiedKerCohomology_eq_natCard_ker`).

When the displayed source equation $`W_1` is integral over $`\mathcal{O}[K]` with unit discriminant
(an elliptic integral model) and $`\deg \varphi` is nonzero in $`\mathcal{k}[K]`, any point
$`Q \in E_1(K^s)` with $`\varphi(Q) = P \in E_2(K)` satisfies
$`\deg \varphi \cdot Q = \hat{\varphi}(P) \in E_1(K)`, so inertia fixes $`Q`
({forward}`TauCeti.Isogeny.smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff`). Thus the
local Kummer image is unramified
({forward}`TauCeti.Isogeny.range_kummerMap_le_unramifiedKerCohomology`).

Over any nonarchimedean local field $`K`, if both displayed equations $`W_1` and $`W_2` are integral
over $`\mathcal{O}[K]` with unit discriminant (elliptic integral models) and $`\deg \varphi \neq 0`
in the residue field $`\mathcal{k}[K]`, transporting along
$`K \simeq_{+*} K_{\operatorname{maximalPrime}(K)}` identifies the local Kummer-cokernel index
$`[E_2(K) : \varphi(E_1(K))]` with $`\# E_1(K)[\varphi]`, matching the order of
{forward}`TauCeti.Isogeny.unramifiedKerCohomology` for $`\varphi`. Hence the local Kummer condition
*coincides* with the unramified cohomology
({forward}`TauCeti.Isogeny.localKummerCondition_eq_unramifiedKerCohomology` and
{forward}`TauCeti.Isogeny.range_kummerMap_eq_unramifiedKerCohomology`).

## Main definitions

* {forward}`TauCeti.Isogeny.unramifiedKerCohomology`: the subgroup
  $`H^1_{\mathrm{ur}}(K, E_1[\varphi])`, i.e. {name}`TauCeti.unramifiedH1` applied to $`K` and
  $`E_1[\varphi]` of $`H^1(G_K, E_1[\varphi])`.
* {forward}`TauCeti.Isogeny.unramifiedOutsideKerCohomology`: the global subgroup of
  $`H^1(G_K, E_1[\varphi])` consisting of classes unramified at every prime $`v \notin S`.

## Main results

* {forward}`TauCeti.Isogeny.natCard_unramifiedKerCohomology_eq_natCard_ker`:
  $`\# H^1_{\mathrm{ur}}(K, E_1[\varphi]) = \# E_1(K)[\varphi]`.
* {forward}`TauCeti.Isogeny.range_kummerMap_le_unramifiedKerCohomology`: when the displayed source
  equation $`W_1` is integral over $`\mathcal{O}[K]` with unit discriminant and
  $`\deg \varphi \neq 0` in the residue field $`\mathcal{k}[K]`, every Kummer class is unramified.
* {forward}`TauCeti.Isogeny.localKummerCondition_eq_unramifiedKerCohomology`,
  {forward}`TauCeti.Isogeny.range_kummerMap_eq_unramifiedKerCohomology`: over a nonarchimedean local
  field $`K`, when both displayed equations $`W_1` and $`W_2` are integral over $`\mathcal{O}[K]`
  with unit discriminant and $`\deg \varphi \neq 0` in $`\mathcal{k}[K]`, the local Kummer image
  equals $`H^1_{\mathrm{ur}}(K, E_1[\varphi])`.

## References

* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Chapter I, Lemma 3.2 and §6.
* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press, 2000,
  I.5 and I.6.
* E. F. Schaefer, _Class groups and Selmer groups_, J. Number Theory 56 (1996), 79–114, §3.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VIII.1.5 and X.4.
-/

public noncomputable section

namespace TauCeti.Isogeny

open WeierstrassCurve TauCeti.ContCohomology _root_.ValuativeRel
open Hom (ofIsogeny)

section Local

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- *The unramified kernel cohomology $`H^1_{\mathrm{ur}}(K, E_1[\varphi])`*: the subgroup of
$`H^1(G_K, E_1[\varphi])` consisting of classes whose restriction to the inertia subgroup vanishes.
-/
def unramifiedKerCohomology :
    AddSubgroup (H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :=
  unramifiedH1 K (ofIsogeny φ).KerCoeff

/-- {name}`unramifiedKerCohomology` is {name}`TauCeti.unramifiedH1` on
{lean}`(ofIsogeny φ).KerCoeff`. -/
theorem unramifiedKerCohomology_eq_unramifiedH1 :
    φ.unramifiedKerCohomology = unramifiedH1 K (ofIsogeny φ).KerCoeff :=
  (rfl)

/-- A class in $`H^1(G_K, E_1[\varphi])` is unramified exactly when its restriction to inertia
vanishes. -/
@[simp]
theorem mem_unramifiedKerCohomology_iff
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.unramifiedKerCohomology ↔
      explicitRes1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff
        (separableClosureInertiaSubgroup K) c = 0 := by
  rw [unramifiedKerCohomology_eq_unramifiedH1, mem_unramifiedH1_iff]

/-- {lean}`φ.unramifiedKerCohomology` is finite, since {lean}`(ofIsogeny φ).KerCoeff` is finite. -/
instance finite_unramifiedKerCohomology : Finite φ.unramifiedKerCohomology := by
  rw [unramifiedKerCohomology_eq_unramifiedH1]
  infer_instance

/-- *The unramified cohomology of $`E_1[\varphi]` has the order of the rational kernel
$`E_1(K)[\varphi]`.* No separability, good-reduction, or residue-characteristic assumption is
needed. -/
theorem natCard_unramifiedKerCohomology_eq_natCard_ker [DecidableEq K] :
    Nat.card φ.unramifiedKerCohomology = Nat.card (ofIsogeny φ).pointMapHom.ker := by
  rw [unramifiedKerCohomology_eq_unramifiedH1]
  exact (natCard_unramifiedH1_eq_natCard_H0 K (ofIsogeny φ).KerCoeff).trans
    (Nat.card_congr (ofIsogeny φ).kerPointMapEquivInvariants.symm.toEquiv)

/-- Inclusion $`E_1[\varphi] \to E_1[\deg \varphi]` carries unramified classes to unramified
classes. -/
theorem explicitCoeff1_kerCoeffToTorsionCoeff_mem_unramifiedTorsionCohomology
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    (hc : c ∈ φ.unramifiedKerCohomology) :
    explicitCoeff1 _ _ φ.kerCoeffToTorsionCoeff continuous_of_discreteTopology c ∈
      W₁.unramifiedTorsionCohomology φ.degree := by
  rw [unramifiedTorsionCohomology_eq_unramifiedH1]
  rw [unramifiedKerCohomology_eq_unramifiedH1] at hc
  exact φ.kerCoeffToTorsionCoeff.explicitCoeff1_mem_unramifiedH1 continuous_of_discreteTopology hc

/-- Projection $`E_1[\deg \varphi] \to E_2[\hat{\varphi}]` carries unramified classes to unramified
classes. -/
theorem explicitCoeff1_torsionCoeffToDualKerCoeff_mem_unramifiedKerCohomology
    {c : H1 (AbsoluteGaloisGroup K) (W₁.TorsionCoeff φ.degree)}
    (hc : c ∈ W₁.unramifiedTorsionCohomology φ.degree) :
    explicitCoeff1 _ _ φ.torsionCoeffToDualKerCoeff continuous_of_discreteTopology c ∈
      φ.dual.unramifiedKerCohomology := by
  rw [unramifiedKerCohomology_eq_unramifiedH1]
  rw [unramifiedTorsionCohomology_eq_unramifiedH1] at hc
  exact φ.torsionCoeffToDualKerCoeff.explicitCoeff1_mem_unramifiedH1
    continuous_of_discreteTopology hc

/-- *Unramified kernel classes restrict to unramified classes* along any valuative extension of
nonarchimedean local fields, with no reduction hypothesis on {lean}`W₁` or {lean}`W₂`. -/
theorem kerRes_mem_unramifiedKerCohomology {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff}
    (hc : c ∈ φ.unramifiedKerCohomology) :
    φ.kerRes τ c ∈ (φ.baseChange L).unramifiedKerCohomology := by
  rw [unramifiedKerCohomology_eq_unramifiedH1] at hc ⊢
  rw [kerRes_eq_explicitMap1]
  exact τ.explicitMap1_mem_unramifiedH1 (φ.kerCoeffBaseChange τ) continuous_of_discreteTopology
    (φ.kerCoeffBaseChange_smul τ) hc

end Local

/-! ### Integral source model with unit discriminant and degree prime to residue characteristic -/

section GoodReduction

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [IsIntegral 𝒪[K] W₁] [(integralModel 𝒪[K] W₁).IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

variable {φ} in
/-- *When the displayed source equation {lean}`W₁` is integral over $`\mathcal{O}[K]` with unit
discriminant and {lean}`(φ.degree : 𝓀[K]) ≠ 0`, inertia fixes every {lean}`φ`-preimage of a
{lean}`K`-rational point of {lean}`W₂`.* Indeed $`\hat{\varphi} \circ \varphi = [\deg \varphi]`
sends {lean}`Q` to the {lean}`K`-rational point $`\hat{\varphi}(P)`. -/
theorem smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : (ofIsogeny φ).pointCoeffMap Q = W₂.basePointCoeff P)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    absoluteGaloisGroupRestrictEquiv K σ • Q = Q := by
  cases Subsingleton.elim ‹DecidableEq K› (fun a b ↦ Classical.propDecidable (a = b))
  classical
  have hdegQ : φ.degree • Q = W₁.basePointCoeff ((ofIsogeny φ.dual).pointMap P) := by
    rw [← φ.pointCoeffMap_dual_pointCoeffMap Q, hQ, Hom.pointCoeffMap_basePointCoeff]
  exact W₁.smul_pointCoeff_eq_self_of_mem_inertiaSubgroup hdeg hdegQ hσ

/-- *When the displayed source equation {lean}`W₁` is integral over $`\mathcal{O}[K]` with unit
discriminant and {lean}`(φ.degree : 𝓀[K]) ≠ 0`, inertia acts trivially on $`E_1(K^s)[\varphi]`.* -/
theorem smul_kerCoeff_eq_self_of_mem_inertiaSubgroup (hdeg : (φ.degree : 𝓀[K]) ≠ 0)
    (Q : (ofIsogeny φ).KerCoeff) {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    absoluteGaloisGroupRestrictEquiv K σ • Q = Q := by
  classical
  have hQ : (ofIsogeny φ).pointCoeffMap (Q : W₁.PointCoeff) = W₂.basePointCoeff 0 := by
    rw [map_zero]
    exact Q.property
  exact Subtype.ext (smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff hdeg hQ hσ)

variable {φ} in
/-- The Kummer cocycle of a {lean}`φ`-preimage of a {lean}`K`-rational point vanishes on inertia
when the displayed source equation {lean}`W₁` is integral over $`\mathcal{O}[K]` with unit
discriminant and {lean}`(φ.degree : 𝓀[K]) ≠ 0`. -/
theorem kummerCocycle_eq_zero_of_mem_inertiaSubgroup [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) {P : W₂.toAffine.Point} {Q : W₁.PointCoeff}
    (hQ : (ofIsogeny φ).pointCoeffMap Q = W₂.basePointCoeff P)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    Hom.kummerCocycle hQ (absoluteGaloisGroupRestrictEquiv K σ) = 0 := by
  apply Subtype.ext
  rw [Hom.coe_kummerCocycle,
    smul_pointCoeff_eq_self_of_pointCoeffMap_eq_basePointCoeff hdeg hQ hσ, sub_self]
  rfl

/-- *When the displayed source equation {lean}`W₁` is integral over $`\mathcal{O}[K]` with unit
discriminant and {lean}`(φ.degree : 𝓀[K]) ≠ 0`, every Kummer class of {lean}`φ` is unramified.* -/
theorem kummerMap_mem_unramifiedKerCohomology [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) (P : W₂.toAffine.Point) :
    let := (φ.isSeparable_dual_and_self_iff.2
      (natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
    φ.kummerMap P ∈ φ.unramifiedKerCohomology := by
  intro _
  obtain ⟨Q, hQ⟩ := φ.pointCoeffMap_ofIsogeny_surjective (W₂.basePointCoeff P)
  rw [unramifiedKerCohomology_eq_unramifiedH1, kummerMap_eq_H1pi hQ,
    QuotientAddGroup.mk'_apply]
  exact mk_mem_unramifiedH1_of_forall_mem_inertiaSubgroup
    (f := ⟨Hom.kummerCocycle hQ, Hom.kummerCocycle_mem_Z1 hQ⟩)
    fun _ hσ ↦ kummerCocycle_eq_zero_of_mem_inertiaSubgroup hdeg hQ hσ

/-- *When the displayed source equation {lean}`W₁` is integral over $`\mathcal{O}[K]` with unit
discriminant and {lean}`(φ.degree : 𝓀[K]) ≠ 0`, the local Kummer image lies in the unramified
cohomology.* -/
theorem range_kummerMap_le_unramifiedKerCohomology [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    let := (φ.isSeparable_dual_and_self_iff.2
      (natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
    φ.kummerMap.range ≤ φ.unramifiedKerCohomology := by
  intro _
  rintro _ ⟨P, rfl⟩
  exact φ.kummerMap_mem_unramifiedKerCohomology hdeg P

/-- *When the displayed source equation {lean}`W₁` is integral over $`\mathcal{O}[K]` with unit
discriminant and {lean}`(φ.degree : 𝓀[K]) ≠ 0`, the kernel of
$`H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1)` is contained in $`H^1_{\mathrm{ur}}(K, E_1[\varphi])`.*
Unlike {name}`range_kummerMap_le_unramifiedKerCohomology`, this form needs no {lean}`DecidableEq K`.
-/
theorem localKummerCondition_le_unramifiedKerCohomology
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    φ.localKummerCondition ≤
      φ.unramifiedKerCohomology := by
  classical
  have := (φ.isSeparable_dual_and_self_iff.2
    (natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
  rw [← range_kummerMap]
  exact φ.range_kummerMap_le_unramifiedKerCohomology hdeg

end GoodReduction

/-! ### Equality with the local Kummer condition at integral models with unit discriminant -/

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  [IsIntegral 𝒪[K] W₁] [(integralModel 𝒪[K] W₁).IsElliptic]
  [IsIntegral 𝒪[K] W₂] [(integralModel 𝒪[K] W₂).IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

/-- Over any nonarchimedean local field {lean}`K`, if both displayed equations {lean}`W₁` and
{lean}`W₂` are integral over $`\mathcal{O}[K]` with unit discriminant (elliptic integral models) and
{lean}`(φ.degree : 𝓀[K]) ≠ 0`, then the local Selmer condition
$`\ker(H^1(G_K, E_1[\varphi]) \to H^1(G_K, E_1))` equals {lean}`φ.unramifiedKerCohomology`. -/
theorem localKummerCondition_eq_unramifiedKerCohomology
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    φ.localKummerCondition = φ.unramifiedKerCohomology := by
  classical
  have := (φ.isSeparable_dual_and_self_iff.2
    (natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
  refine AddSubgroup.eq_of_le_of_card_ge
    (φ.localKummerCondition_le_unramifiedKerCohomology hdeg) ?_
  rw [φ.natCard_unramifiedKerCohomology_eq_natCard_ker, ← range_kummerMap, natCard_range_kummerMap,
    Hom.index_range_eq_card_ker_of_isElliptic_integralModel_of_localField (ofIsogeny φ)
      (by rwa [Hom.degree_ofIsogeny])]

/-- Over any nonarchimedean local field {lean}`K`, if both displayed equations {lean}`W₁` and
{lean}`W₂` are integral over $`\mathcal{O}[K]` with unit discriminant (elliptic integral models) and
{lean}`(φ.degree : 𝓀[K]) ≠ 0`, then the image of the local Kummer map equals
{lean}`φ.unramifiedKerCohomology`. -/
theorem range_kummerMap_eq_unramifiedKerCohomology [DecidableEq K]
    (hdeg : (φ.degree : 𝓀[K]) ≠ 0) :
    let := (φ.isSeparable_dual_and_self_iff.2
      (natCast_ne_zero_of_residueField_natCast_ne_zero hdeg)).2
    φ.kummerMap.range = φ.unramifiedKerCohomology := by
  intro _
  rw [range_kummerMap]
  exact φ.localKummerCondition_eq_unramifiedKerCohomology hdeg

end LocalField

/-! ### Global classes unramified outside $`S` -/

section Global

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)
  (τ : ∀ v : HeightOneSpectrum R,
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- *The classes of $`H^1(G_K, E_1[\varphi])` unramified outside {lean}`S`*: those whose restriction
to $`K_v` along $`\tau v` is unramified for every height-one prime $`v \notin S`. Here
{lean}`hfinite` supplies finite residue fields $`R / v` (the quotient of $`R` by the ideal
{name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v`) at every height-one prime $`v \notin S`
(so the completions $`K_v` outside {lean}`S` are nonarchimedean local fields); no finiteness is
required at primes in {lean}`S`. -/
def unramifiedOutsideKerCohomology (S : Set (HeightOneSpectrum R))
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)) :
    AddSubgroup (H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :=
  ⨅ (v : HeightOneSpectrum R) (hv : v ∉ S),
    letI : Finite (R ⧸ v.asIdeal) := hfinite v hv
    ((φ.baseChange (v.adicCompletion K)).unramifiedKerCohomology).comap (φ.kerRes (τ v))

/-- {name}`unramifiedOutsideKerCohomology` is the infimum over $`v \notin S` of the pullbacks along
{name}`kerRes` of the local unramified kernel cohomology subgroups. -/
theorem unramifiedOutsideKerCohomology_def (S : Set (HeightOneSpectrum R))
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)) :
    φ.unramifiedOutsideKerCohomology τ S hfinite =
      ⨅ (v : HeightOneSpectrum R) (hv : v ∉ S),
        letI : Finite (R ⧸ v.asIdeal) := hfinite v hv
        ((φ.baseChange (v.adicCompletion K)).unramifiedKerCohomology).comap (φ.kerRes (τ v)) :=
  (rfl)

variable {φ τ} in
/-- A class in $`H^1(G_K, E_1[\varphi])` is unramified outside {lean}`S` iff its restriction to
every $`K_v` with $`v \notin S` lies in the subgroup {name}`TauCeti.Isogeny.unramifiedKerCohomology`
of the base change ({name}`TauCeti.Isogeny.baseChange`) of $`\varphi` to $`K_v`. -/
@[simp]
theorem mem_unramifiedOutsideKerCohomology_iff {S : Set (HeightOneSpectrum R)}
    {hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)}
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.unramifiedOutsideKerCohomology τ S hfinite ↔
      ∀ (v : HeightOneSpectrum R) (hv : v ∉ S),
        letI : Finite (R ⧸ v.asIdeal) := hfinite v hv
        φ.kerRes (τ v) c ∈ (φ.baseChange (v.adicCompletion K)).unramifiedKerCohomology := by
  simp only [unramifiedOutsideKerCohomology, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

/-- Enlarging the exceptional set {lean}`S` enlarges {name}`unramifiedOutsideKerCohomology`. -/
theorem unramifiedOutsideKerCohomology_mono {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T)
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)) :
    φ.unramifiedOutsideKerCohomology τ S hfinite ≤
      φ.unramifiedOutsideKerCohomology τ T (fun v hv ↦ hfinite v fun hvS ↦ hv (hST hvS)) :=
  fun _ hc ↦ mem_unramifiedOutsideKerCohomology_iff.2 fun v hv ↦
    mem_unramifiedOutsideKerCohomology_iff.1 hc v (fun hvS ↦ hv (hST hvS))

end Global

end TauCeti.Isogeny
