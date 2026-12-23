/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Unramified
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import TauCeti.NumberTheory.NumberField.GaloisCohomology.FiniteRamification
import scripts.DocRoles

set_option doc.verso true

/-!
# Unramified local conditions of the $`\varphi`-Selmer structure

Let $`\varphi : W_1 \to W_2` be an isogeny of elliptic curves over a field $`K`, and fix a family
$`(L(i))` of field extensions of $`K` with embeddings $`\tau(i)`, a $`K`-algebra map from $`K^s` to
$`L(i)^s` of separable closures. This file connects the local conditions of
$`\operatorname{selmerStructure}(\varphi, \tau)` and the global Selmer group
{name}`TauCeti.Isogeny.selmerGroup` of φ and τ
({module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Basic`) to the
unramified kernel cohomology {name}`TauCeti.Isogeny.unramifiedKerCohomology` and
{name}`TauCeti.Isogeny.unramifiedOutsideKerCohomology`
({module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Unramified`).

Downstream, these results supply two essential global inputs for Selmer-group arithmetic:

* *Finite-support ramification control*: over a Dedekind domain $`R` with finite residue fields and
  an isogeny with $`\deg \varphi \ne 0` in $`K`, every $`\varphi`-Selmer class is unramified outside
  a finite set of primes containing those where the displayed base-changed source equation
  $`W_1/K_v` fails to be integral over $`\mathcal{O}[K_v]` with unit discriminant or where
  $`v \mid \deg \varphi`, reducing finiteness and Poitou–Tate exact sequences for
  $`\operatorname{Sel}_\varphi` to a finite set $`S` of places.
* *Almost-everywhere coincidence with the unramified condition*: over a Dedekind domain $`R` with
  finite residue fields and an isogeny with $`\deg \varphi \ne 0` in $`K`, for all but finitely many
  height-one primes $`v`, both displayed base-changed equations $`W_1/K_v` and $`W_2/K_v` are
  integral over $`\mathcal{O}[K_v]` with unit discriminant and $`\deg \varphi \notin v`, so the
  local condition of $`\operatorname{selmerStructure}(\varphi, \tau)` equals the group
  {name}`TauCeti.Isogeny.unramifiedKerCohomology` of the base change of $`\varphi` to $`K_v`, which
  is needed for local Tate duality comparisons between $`\operatorname{Sel}_\varphi` and
  $`\operatorname{Sel}_{\hat\varphi}` (such as Cassels' isogeny-invariance formula for the
  Birch–Swinnerton-Dyer quotient).

The statements and organization adapt the $`[m]`-torsion and local-Selmer analogues:

* {name}`WeierstrassCurve.unramifiedTorsionCohomology`,
  {name}`WeierstrassCurve.torsionRes_mem_unramifiedTorsionCohomology_of_mem_selmerGroup`, and
  {name}`WeierstrassCurve.unramifiedOutsideTorsionCohomology`
  ({module}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Unramified`);
* {name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FiniteRamification")}`TauCeti.exists_finset_torsionRes_mem_unramifiedTorsionCohomology`
  ({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FiniteRamification`);
* {name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Local")}`TauCeti.Isogeny.eventually_natCard_localCondition_selmerStructure_eq`
  ({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Isogeny.Local`).

## Main results

* {forward}`TauCeti.Isogeny.localCondition_selmerStructure_le_unramifiedKerCohomology`,
  {forward}`TauCeti.Isogeny.kerRes_mem_unramifiedKerCohomology_of_mem_selmerGroup`: for an arbitrary
  localization family $`\tau`, at any nonarchimedean local field $`L(i)` where the displayed
  base-changed source equation $`W_1/L(i)` is integral over $`\mathcal{O}[L i]` with unit
  discriminant (an elliptic integral model) and $`\deg \varphi \ne 0` in $`\mathcal{k}[L i]`, the
  local condition of $`\operatorname{selmerStructure}(\varphi, \tau)` lies in the group
  {name}`TauCeti.Isogeny.unramifiedKerCohomology` of the base change of $`\varphi` to $`L(i)` and
  every $`\varphi`-Selmer class restricts into it.
* {forward}`TauCeti.Isogeny.localCondition_selmerStructure_eq_unramifiedKerCohomology`: for an
  arbitrary localization family $`\tau`, at any nonarchimedean local field $`L(i)` where both
  displayed base-changed equations $`W_1/L(i)` and $`W_2/L(i)` are integral over $`\mathcal{O}[L i]`
  with unit discriminant (elliptic integral models) and $`\deg \varphi \ne 0` in
  $`\mathcal{k}[L(i)]`, the local condition of $`\operatorname{selmerStructure}(\varphi, \tau)` at
  $`i` equals the group {name}`TauCeti.Isogeny.unramifiedKerCohomology` of the base change of
  $`\varphi` to $`L(i)`.
* {forward}`TauCeti.Isogeny.selmerGroup_le_unramifiedOutsideKerCohomology`,
  {forward}`TauCeti.Isogeny.exists_finset_selmerGroup_le_unramifiedOutsideKerCohomology`: over a
  Dedekind domain $`R` whose height-one primes outside $`S` have finite residue fields, every
  $`\varphi`-Selmer class is unramified outside $`S` whenever the displayed base-changed source
  equation $`W_1/K_v` is integral over $`\mathcal{O}[K_v]` with unit discriminant and
  $`\deg \varphi \notin v` for all $`v \notin S`; when all residue fields are finite and
  $`\deg \varphi \ne 0` in $`K`, any prescribed finite set $`S` can be enlarged to a finite set
  $`T \supseteq S` satisfying these hypotheses outside $`T`.
* {forward (full := TauCeti.Isogeny.mem_selmerGroup_iff_mem_unramifiedOutsideKerCohomology_and_forall_kerRes_mem_localCondition)}`mem_selmerGroup_iff_mem_unramifiedOutsideKerCohomology_and_forall_kerRes_mem_localCondition`
  (in {name}`TauCeti.Isogeny`): over a Dedekind domain $`R` whose height-one primes outside $`S`
  have finite residue fields, if both displayed base-changed equations $`W_1/K_v` and $`W_2/K_v` are
  integral over $`\mathcal{O}[K_v]` with unit discriminant (elliptic integral models) and
  $`\deg \varphi \notin v` for all $`v \notin S`, then $`\operatorname{Sel}_\varphi` consists
  precisely of the classes unramified outside $`S` that satisfy the local condition at each
  $`v \in S`.
* {forward}`TauCeti.Isogeny.eventually_localCondition_selmerStructure_eq_unramifiedKerCohomology`:
  over a Dedekind domain with finite residue fields, whenever $`\deg \varphi \ne 0` in $`K`, the
  local condition of $`\operatorname{selmerStructure}(\varphi, \tau)` equals the group
  {name}`TauCeti.Isogeny.unramifiedKerCohomology` of the base change of $`\varphi` to $`K_v` for all
  but finitely many height-one primes $`v`.
* {forward}`TauCeti.Isogeny.eventually_kerRes_mem_localKummerCondition`: over a number field, every
  global kernel cohomology class satisfies the local Kummer condition at almost every place.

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

/-! ### Arbitrary localization families -/

section ArbitraryFamily

variable {K : Type*} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  {ι : Type*} {L : ι → Type*} [∀ j, Field (L j)] [∀ j, Algebra K (L j)]
  (φ : Isogeny W₁.toAffine W₂.toAffine)
  (τ : ∀ j, SeparableClosure K →ₐ[K] SeparableClosure (L j)) (i : ι)
  [ValuativeRel (L i)] [TopologicalSpace (L i)] [IsNonarchimedeanLocalField (L i)]
  [IsIntegral 𝒪[L i] (W₁⁄(L i))] [(integralModel 𝒪[L i] (W₁⁄(L i))).IsElliptic]

/-- For an arbitrary localization family {lean}`τ`, at any nonarchimedean local field {lean}`L i`
where the displayed base-changed source equation {lean}`W₁⁄(L i)` is integral over {lean}`𝒪[L i]`
with unit discriminant (an elliptic integral model) and $`\deg \varphi` is nonzero in
{lean}`𝓀[L i]`, the local condition of {lean}`φ.selmerStructure τ` at {lean}`i` is contained in
{lean}`(φ.baseChange (L i)).unramifiedKerCohomology`. No valuation or integral-model assumption is
made at indices $`j \ne i`. -/
theorem localCondition_selmerStructure_le_unramifiedKerCohomology
    (hdeg : (φ.degree : 𝓀[L i]) ≠ 0) :
    (φ.selmerStructure τ).localCondition i ≤ (φ.baseChange (L i)).unramifiedKerCohomology := by
  rw [selmerStructure_localCondition]
  have hd : (φ.baseChange (L i)).degree = φ.degree := degree_map φ _
  exact (φ.baseChange (L i)).localKummerCondition_le_unramifiedKerCohomology
    (by rwa [hd])

/-- For an arbitrary localization family {lean}`τ`, every {lean}`φ`-Selmer class restricts into the
unramified kernel cohomology at any nonarchimedean local field {lean}`L i` where the displayed
base-changed source equation {lean}`W₁⁄(L i)` is integral over {lean}`𝒪[L i]` with unit discriminant
(an elliptic integral model) and $`\deg \varphi` is nonzero in {lean}`𝓀[L i]`. No valuation or
integral-model assumption is made at indices $`j \ne i`. -/
theorem kerRes_mem_unramifiedKerCohomology_of_mem_selmerGroup
    (hdeg : (φ.degree : 𝓀[L i]) ≠ 0)
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} (hc : c ∈ φ.selmerGroup τ) :
    φ.kerRes (τ i) c ∈ (φ.baseChange (L i)).unramifiedKerCohomology :=
  φ.localCondition_selmerStructure_le_unramifiedKerCohomology τ i hdeg
    (by
      simpa only [selmerStructure_localCondition] using
        (φ.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).1 hc i)

/-- For an arbitrary localization family {lean}`τ`, at any nonarchimedean local field {lean}`L i`
where both displayed base-changed equations {lean}`W₁⁄(L i)` and {lean}`W₂⁄(L i)` are integral over
{lean}`𝒪[L i]` with unit discriminant (elliptic integral models) and
{lean}`(φ.degree : 𝓀[L i]) ≠ 0`, the local condition of {lean}`φ.selmerStructure τ` at {lean}`i`
equals {lean}`(φ.baseChange (L i)).unramifiedKerCohomology`. No valuation or integral-model
assumption is made at indices $`j \ne i`. -/
theorem localCondition_selmerStructure_eq_unramifiedKerCohomology
    [IsIntegral 𝒪[L i] (W₂⁄(L i))] [(integralModel 𝒪[L i] (W₂⁄(L i))).IsElliptic]
    (hdeg : (φ.degree : 𝓀[L i]) ≠ 0) :
    (φ.selmerStructure τ).localCondition i = (φ.baseChange (L i)).unramifiedKerCohomology := by
  have hd : (φ.baseChange (L i)).degree = φ.degree := degree_map φ _
  rw [selmerStructure_localCondition]
  exact (φ.baseChange (L i)).localKummerCondition_eq_unramifiedKerCohomology (by rwa [hd])

end ArbitraryFamily

/-! ### Dedekind completions -/

section DedekindOutsideS

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)
  (τ : ∀ v : HeightOneSpectrum R,
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- *{lean}`φ`-Selmer classes are unramified outside {lean}`S`* when at every height-one prime
$`v \notin S`, the residue field the quotient of {lean}`R` by the ideal of $`v` is finite, the
displayed base-changed source equation $`W_1/K_v` is integral over $`\mathcal{O}[K_v]` with unit
discriminant (an elliptic integral model), and $`\deg \varphi \notin v`. -/
theorem selmerGroup_le_unramifiedOutsideKerCohomology {S : Set (HeightOneSpectrum R)}
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal))
    (hgood : ∀ v ∉ S, ∃ _ : IsIntegral 𝒪[v.adicCompletion K] (W₁⁄(v.adicCompletion K)),
      (integralModel 𝒪[v.adicCompletion K] (W₁⁄(v.adicCompletion K))).IsElliptic)
    (hS : ∀ v ∉ S, (φ.degree : R) ∉ v.asIdeal) :
    φ.selmerGroup τ ≤ φ.unramifiedOutsideKerCohomology τ S hfinite := by
  intro c hc
  rw [mem_unramifiedOutsideKerCohomology_iff]
  intro v hv
  have : Finite (R ⧸ v.asIdeal) := hfinite v hv
  obtain ⟨_, _⟩ := hgood v hv
  exact φ.kerRes_mem_unramifiedKerCohomology_of_mem_selmerGroup τ v
    (v.natCast_residueField_adicCompletion_eq_zero_iff.not.mpr (hS v hv)) hc

/-- *Presentation of $`\operatorname{Sel}_\varphi` relative to an exceptional set {lean}`S` over a
Dedekind domain whose height-one primes outside {lean}`S` have finite residue fields.* If both
displayed base-changed equations $`W_1/K_v` and $`W_2/K_v` are integral over $`\mathcal{O}[K_v]`
with elliptic integral models (unit discriminant) for every $`v \notin S` and no prime outside
{lean}`S` divides $`\deg \varphi`, then a class in $`H^1(G_K, E_1[\varphi])` belongs to
$`\operatorname{Sel}_\varphi` (relative to all height-one completions) if and only if it is
unramified outside {lean}`S` and satisfies the local condition at the primes in {lean}`S`. When
{lean}`S` is finite, this reduces $`\operatorname{Sel}_\varphi` to finitely many local conditions
outside the unramified locus. -/
theorem mem_selmerGroup_iff_mem_unramifiedOutsideKerCohomology_and_forall_kerRes_mem_localCondition
    {S : Set (HeightOneSpectrum R)}
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal))
    (hgood₁ : ∀ v ∉ S, ∃ _ : IsIntegral 𝒪[v.adicCompletion K] (W₁⁄(v.adicCompletion K)),
      (integralModel 𝒪[v.adicCompletion K] (W₁⁄(v.adicCompletion K))).IsElliptic)
    (hgood₂ : ∀ v ∉ S, ∃ _ : IsIntegral 𝒪[v.adicCompletion K] (W₂⁄(v.adicCompletion K)),
      (integralModel 𝒪[v.adicCompletion K] (W₂⁄(v.adicCompletion K))).IsElliptic)
    (hS : ∀ v ∉ S, (φ.degree : R) ∉ v.asIdeal)
    {c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff} :
    c ∈ φ.selmerGroup τ ↔
      c ∈ φ.unramifiedOutsideKerCohomology τ S hfinite ∧
        ∀ v ∈ S, φ.kerRes (τ v) c ∈ (φ.selmerStructure τ).localCondition v := by
  refine ⟨fun hc ↦ ⟨φ.selmerGroup_le_unramifiedOutsideKerCohomology τ hfinite hgood₁ hS hc,
    fun v _ ↦ by
      simpa only [selmerStructure_localCondition] using
        (φ.mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition τ).1 hc v⟩, ?_⟩
  rintro ⟨hur, hloc⟩
  rw [mem_selmerGroup_iff_forall_kerRes_mem_localKummerCondition]
  intro v
  by_cases hv : v ∈ S
  · simpa only [selmerStructure_localCondition] using hloc v hv
  · have : Finite (R ⧸ v.asIdeal) := hfinite v hv
    obtain ⟨_, _⟩ := hgood₁ v hv
    obtain ⟨_, _⟩ := hgood₂ v hv
    rw [← φ.selmerStructure_localCondition τ v,
      φ.localCondition_selmerStructure_eq_unramifiedKerCohomology τ v
        (v.natCast_residueField_adicCompletion_eq_zero_iff.not.mpr (hS v hv))]
    exact mem_unramifiedOutsideKerCohomology_iff.mp hur v hv

end DedekindOutsideS

section DedekindGlobal

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)
  (τ : ∀ v : HeightOneSpectrum R,
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

variable (R) in
/-- *There is a finite set of primes containing {lean}`S` outside which every {lean}`φ`-Selmer class
is unramified*, whenever $`\deg \varphi` is nonzero in {lean}`K`. -/
theorem exists_finset_selmerGroup_le_unramifiedOutsideKerCohomology
    (hφ : (φ.degree : K) ≠ 0) (S : Finset (HeightOneSpectrum R)) :
    ∃ T : Finset (HeightOneSpectrum R), S ⊆ T ∧
      φ.selmerGroup τ ≤ φ.unramifiedOutsideKerCohomology τ T (fun _ _ ↦ inferInstance) := by
  obtain ⟨T, hST, hgood, hprime⟩ := exists_finset_isElliptic_integralModel_adicCompletion R W₁ hφ S
  exact ⟨T, hST, φ.selmerGroup_le_unramifiedOutsideKerCohomology τ _ hgood hprime⟩

variable (R) in
/-- *At all but finitely many places $`v`, the local condition of {lean}`φ.selmerStructure τ` equals
the unramified kernel cohomology the group {name}`TauCeti.Isogeny.unramifiedKerCohomology` of the
base change of $`\varphi` to $`K_v`*, whenever $`\deg \varphi` is nonzero in {lean}`K`. -/
theorem eventually_localCondition_selmerStructure_eq_unramifiedKerCohomology
    (hφ : (φ.degree : K) ≠ 0) :
    ∀ᶠ v in Filter.cofinite, (φ.selmerStructure τ).localCondition v =
      (φ.baseChange (v.adicCompletion K)).unramifiedKerCohomology := by
  obtain ⟨T, -, hT₁, hTdeg⟩ := exists_finset_isElliptic_integralModel_adicCompletion R W₁ hφ ∅
  filter_upwards [T.finite_toSet.eventually_cofinite_notMem,
    eventually_isElliptic_integralModel_adicCompletion R W₂] with v hv ⟨_, _⟩
  obtain ⟨_, _⟩ := hT₁ v hv
  exact φ.localCondition_selmerStructure_eq_unramifiedKerCohomology τ v
    (v.natCast_residueField_adicCompletion_eq_zero_iff.not.mpr (hTdeg v hv))

end DedekindGlobal

section NumberField

open IsDedekindDomain
open scoped _root_.NumberField

variable {K : Type*} [Field K] [NumberField K]
  {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
  (φ : Isogeny W₁.toAffine W₂.toAffine)

private theorem eventually_kerRes_mem_unramifiedKerCohomology
    (τf : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :
    ∀ᶠ v in Filter.cofinite,
      φ.kerRes (τf v) c ∈ (φ.baseChange (v.adicCompletion K)).unramifiedKerCohomology := by
  simpa only [unramifiedKerCohomology_eq_unramifiedH1, kerRes_eq_explicitMap1] using
    (eventually_explicitMap1_mem_unramifiedH1
      (M := (ofIsogeny φ).KerCoeff)
      (N := fun v ↦ (ofIsogeny (φ.baseChange (v.adicCompletion K))).KerCoeff)
      τf (fun v ↦ φ.kerCoeffBaseChange (τf v))
      (fun v ↦ φ.kerCoeffBaseChange_smul (τf v)) c)

private theorem eventually_kerRes_mem_localKummerCondition_at_finitePlaces
    (τf : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :
    ∀ᶠ v in Filter.cofinite,
      φ.kerRes (τf v) c ∈ (φ.baseChange (v.adicCompletion K)).localKummerCondition := by
  have hcond := φ.eventually_localCondition_selmerStructure_eq_unramifiedKerCohomology
    (_root_.NumberField.RingOfIntegers K) τf (Nat.cast_ne_zero.mpr φ.degree_ne_zero)
  filter_upwards [eventually_kerRes_mem_unramifiedKerCohomology φ τf c, hcond] with v hv hvc
  rwa [← selmerStructure_localCondition φ τf v, hvc]

/-- Every global kernel cohomology class satisfies the local Kummer condition at almost every
place of a number field. -/
theorem eventually_kerRes_mem_localKummerCondition
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    (c : H1 (AbsoluteGaloisGroup K) (ofIsogeny φ).KerCoeff) :
    ∀ᶠ v in Filter.cofinite,
      φ.kerRes (τ v) c ∈ (φ.baseChange v.Completion).localKummerCondition := by
  rw [Filter.eventually_cofinite]
  apply Set.finite_preimage_inl_and_inr.mp
  -- At `Sum.inl v`, `Place.Completion` and its instances reduce to `v.adicCompletion K`.
  exact ⟨Filter.eventually_cofinite.mp
    (eventually_kerRes_mem_localKummerCondition_at_finitePlaces φ (fun v ↦ τ (Sum.inl v)) c),
    Set.toFinite _⟩

end NumberField

end TauCeti.Isogeny
