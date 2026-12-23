/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.LocalField
import TauCeti.Data.Nat.Cast.IsUnit

set_option doc.verso true

/-!
# Unramified Kummer classes at integral elliptic models

For a Weierstrass curve over a nonarchimedean local field $`K`, the unramified subgroup of
$`H^1(K, E[m])` is the kernel of restriction to inertia ({name}`TauCeti.unramifiedH1`). The
coefficient module uses the separable closure, so inertia is transported from the algebraic closure
through {name}`TauCeti.absoluteGaloisGroupRestrictEquiv`. When $`W` is elliptic and $`m \ne 0`, this
unramified subgroup is finite of order $`\#E(K)[m]`.

When the chosen equation $`W` is integral over $`\mathcal{O}[K]` with an elliptic integral model
(unit discriminant), if $`m` is prime to the residue characteristic, every Kummer class is
unramified. Indeed inertia fixes every $`m`-division point of a rational point, so the cocycle
$`\sigma \mapsto \sigma Q - Q` vanishes on inertia. Over any nonarchimedean local field $`K` where
$`(m : \mathcal{k}[K]) \ne 0` and the chosen equation $`W` is integral over $`\mathcal{O}[K]` with
unit discriminant, comparing orders with $`[E(K) : m E(K)] = \#E(K)[m]` upgrades this inclusion to
equality: the kernel of $`H^1(G_K, E[m]) \to H^1(G_K, E)` equals
$`\operatorname{unramifiedTorsionCohomology}(W, m)`, and hence the range of
{name}`WeierstrassCurve.kummerMap` (applied to $`W`, $`m` and the unit proof hm) equals
{forward}`WeierstrassCurve.unramifiedTorsionCohomology` of $`W` and $`m`.

Consequently a Selmer class restricts to an unramified class at each nonarchimedean local
field in its defining family where the base-changed equation is integral with unit discriminant and
$`m` is a residue unit.
Unramifiedness is also stable under restriction to any extension of nonarchimedean local fields,
since the inertia subgroup of the larger field maps into that of the smaller one. This carries the
local conditions at the places of a number field to the places of a finite extension, such as the
$`m`-division field, as the proof of the finiteness of Selmer groups requires (Silverman X.4.2).

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VII.4.1, VIII.1.5 and
  X.4.
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, Proposition 3.8.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) (m : ℕ)

/-- The unramified classes in $`H^1(K, E[m])`: the kernel of restriction to inertia, transported
to the automorphisms of the separable closure used by {lean}`W.TorsionCoeff m`. -/
def unramifiedTorsionCohomology : AddSubgroup (H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :=
  unramifiedH1 K (W.TorsionCoeff m)

/-- {name}`unramifiedTorsionCohomology` is {name}`TauCeti.unramifiedH1` on {lean}`W.TorsionCoeff m`.
-/
theorem unramifiedTorsionCohomology_eq_unramifiedH1 :
    W.unramifiedTorsionCohomology m = unramifiedH1 K (W.TorsionCoeff m) :=
  (rfl)

/-- A class is unramified exactly when its restriction to inertia is zero. -/
@[simp]
theorem mem_unramifiedTorsionCohomology_iff
    {c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)} :
    c ∈ W.unramifiedTorsionCohomology m ↔
      explicitRes1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)
        (separableClosureInertiaSubgroup K) c = 0 := by
  rw [unramifiedTorsionCohomology_eq_unramifiedH1, mem_unramifiedH1_iff]

/-- For an elliptic curve and $`m \ne 0`, {name}`unramifiedTorsionCohomology` is finite. -/
instance finite_unramifiedTorsionCohomology [W.IsElliptic] [NeZero m] :
    Finite (W.unramifiedTorsionCohomology m) := by
  rw [unramifiedTorsionCohomology_eq_unramifiedH1]
  infer_instance

/-- *Order of unramified {lean}`m`-torsion cohomology*:
$`\#H^1_{\mathrm{ur}}(G_K, E[m]) = \#E(K)[m]` for $`m \ne 0`. -/
theorem natCard_unramifiedTorsionCohomology [DecidableEq K] [W.IsElliptic] [NeZero m] :
    Nat.card (W.unramifiedTorsionCohomology m) =
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point m) := by
  rw [unramifiedTorsionCohomology_eq_unramifiedH1,
    natCard_unramifiedH1_eq_natCard_H0]
  exact Nat.card_congr (W.baseTorsionEquivInvariants m).symm.toEquiv

/-- *Unramified classes restrict to unramified classes.* For an extension $`L/K` of nonarchimedean
local fields and a {lean}`K`-embedding $`\tau : K^s \to L^s` of separable closures, restriction
$`H^1(K, E[m]) \to H^1(L, E[m])` along {lean}`τ` sends unramified classes to unramified classes,
because the inertia subgroup of {lean}`L` maps into that of {lean}`K`. No reduction hypothesis on
{lean}`W` is needed. -/
theorem torsionRes_mem_unramifiedTorsionCohomology {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (τ : SeparableClosure K →ₐ[K] SeparableClosure L)
    {c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)}
    (hc : c ∈ W.unramifiedTorsionCohomology m) :
    W.torsionRes τ m c ∈ (W⁄L).unramifiedTorsionCohomology m := by
  rw [unramifiedTorsionCohomology_eq_unramifiedH1] at hc ⊢
  rw [torsionRes_eq_explicitMap1]
  exact τ.explicitMap1_mem_unramifiedH1 (W.torsionCoeffBaseChange τ m)
    continuous_of_discreteTopology (W.torsionCoeffBaseChange_smul τ m) hc

variable [IsIntegral 𝒪[K] W] [(integralModel 𝒪[K] W).IsElliptic]

local instance : W.IsElliptic := by
  rw [← baseChange_integralModel_eq 𝒪[K] W]
  infer_instance

variable {W m} in
/-- When {lean}`W` is integral over $`\mathcal{O}[K]` with unit discriminant (an elliptic integral
model), inertia fixes an {lean}`m`-division point of a {lean}`K`-rational point when {lean}`m` is
prime to the residue characteristic. The action here is on the discrete coefficient module over the
separable closure. -/
theorem smul_pointCoeff_eq_self_of_mem_inertiaSubgroup [DecidableEq K]
    (hm : (m : 𝓀[K]) ≠ 0) {P : W.toAffine.Point} {Q : W.PointCoeff}
    (hQ : m • Q = W.basePointCoeff P) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) : absoluteGaloisGroupRestrictEquiv K σ • Q = Q := by
  let := Classical.decEq (AlgebraicClosure K)
  let i : SeparableClosure K →ₐ[K] AlgebraicClosure K :=
    (separableClosure K (AlgebraicClosure K)).val
  have hfix : Affine.Point.map σ.toAlgHom
      (m • Affine.Point.map i (W.pointCoeffEquiv.symm Q)) =
        m • Affine.Point.map i (W.pointCoeffEquiv.symm Q) := by
    rw [← map_nsmul, ← map_nsmul, hQ]
    rw [Affine.Point.map_map_separableClosure_val, ← pointCoeffEquiv_symm_smul,
      smul_basePointCoeff]
  have h := Affine.Point.map_eq_self_of_mem_inertiaSubgroup_algebraicClosure hm hσ hfix
  apply W.pointCoeffEquiv.symm.injective
  rw [pointCoeffEquiv_symm_smul]
  apply Affine.Point.map_injective i
  rw [← Affine.Point.map_map_separableClosure_val]
  exact h

variable {W m} in
/-- When {lean}`W` is integral over $`\mathcal{O}[K]` with unit discriminant (an elliptic integral
model), the Kummer cocycle of a division point of a rational point vanishes on inertia when its
multiplier is prime to the residue characteristic. -/
theorem kummerCocycle_eq_zero_of_mem_inertiaSubgroup [DecidableEq K]
    (hm : (m : 𝓀[K]) ≠ 0) {P : W.toAffine.Point} {Q : W.PointCoeff}
    (hQ : m • Q = W.basePointCoeff P) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) :
    kummerCocycle hQ (absoluteGaloisGroupRestrictEquiv K σ) = 0 := by
  apply Subtype.ext
  rw [coe_kummerCocycle, smul_pointCoeff_eq_self_of_mem_inertiaSubgroup hm hQ hσ, sub_self]
  rfl

/-- When {lean}`W` is integral over $`\mathcal{O}[K]` with unit discriminant (an elliptic integral
model), the Kummer class of a rational point is unramified when the multiplier is prime to the
residue characteristic. -/
theorem kummerMap_mem_unramifiedTorsionCohomology [DecidableEq K]
    (hmres : (m : 𝓀[K]) ≠ 0) (P : W.toAffine.Point) :
    W.kummerMap m (natCast_ne_zero_of_residueField_natCast_ne_zero hmres).isUnit P ∈
      W.unramifiedTorsionCohomology m := by
  generalize_proofs
  rename_i hm
  obtain ⟨Q, hQ⟩ := (W.kummerShortExact m hm).proj_surjective (W.basePointCoeff P)
  rw [kummerShortExact_proj, nsmulAddMonoidHom_apply] at hQ
  rw [unramifiedTorsionCohomology_eq_unramifiedH1, kummerMap_eq_H1pi hm hQ,
    QuotientAddGroup.mk'_apply]
  exact mk_mem_unramifiedH1_of_forall_mem_inertiaSubgroup
    (f := ⟨kummerCocycle hQ, kummerCocycle_mem_Z1 hQ⟩)
    fun _ hσ ↦ kummerCocycle_eq_zero_of_mem_inertiaSubgroup hmres hQ hσ

/-- When {lean}`W` is integral over $`\mathcal{O}[K]` with unit discriminant (an elliptic integral
model) and {lean}`m` is prime to the residue characteristic, the local Kummer condition is contained
in the unramified local condition. -/
private theorem range_kummerMap_le_unramifiedTorsionCohomology [DecidableEq K]
    (hmres : (m : 𝓀[K]) ≠ 0) :
    (W.kummerMap m (natCast_ne_zero_of_residueField_natCast_ne_zero hmres).isUnit).range ≤
      W.unramifiedTorsionCohomology m := by
  rintro c ⟨P, rfl⟩
  exact W.kummerMap_mem_unramifiedTorsionCohomology m hmres P

/-- When {lean}`W` is integral over $`\mathcal{O}[K]` with unit discriminant (an elliptic integral
model) and {lean}`m` is prime to the residue characteristic, the kernel of
$`H^1(G_K, E[m]) \to H^1(G_K, E)` is contained in {lean}`W.unramifiedTorsionCohomology m`. Unlike
{name}`range_kummerMap_le_unramifiedTorsionCohomology`, this form needs no {lean}`DecidableEq K`. -/
private theorem ker_explicitCoeff1_torsionCoeffIncl_le_unramifiedTorsionCohomology
    (hmres : (m : 𝓀[K]) ≠ 0) :
    (explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) (W.torsionCoeffIncl m)
      continuous_of_discreteTopology).ker ≤ W.unramifiedTorsionCohomology m := by
  classical
  rw [← W.range_kummerMap m (natCast_ne_zero_of_residueField_natCast_ne_zero hmres).isUnit]
  exact W.range_kummerMap_le_unramifiedTorsionCohomology m hmres

/-- *When {lean}`W` is integral over $`\mathcal{O}[K]` with unit discriminant and {lean}`m` is
nonzero in the residue field, the local Selmer condition equals unramified cohomology* (Milne, _ADT_
I, Proposition 3.8): over a nonarchimedean local field {lean}`K`, if {lean}`W` is integral over
$`\mathcal{O}[K]` with unit discriminant (an elliptic integral model) and
$`(m : \mathcal{k}[K]) \ne 0`, then $`\ker(H^1(G_K, E[m]) \to H^1(G_K, E))` equals
{lean}`W.unramifiedTorsionCohomology m`. Needs no {lean}`DecidableEq K`.
-/
theorem ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology
    (hmres : (m : 𝓀[K]) ≠ 0) :
    (explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) (W.torsionCoeffIncl m)
      continuous_of_discreteTopology).ker = W.unramifiedTorsionCohomology m := by
  classical
  have hmU : IsUnit (m : K) := (natCast_ne_zero_of_residueField_natCast_ne_zero hmres).isUnit
  have : NeZero m := hmU.neZero_natCast
  -- Compare orders: `#(im δ_m) = [E(K) : m E(K)] = #E(K)[m] = #H¹_ur(K, E[m])`.
  have hcard : Nat.card (W.unramifiedTorsionCohomology m) ≤
      Nat.card ((explicitCoeff1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)
        (W.torsionCoeffIncl m) continuous_of_discreteTopology).ker) := by
    rw [W.natCard_unramifiedTorsionCohomology m, ← W.range_kummerMap m hmU,
      ← AddSubgroup.index_ker, W.ker_kummerMap m hmU,
      W.index_range_nsmul_eq_natCard_torsionBy_of_localField hmres]
    exact le_rfl
  exact AddSubgroup.eq_of_le_of_card_ge
    (W.ker_explicitCoeff1_torsionCoeffIncl_le_unramifiedTorsionCohomology m hmres) hcard

/-- *When {lean}`W` is integral over $`\mathcal{O}[K]` with unit discriminant and {lean}`m` is
nonzero in the residue field, the local Kummer image equals unramified cohomology* over any
nonarchimedean local field {lean}`K`: if {lean}`W` is integral over $`\mathcal{O}[K]` with unit
discriminant (an elliptic integral model) and $`(m : \mathcal{k}[K]) \ne 0`, then
$`\operatorname{range}(\operatorname{kummerMap}(W, m)) = \operatorname{unramifiedTorsionCohomology}(W, m)`.
-/
theorem range_kummerMap_eq_unramifiedTorsionCohomology [DecidableEq K]
    (hmres : (m : 𝓀[K]) ≠ 0) :
    (W.kummerMap m (natCast_ne_zero_of_residueField_natCast_ne_zero hmres).isUnit).range =
      W.unramifiedTorsionCohomology m := by
  rw [W.range_kummerMap m (natCast_ne_zero_of_residueField_natCast_ne_zero hmres).isUnit]
  exact W.ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology m hmres

end WeierstrassCurve

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology ValuativeRel

variable {K : Type*} [Field K] (W : WeierstrassCurve K)
  {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i)) (i : ι)
  [ValuativeRel (L i)] [TopologicalSpace (L i)] [IsNonarchimedeanLocalField (L i)]
  [IsIntegral 𝒪[L i] (W⁄(L i))] [(integralModel 𝒪[L i] (W⁄(L i))).IsElliptic]

/-- *Local Selmer condition equals unramified cohomology*: at any nonarchimedean local field
{lean}`L i` in the defining family where the base-changed equation {lean}`W⁄(L i)` is integral over
{lean}`𝒪[L i]` with unit discriminant (an elliptic integral model) and {lean}`(m : 𝓀[L i]) ≠ 0`, the
local condition of {lean}`W.selmerStructure τ m` at {lean}`i` equals
{lean}`(W⁄(L i)).unramifiedTorsionCohomology m`. No valuation or integral-model assumption is made
at indices $`j \ne i`. -/
theorem localCondition_selmerStructure_eq_unramifiedTorsionCohomology {m : ℕ}
    (hmres : (m : 𝓀[L i]) ≠ 0) :
    (W.selmerStructure τ m).localCondition i = (W⁄(L i)).unramifiedTorsionCohomology m := by
  rw [selmerStructure_localCondition]
  exact (W⁄(L i)).ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology m hmres

/-- A Selmer class is unramified at each nonarchimedean local field in its defining family
where the base-changed equation is integral with unit discriminant and the multiplier is prime to
the residue characteristic. No good-reduction assumption is made at the other fields in the
family. -/
theorem torsionRes_mem_unramifiedTorsionCohomology_of_mem_selmerGroup {m : ℕ}
    (hmres : (m : 𝓀[L i]) ≠ 0)
    {c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)} (hc : c ∈ W.selmerGroup τ m) :
    W.torsionRes (τ i) m c ∈ (W⁄(L i)).unramifiedTorsionCohomology m := by
  refine ((W⁄(L i)).ker_explicitCoeff1_torsionCoeffIncl_eq_unramifiedTorsionCohomology
    m hmres).le ?_
  rw [AddMonoidHom.mem_ker, ← pointRes_torsionCoeffIncl]
  exact (W.mem_shafarevichTateGroup_iff τ).mp ((W.mem_selmerGroup_iff τ m).mp hc) i

/-! ### Classes unramified outside $`S` -/

section Dedekind

open IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
  (τ : ∀ v : HeightOneSpectrum R,
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
  (S : Set (HeightOneSpectrum R)) (m : ℕ)

/-- *The classes of $`H^1(G_K, E[m])` unramified outside {lean}`S`*: those whose restriction to the
completion $`K_v` along $`\tau v`, for every prime $`v \notin S`, is unramified, that is, vanishes
on the inertia subgroup of $`K_v`. Here every height-one prime $`v \notin S` is required by
{lean}`hfinite` to have finite residue field the quotient of $`R` by
{name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v` (so $`K_v` is a nonarchimedean local
field); no finiteness is required at primes in {lean}`S`. -/
def unramifiedOutsideTorsionCohomology (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)) :
    AddSubgroup (H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :=
  ⨅ (v : HeightOneSpectrum R) (hv : v ∉ S),
    letI : Finite (R ⧸ v.asIdeal) := hfinite v hv
    ((W⁄(v.adicCompletion K)).unramifiedTorsionCohomology m).comap (W.torsionRes (τ v) m)

/-- {name}`unramifiedOutsideTorsionCohomology` is the infimum over $`v \notin S` of the pullbacks
along {name}`torsionRes` of the local unramified torsion cohomology subgroups. -/
theorem unramifiedOutsideTorsionCohomology_def (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)) :
    W.unramifiedOutsideTorsionCohomology τ S m hfinite =
      ⨅ (v : HeightOneSpectrum R) (hv : v ∉ S),
        letI : Finite (R ⧸ v.asIdeal) := hfinite v hv
        ((W⁄(v.adicCompletion K)).unramifiedTorsionCohomology m).comap (W.torsionRes (τ v) m) :=
  (rfl)

variable {W τ S m}

/-- A class is unramified outside {lean}`S` exactly when its restriction to every $`K_v` with
$`v \notin S` is unramified. -/
@[simp]
theorem mem_unramifiedOutsideTorsionCohomology_iff
    {hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)}
    {c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)} :
    c ∈ W.unramifiedOutsideTorsionCohomology τ S m hfinite ↔
      ∀ (v : HeightOneSpectrum R) (hv : v ∉ S),
        letI : Finite (R ⧸ v.asIdeal) := hfinite v hv
        W.torsionRes (τ v) m c ∈ (W⁄(v.adicCompletion K)).unramifiedTorsionCohomology m := by
  simp only [unramifiedOutsideTorsionCohomology, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

/-- Enlarging the exceptional set {lean}`S` enlarges {name}`unramifiedOutsideTorsionCohomology`. -/
theorem unramifiedOutsideTorsionCohomology_mono {T : Set (HeightOneSpectrum R)} (hST : S ⊆ T)
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal)) :
    W.unramifiedOutsideTorsionCohomology τ S m hfinite ≤
      W.unramifiedOutsideTorsionCohomology τ T m (fun v hv ↦ hfinite v fun hvS ↦ hv (hST hvS)) :=
  fun _ hc ↦ mem_unramifiedOutsideTorsionCohomology_iff.2 fun v hv ↦
    mem_unramifiedOutsideTorsionCohomology_iff.1 hc v (fun hvS ↦ hv (hST hvS))

/-- *Selmer classes are unramified outside {lean}`S` under the local hypotheses below.* If every
height-one prime $`v \notin S` has finite residue field the quotient of $`R` by
{name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` of $`v` (no finiteness is required at primes in
{lean}`S`), the base-changed equation $`W/K_v` is integral over $`\mathcal{O}[K_v]` with an elliptic
integral model at every prime $`v \notin S`, and no prime outside {lean}`S` divides {lean}`m`, then
every class of the {lean}`m`-Selmer group relative to the completions $`K_v` is unramified outside
{lean}`S`. -/
theorem selmerGroup_le_unramifiedOutsideTorsionCohomology
    (hfinite : ∀ v ∉ S, Finite (R ⧸ v.asIdeal))
    (hgood : ∀ v ∉ S, ∃ _ : IsIntegral 𝒪[v.adicCompletion K] (W⁄(v.adicCompletion K)),
      (integralModel 𝒪[v.adicCompletion K] (W⁄(v.adicCompletion K))).IsElliptic)
    (hS : ∀ v ∉ S, (m : R) ∉ v.asIdeal) :
    W.selmerGroup τ m ≤ W.unramifiedOutsideTorsionCohomology τ S m hfinite := by
  intro c hc
  rw [mem_unramifiedOutsideTorsionCohomology_iff]
  intro v hv
  have : Finite (R ⧸ v.asIdeal) := hfinite v hv
  obtain ⟨_, _⟩ := hgood v hv
  exact W.torsionRes_mem_unramifiedTorsionCohomology_of_mem_selmerGroup τ v
    (v.natCast_residueField_adicCompletion_eq_zero_iff.not.mpr (hS v hv)) hc

end Dedekind

end WeierstrassCurve
