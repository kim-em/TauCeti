/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Maximal
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.IsometricAction
import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius elements and inertia density in $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / K)`

For a finite local-field extension $`K / \mathbb{Q}_p` embedded in {name}`PadicAlgCl` $`p` with
residue degree $`f = \operatorname{inertiaDegree}(\mathbb{Q}_p, K)`, lifting
{name}`TauCeti.maximalUnramifiedFrobenius` applied to $`K` and {name}`PadicAlgCl` $`p` yields a
Frobenius element $`g \in \operatorname{Gal}(\operatorname{PadicAlgCl}(p) / K)` for $`p^f` on
$`\mathcal{O}[\operatorname{PadicAlgCl}(p)]`
({forward}`TauCeti.PadicAlgCl.isFrob_liftNormal_maximalUnramifiedFrobenius`); here the residue field
of $`K` has $`p^f` elements ({forward}`TauCeti.natCard_residueField_eq_pow_inertiaDegree`).

We also record the norm characterization of Frobenius elements
({forward}`TauCeti.PadicAlgCl.isFrob_iff`), the shared root-of-unity criterion
({forward}`TauCeti.PadicAlgCl.isFrob_of_smul_rootOfUnity`), inertia membership for automorphisms
fixing $`K^{ur}`
({forward}`TauCeti.PadicAlgCl.mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one`),
and density of
$`\{\varphi^k i \mid k \in \mathbb{N},\ i \in \operatorname{fixingSubgroup}(K) \cap I\}` in
{name}`IntermediateField.fixingSubgroup` of $`K`
({forward}`IntermediateField.exists_isFrob_and_fixingSubgroup_subset_closure`).

## Provenance

{forward (full := IntermediateField.exists_isFrob_and_fixingSubgroup_subset_closure)}`exists_isFrob_and_fixingSubgroup_subset_closure`
and its supporting lemmas are adapted from the source's Frobenius density theorem in
[src/Lib/PadicHodge/Characters.lean][Characters] of {lit}`grh-lean` (https://github.com/lsernau/grh-lean
at commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

[Characters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Characters.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open ValuativeRel

namespace TauCeti

/-- The residue field of a finite local-field extension $`K / \mathbb{Q}_p` has cardinality
{lean}`p ^ inertiaDegree ℚ_[p] K`. -/
theorem natCard_residueField_eq_pow_inertiaDegree (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] :
    Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K := by
  rw [TauCeti.natCard_residueField ℚ_[p] K, _root_.Padic.natCard_residueField]

end TauCeti

namespace TauCeti.PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

/-- Every element of a group acting isometrically on {lean}`PadicAlgCl p` lies in the decomposition
group of $`\mathcal{O}[\operatorname{PadicAlgCl}(p)]`. -/
theorem mem_decompositionGroup {Γ : Type*} [Group Γ] [MulSemiringAction Γ (PadicAlgCl p)]
    [IsIsometricSMul Γ (PadicAlgCl p)] (σ : Γ) :
    σ ∈ (PadicAlgCl.integerValuationSubring p).decompositionGroup Γ := by
  rw [ValuationSubring.mem_decompositionGroup_iff]
  ext x
  simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    PadicAlgCl.mem_integerValuationSubring, IsIsometricSMul.norm_smul]

/-- An element {lean}`σ` of a group acting isometrically on {lean}`PadicAlgCl p` is a
{lean}`q`-Frobenius element for $`\mathcal{O}[\operatorname{PadicAlgCl}(p)]` if and only if
$`\|\sigma \cdot x - x^q\| < 1` whenever $`\|x\| \le 1`. -/
theorem isFrob_iff {Γ : Type*} [Group Γ] [MulSemiringAction Γ (PadicAlgCl p)]
    [IsIsometricSMul Γ (PadicAlgCl p)] {q : ℕ} {σ : Γ} :
    (PadicAlgCl.integerValuationSubring p).IsFrob Γ q σ ↔
      ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖σ • x - x ^ q‖ < 1 := by
  simp only [ValuationSubring.isFrob_iff, mem_decompositionGroup, true_and,
    PadicAlgCl.mem_integerValuationSubring, PadicAlgCl.mem_nonunits_integerValuationSubring]

/-- An isometric ring automorphism $`\sigma \in \Gamma` of {lean}`PadicAlgCl p` that acts as
$`\zeta \mapsto \zeta^q` on every root of unity $`\zeta` of order dividing $`(p^f)^m - 1` (for some
$`f \ne 0`) is a Frobenius element for {lean}`q` on $`\mathcal{O}[\operatorname{PadicAlgCl}(p)]`.
Taking $`q = 1` gives inertia. -/
theorem isFrob_of_smul_rootOfUnity {Γ : Type*} [Group Γ] [MulSemiringAction Γ (PadicAlgCl p)]
    [IsIsometricSMul Γ (PadicAlgCl p)] {f q : ℕ} (hf : f ≠ 0) (hq : q ≠ 0) {σ : Γ}
    (hζ : ∀ (m : ℕ) (ζ : PadicAlgCl p), m ≠ 0 → ζ ^ ((p ^ f) ^ m - 1) = 1 →
      σ • ζ = ζ ^ q) :
    (PadicAlgCl.integerValuationSubring p).IsFrob Γ q σ := by
  refine ValuationSubring.IsFrob.intro (A := PadicAlgCl.integerValuationSubring p) (Γ := Γ)
    (mem_decompositionGroup σ) fun x hx ↦ ?_
  have hx_le : ‖x‖ ≤ 1 := PadicAlgCl.mem_integerValuationSubring.mp hx
  rw [PadicAlgCl.mem_nonunits_integerValuationSubring]
  by_cases hx_lt : ‖x‖ < 1
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (by simpa only [IsIsometricSMul.norm_smul] using hx_lt) ?_)
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx_lt hq
  · obtain ⟨m, ζ, hm, hζ_one, hζ_norm, hsub_lt⟩ :=
      exists_rootOfUnity_norm_sub_lt_one hf (hx_le.antisymm (not_lt.mp hx_lt))
    have h1 : ‖σ • x - σ • ζ‖ < 1 := by
      rw [← smul_sub, IsIsometricSMul.norm_smul]
      exact hsub_lt
    have h2 : ‖ζ ^ q - x ^ q‖ < 1 :=
      (TauCeti.norm_pow_sub_pow_le_norm_sub hζ_norm.le hx_le q).trans_lt (by rwa [norm_sub_rev])
    have htri : σ • x - x ^ q = (σ • x - σ • ζ) + (ζ ^ q - x ^ q) := by
      rw [hζ m ζ hm hζ_one]; ring
    rw [htri]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- Lifting {lean}`maximalUnramifiedFrobenius K (PadicAlgCl p)` to {lean}`Gal(PadicAlgCl p / K)`
yields a Frobenius element for {lean}`p ^ inertiaDegree ℚ_[p] K` on
$`\mathcal{O}[\operatorname{PadicAlgCl}(p)]`. -/
theorem isFrob_liftNormal_maximalUnramifiedFrobenius :
    (PadicAlgCl.integerValuationSubring p).IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ inertiaDegree ℚ_[p] K)
      ((maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)) := by
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K :=
    natCard_residueField_eq_pow_inertiaDegree p K
  refine isFrob_of_smul_rootOfUnity (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
    (pow_ne_zero _ hp.out.ne_zero) fun m ζ hm hζ ↦ ?_
  rw [← hq]
  exact liftNormal_maximalUnramifiedFrobenius_smul_of_pow_eq_one hm (by rwa [hq])

/-- An element of {lean}`Gal(PadicAlgCl p / K)` that fixes
{lean}`maximalUnramifiedExtension K (PadicAlgCl p)` pointwise lies in the inertia group of
$`\mathcal{O}[\operatorname{PadicAlgCl}(p)]`. -/
theorem mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one
    {σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p}
    (hσ : AlgEquiv.restrictNormalHom (maximalUnramifiedExtension K (PadicAlgCl p)) σ = 1) :
    σ ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) := by
  rw [ValuationSubring.mem_inertiaGroup_iff]
  have hq : Nat.card 𝓀[K] = p ^ inertiaDegree ℚ_[p] K :=
    natCard_residueField_eq_pow_inertiaDegree p K
  refine isFrob_of_smul_rootOfUnity (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne' one_ne_zero
    fun m ζ hm hζ ↦ ?_
  have hζ_mem : ζ ∈ maximalUnramifiedExtension K (PadicAlgCl p) :=
    mem_maximalUnramifiedExtension_of_pow_natCard_pow_sub_one_eq_one hm (by rwa [hq])
  have hσζ : σ ζ = ζ := by
    simpa [hσ] using (AlgEquiv.restrictNormalHom_apply
      (maximalUnramifiedExtension K (PadicAlgCl p)) σ ⟨ζ, hζ_mem⟩).symm
  simpa [AlgEquiv.smul_def] using hσζ

end LocalField

/-- For a finite extension $`K / \mathbb{Q}_p` inside {lean}`PadicAlgCl p`, there is a Frobenius
element $`\varphi \in \operatorname{fixingSubgroup}(K)` for $`p^f`, for some $`f \ne 0`, such that
{lean}`K.fixingSubgroup` is contained in the closure of
$`\{\varphi^k i \mid k \in \mathbb{N},\ i \in \operatorname{fixingSubgroup}(K) \cap I\}`. -/
theorem _root_.IntermediateField.exists_isFrob_and_fixingSubgroup_subset_closure
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    ∃ (f : ℕ) (φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      f ≠ 0 ∧ φ ∈ K.fixingSubgroup ∧
      (PadicAlgCl.integerValuationSubring p).IsFrob
        (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ f) φ ∧
      (K.fixingSubgroup : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) ⊆
        closure {g | ∃ (k : ℕ) (i : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
          i ∈ K.fixingSubgroup ∧
          i ∈ (PadicAlgCl.integerValuationSubring p).inertiaGroup
            (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) ∧
          g = φ ^ k * i} := by
  let _ := algebraicExtensionValuativeRel ℚ_[p] K
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have _ := algebraicExtension_valuativeExtension ℚ_[p] K
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have _ : IsGalois K (PadicAlgCl p) := ⟨⟩
  set Kur := maximalUnramifiedExtension K (PadicAlgCl p)
  set φK : PadicAlgCl p ≃ₐ[K] PadicAlgCl p :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).liftNormal (PadicAlgCl p)
  set φ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p := φK.restrictScalars ℚ_[p]
  set π : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (Kur ≃ₐ[K] Kur) := AlgEquiv.restrictNormalHom Kur
  have hπφ : π φK = maximalUnramifiedFrobenius K (PadicAlgCl p) :=
    (maximalUnramifiedFrobenius K (PadicAlgCl p)).restrict_liftNormal (PadicAlgCl p)
  refine ⟨inertiaDegree ℚ_[p] K, φ, (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne',
    K.restrictScalars_mem_fixingSubgroup φK,
    isFrob_liftNormal_maximalUnramifiedFrobenius.restrictScalars, fun g hg ↦ ?_⟩
  -- Pull density of `ℕ`-powers of Frobenius back along the open restriction `π`.
  have hclos_ur : π (K.fixingSubgroupEquiv ⟨g, hg⟩) ∈
      closure (Set.range (π φK ^ · : ℕ → Kur ≃ₐ[K] Kur)) := by
    rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe,
      hπφ, topologicalClosure_zpowers_maximalUnramifiedFrobenius]
    exact Subgroup.mem_top _
  have hclos_K : K.fixingSubgroupEquiv ⟨g, hg⟩ ∈
      closure (π ⁻¹' Set.range (π φK ^ · : ℕ → Kur ≃ₐ[K] Kur)) :=
    (TauCeti.isOpenMap_restrictNormalHom Kur).preimage_closure_subset_closure_preimage hclos_ur
  -- Push the closure inclusion forward along `restrictScalarsHom ℚ_[p]`.
  have hclos_img : g ∈ closure ((AlgEquiv.restrictScalarsHom ℚ_[p]) ''
      (π ⁻¹' Set.range (π φK ^ · : ℕ → Kur ≃ₐ[K] Kur))) :=
    image_closure_subset_closure_image
      (AlgEquiv.continuous_restrictScalarsHom ℚ_[p] K (PadicAlgCl p))
      ⟨K.fixingSubgroupEquiv ⟨g, hg⟩, hclos_K, K.restrictScalars_fixingSubgroupEquiv ⟨g, hg⟩⟩
  refine closure_mono ?_ hclos_img
  rintro _ ⟨x, ⟨k, hk⟩, rfl⟩
  refine ⟨k, ((φK ^ k)⁻¹ * x).restrictScalars ℚ_[p],
    K.restrictScalars_mem_fixingSubgroup _, ?_, ?_⟩
  · rw [ValuationSubring.mem_inertiaGroup_iff]
    refine ((ValuationSubring.mem_inertiaGroup_iff _ _).mp
      (mem_inertiaGroup_of_restrictNormalHom_maximalUnramifiedExtension_eq_one ?_)).restrictScalars
    simp [π, Kur, map_mul, map_inv, map_pow, ← hk]
  · calc (AlgEquiv.restrictScalarsHom ℚ_[p]) x
        = (AlgEquiv.restrictScalarsHom ℚ_[p]) (φK ^ k * ((φK ^ k)⁻¹ * x)) := by
            rw [mul_inv_cancel_left]
      _ = φ ^ k * ((φK ^ k)⁻¹ * x).restrictScalars ℚ_[p] := by
            rw [map_mul, map_pow, AlgEquiv.restrictScalarsHom_apply,
              AlgEquiv.restrictScalarsHom_apply]

end TauCeti.PadicAlgCl
