/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.Topology.Algebra.GroupAction.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Profinite Galois groups

This file axiomatizes an abstract profinite group $`\Gamma` acting on a Galois field extension
$`\Omega / K` as its Galois group with open point stabilizers
({forward}`TauCeti.IsProfiniteGaloisGroup`), unifying $`\operatorname{Gal}(\Omega/K)`
({forward (full := TauCeti.IsProfiniteGaloisGroup.of_isGalois)}`IsProfiniteGaloisGroup.of_isGalois`)
and its closed subgroups $`H` acting over their fixed fields {name}`FixedPoints.intermediateField`
of $`H`
({forward (full := TauCeti.IsProfiniteGaloisGroup.of_isClosed)}`IsProfiniteGaloisGroup.of_isClosed`).

Every orbit map $`g \mapsto g \cdot x` of a group with separately continuous multiplication and open
stabilizer is locally constant. A map between such groups compatible with an injective map of the
underlying sets is continuous when the target group is compact and acts faithfully
({name}`TauCeti.continuous_of_smul_eq_smul_of_isOpen_stabilizer`). In particular, the canonical
action homomorphism from $`\Gamma` to $`\operatorname{Gal}(\Omega/K)` is a topological group
isomorphism
({forward (full := TauCeti.IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv)}`IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv`),
transferring the infinite Galois correspondence
({forward (full := TauCeti.IsProfiniteGaloisGroup.intermediateFieldEquivClosedSubgroup)}`IsProfiniteGaloisGroup.intermediateFieldEquivClosedSubgroup`).
It is compatible with the actions of $`\Gamma` and $`\operatorname{Gal}(\Omega/K)` on $`\Omega` and
on the units $`\Omega^x`
({forward (full := TauCeti.IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv_symm_smul)}`IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv_symm_smul`,
{forward (full := TauCeti.IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv_smul_units)}`IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv_smul_units`),
where $`\Gamma` acts on $`\Omega^x` through {name}`Units.mulDistribMulActionRight`, a local instance
in that lemma.

The restriction map along a field embedding is the unique continuous compatible homomorphism
({forward (full := TauCeti.IsProfiniteGaloisGroup.restrictHom)}`IsProfiniteGaloisGroup.restrictHom`).
For two profinite Galois groups acting on the same $`\Omega`, a compatible homomorphism is a closed
embedding ({name}`TauCeti.isClosedEmbedding_of_smul_eq_smul_of_isOpen_stabilizer`); its range is the
fixing subgroup of the larger base field $`L`, with index $`[L : K]`, and it is an open embedding
when $`L / K` is finite
({forward (full := TauCeti.IsProfiniteGaloisGroup.isOpenEmbedding_of_smul_eq_smul)}`IsProfiniteGaloisGroup.isOpenEmbedding_of_smul_eq_smul`).

## Main definitions and results

* {forward}`TauCeti.IsProfiniteGaloisGroup`: class stating that a profinite group $`\Gamma` acts on
  a Galois extension $`\Omega / K` as its Galois group with open stabilizers.
* {forward}`TauCeti.IsProfiniteGaloisGroup.of_isGalois`: $`\operatorname{Gal}(\Omega/K)` with its
  Krull topology satisfies
  {forward (full := TauCeti.IsProfiniteGaloisGroup)}`IsProfiniteGaloisGroup`.
* {forward}`TauCeti.IsProfiniteGaloisGroup.of_isClosed`: a closed subgroup $`H` of $`\Gamma`
  satisfies {forward (full := TauCeti.IsProfiniteGaloisGroup)}`IsProfiniteGaloisGroup` over its
  fixed field {name}`FixedPoints.intermediateField` of $`H`.
* {forward}`TauCeti.IsProfiniteGaloisGroup.continuous_toAlgAut`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.toAlgAut_surjective`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv`:
  the canonical map $`\Gamma \to \operatorname{Gal}(\Omega/K)` is a topological group isomorphism.
* {forward}`TauCeti.IsProfiniteGaloisGroup.continuousMulEquivAlgEquiv_smul_units`: $`\Gamma` and
  $`\operatorname{Gal}(\Omega/K)` act alike on $`\Omega^x` along the isomorphism
  $`\Gamma \simeq_{t*} \operatorname{Gal}(\Omega/K)` of topological groups.
* {forward}`TauCeti.IsProfiniteGaloisGroup.exists_apply_smul_eq_of_comp_algebraMap_eq`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.existsUnique_continuousMonoidHom_apply_smul_eq`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.restrictHom`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.apply_restrictHom_smul`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.eq_restrictHom`: the unique
  equivariant restriction map along a field embedding.
* {forward}`TauCeti.IsProfiniteGaloisGroup.range_eq_fixingSubgroup_of_smul_eq_smul`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.index_range_eq_finrank_of_smul_eq_smul`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.isOpenEmbedding_of_smul_eq_smul`: restriction to a
  smaller base field has range the fixing subgroup of index $`[L : K]`, and is an open embedding
  when $`L / K` is finite. Closedness follows from
  {name}`TauCeti.isClosedEmbedding_of_smul_eq_smul_of_isOpen_stabilizer`.
* {forward}`TauCeti.IsProfiniteGaloisGroup.fixedPoints_fixingSubgroup`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.fixingSubgroup_fixedPoints`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.isClosed_fixingSubgroup`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.isOpen_fixingSubgroup`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.isOpen_fixingSubgroup_iff`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.intermediateFieldEquivClosedSubgroup`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.finrank_fixedPoints`,
  {forward}`TauCeti.IsProfiniteGaloisGroup.finiteDimensional_fixedPoints`: the infinite Galois
  correspondence and degree-index equality for
  {forward (full := TauCeti.IsProfiniteGaloisGroup)}`IsProfiniteGaloisGroup`.

## Provenance

Adapted from the source's class IsProGalois in
[src/Lib/ClassField/Places/GaloisDefs.lean](https://github.com/lsernau/grh-lean/blob/72fead1/src/Lib/ClassField/Places/GaloisDefs.lean)
and the source's surjectivity lemma for toAlgAut, the source's lemma that ring homomorphisms
agreeing on the base field differ by a group element, the source's existence lemma for Galois
restriction, the source's lemma identifying the range of restriction with a fixing subgroup, the
source's lemma equating the index of the range of restriction with the degree, the source's
open-embedding lemma for Galois restriction, the source's lemma on the fixed field of a fixing
subgroup, the source's lemma on the fixing subgroup of a fixed field, the source's degree lemma for
fixed fields, and the source's finite-dimensionality lemma for fixed fields in
[src/Lib/ClassField/Places/ProfiniteGalois.lean](https://github.com/lsernau/grh-lean/blob/72fead1/src/Lib/ClassField/Places/ProfiniteGalois.lean)
of grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC).

## References

* J. Neukirch, _Algebraic Number Theory_, Springer, 1999, Chapter IV, §1.
* L. Ribes and P. Zalesskii, _Profinite Groups_, 2nd ed., Springer, 2010, §2.11.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Function MulSemiringAction InfiniteGalois Subgroup IntermediateField IsScalarTower Module
  MulAction Topology

namespace TauCeti

/-- A profinite group {lean}`Γ` acting on a Galois field extension $`\Omega / K` as its Galois
group, with open point stabilizers. -/
class IsProfiniteGaloisGroup (Γ K Ω : Type*) [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω]
    [Algebra K Ω] [MulSemiringAction Γ Ω] : Prop extends
    IsGaloisGroup Γ K Ω, IsGalois K Ω, IsTopologicalGroup Γ, CompactSpace Γ, T2Space Γ,
    TotallyDisconnectedSpace Γ where
  /-- The stabilizer of every element of {lean}`Ω` is open in {lean}`Γ`. -/
  isOpen_stabilizer (x : Ω) : IsOpen (stabilizer Γ x : Set Γ)

namespace IsProfiniteGaloisGroup

/-- The Galois group $`\operatorname{Gal}(\Omega/K)` with its Krull topology satisfies
{name}`IsProfiniteGaloisGroup`. -/
instance of_isGalois {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] :
    IsProfiniteGaloisGroup Gal(Ω/K) K Ω where
  isOpen_stabilizer := stabilizer_isOpen_of_isIntegral

section Basic

variable {Γ : Type*} (K : Type*) {Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω]
  [Algebra K Ω] [MulSemiringAction Γ Ω] [G : IsProfiniteGaloisGroup Γ K Ω]

/-- A closed subgroup of a profinite Galois group {lean}`Γ` satisfies {name}`IsProfiniteGaloisGroup`
over its fixed field. -/
instance of_isClosed (H : Subgroup Γ) [hH : IsClosed (H : Set Γ)] :
    IsProfiniteGaloisGroup H (FixedPoints.intermediateField (F := K) (E := Ω) H) Ω where
  isCompact_univ := (isCompact_iff_compactSpace.mp hH.isCompact).isCompact_univ
  isOpen_stabilizer x := by
    have h_eq : (stabilizer H x : Set H) = Subtype.val ⁻¹' (stabilizer Γ x : Set Γ) := by
      ext g
      simp only [SetLike.mem_coe, Set.mem_preimage, mem_stabilizer_iff, Subgroup.smul_def]
    rw [h_eq]
    exact (G.isOpen_stabilizer x).preimage continuous_subtypeVal

include G

variable (Γ Ω) in
/-- The canonical action homomorphism $`\Gamma \to \operatorname{Gal}(\Omega/K)` is continuous. -/
theorem continuous_toAlgAut : Continuous (toAlgAut Γ K Ω) :=
  continuous_of_smul_eq_smul_of_isOpen_stabilizer stabilizer_isOpen_of_isIntegral injective_id
    G.isOpen_stabilizer fun g x ↦ by simp [toAlgAut_apply, toAlgEquiv_apply]

variable (Γ Ω) in
/-- Every {lean}`K`-automorphism of {lean}`Ω` is given by an element of {lean}`Γ`. -/
theorem toAlgAut_surjective : Surjective (toAlgAut Γ K Ω) := by
  let S : ClosedSubgroup Gal(Ω/K) :=
    ⟨(toAlgAut Γ K Ω).range, (isCompact_range (continuous_toAlgAut Γ K Ω)).isClosed⟩
  refine fun σ ↦ (InfiniteGalois.fixingSubgroup_fixedField S).le fun ⟨x, hx⟩ ↦ ?_
  have h_fixed (g : Γ) : g • x = x :=
    (IntermediateField.mem_fixedField_iff _ _).mp hx (toAlgAut Γ K Ω g) ⟨g, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : K, algebraMap K Ω y = x := G.isInvariant.isInvariant x h_fixed
  exact σ.commutes y

variable (Γ Ω) in
/-- The canonical action homomorphism $`\Gamma \to \operatorname{Gal}(\Omega/K)` is a topological
group isomorphism. -/
noncomputable def continuousMulEquivAlgEquiv : Γ ≃ₜ* Gal(Ω/K) :=
  let e : Γ ≃* Gal(Ω/K) := MulEquiv.ofBijective (toAlgAut Γ K Ω)
    ⟨fun _ _ h ↦ G.faithful.eq_of_smul_eq_smul (DFunLike.ext_iff.mp h),
      toAlgAut_surjective Γ K Ω⟩
  have h_cont : Continuous e := continuous_toAlgAut Γ K Ω
  { e with
    continuous_toFun := h_cont
    continuous_invFun := (h_cont.homeoOfEquivCompactToT2 (f := e.toEquiv)).continuous_invFun }

/-- The underlying map of {name}`continuousMulEquivAlgEquiv` is {name}`toAlgAut`. -/
@[simp]
theorem continuousMulEquivAlgEquiv_apply (g : Γ) :
    continuousMulEquivAlgEquiv Γ K Ω g = toAlgAut Γ K Ω g :=
  MulEquiv.ofBijective_apply (toAlgAut Γ K Ω) _ g

/-- When {lean}`Γ` is finite, the underlying multiplicative equivalence of
{name}`continuousMulEquivAlgEquiv` agrees with {name}`IsGaloisGroup.mulEquivAlgEquiv`. -/
@[simp]
theorem continuousMulEquivAlgEquiv_toMulEquiv [Finite Γ] :
    (continuousMulEquivAlgEquiv Γ K Ω : Γ ≃* Gal(Ω/K)) = IsGaloisGroup.mulEquivAlgEquiv Γ K Ω := by
  ext g x
  exact (congrArg (fun f : Gal(Ω/K) ↦ f x) (continuousMulEquivAlgEquiv_apply K g)).trans
    (by simp [IsGaloisGroup.mulEquivAlgEquiv, toAlgAut_apply, toAlgEquiv_apply])

/-- The inverse of {name}`continuousMulEquivAlgEquiv` sends $`\sigma : \operatorname{Gal}(\Omega/K)`
to the element of {lean}`Γ` acting as {lean}`σ` on {lean}`Ω`. -/
@[simp]
theorem continuousMulEquivAlgEquiv_symm_smul (σ : Gal(Ω/K)) (x : Ω) :
    (continuousMulEquivAlgEquiv Γ K Ω).symm σ • x = σ x := by
  have h := congrArg (fun f : Gal(Ω/K) ↦ f x)
    ((continuousMulEquivAlgEquiv Γ K Ω).apply_symm_apply σ)
  simpa only [continuousMulEquivAlgEquiv_apply, toAlgAut_apply, toAlgEquiv_apply] using h

section Units

/- `Γ` acts on `Ωˣ` through Mathlib's `Units.mulDistribMulActionRight`, which is not a global
instance; it is a local instance here, of low priority so that `Gal(Ω/K)` keeps Mathlib's action
on `Ωˣ`. -/
attribute [local instance low] Units.mulDistribMulActionRight

/-- An element $`g : \Gamma` acts on the units $`\Omega^x` as its image in
$`\operatorname{Gal}(\Omega/K)` does. -/
theorem continuousMulEquivAlgEquiv_smul_units (g : Γ) (u : Ωˣ) :
    continuousMulEquivAlgEquiv Γ K Ω g • u = g • u := by
  refine Units.ext ?_
  simp only [AlgEquiv.smul_units_def, Units.coe_map, Units.coe_smul, MonoidHom.coe_ofClass,
    continuousMulEquivAlgEquiv_apply, MulSemiringAction.toAlgAut_apply,
    MulSemiringAction.toAlgEquiv_apply]

end Units

variable {K}

/-- Two ring homomorphisms {lean}`j`, {lean}`j' : Ω →+* Ω'` that agree on {lean}`K` differ by an
element of {lean}`Γ`. -/
theorem exists_apply_smul_eq_of_comp_algebraMap_eq {Ω' : Type*} [Field Ω'] (j j' : Ω →+* Ω')
    (h_agree : j.comp (algebraMap K Ω) = j'.comp (algebraMap K Ω)) :
    ∃ g : Γ, ∀ x : Ω, j (g • x) = j' x := by
  algebraize [j, j.comp (algebraMap K Ω)]
  obtain ⟨σ, hσ⟩ :=
    (Normal.algHomEquivAut K Ω' Ω).symm.surjective
      { toRingHom := j', commutes' := RingHom.ext_iff.mp h_agree.symm }
  obtain ⟨g, rfl⟩ := toAlgAut_surjective Γ K Ω σ
  exact ⟨g, fun x ↦ DFunLike.congr_fun hσ x⟩

/-- Given a profinite Galois group {lean}`Γ` of $`\Omega / K`, a group {lean}`Γ'` with separately
continuous multiplication acting on {lean}`Ω'`, and a ring homomorphism {lean}`j : Ω →+* Ω'` whose
image of {lean}`K` is fixed by {lean}`Γ'` and whose image points have open stabilizers in
{lean}`Γ'`, there is a unique continuous homomorphism $`\varphi` of type {lean}`Γ' →ₜ* Γ` with
$`j(\varphi(g) \cdot x) = g \cdot j(x)` for all $`g` and $`x`. -/
theorem existsUnique_continuousMonoidHom_apply_smul_eq
    {Γ' Ω' : Type*} [Group Γ'] [TopologicalSpace Γ']
    [SeparatelyContinuousMul Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')
    (h_open' : ∀ x : Ω, IsOpen (stabilizer Γ' (j x) : Set Γ'))
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x)) :
    ∃! φ : Γ' →ₜ* Γ, ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x := by
  have h_exists (g : Γ') : ∃ σ : Γ, ∀ x : Ω, j (σ • x) = g • j x :=
    exists_apply_smul_eq_of_comp_algebraMap_eq (K := K) j ((toRingHom Γ' Ω' g).comp j)
      (RingHom.ext (h_fix g)).symm
  choose f hf using h_exists
  have h_mul (g g' : Γ') : f (g * g') = f g * f g' :=
    G.faithful.eq_of_smul_eq_smul fun x ↦ j.injective (by simp [hf, mul_smul])
  have := G.faithful
  refine ⟨⟨MonoidHom.mk' f h_mul, continuous_of_smul_eq_smul_of_isOpen_stabilizer
    G.isOpen_stabilizer j.injective h_open' hf⟩, hf, fun ψ hψ ↦ ?_⟩
  exact DFunLike.ext' (FaithfulSMul.eq_of_smul_eq_smul_of_injective j.injective hψ hf)

variable (Γ) in
/-- The restriction homomorphism {lean}`Γ' →ₜ* Γ` along a ring homomorphism {lean}`j : Ω →+* Ω'`:
the unique continuous homomorphism with
$`j(\operatorname{restrictHom}(\Gamma, j, h_{open}', h_{fix}, g) \cdot x) = g \cdot j(x)` (see
{name}`existsUnique_continuousMonoidHom_apply_smul_eq`). -/
noncomputable def restrictHom {Γ' Ω' : Type*} [Group Γ'] [TopologicalSpace Γ']
    [SeparatelyContinuousMul Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')
    (h_open' : ∀ x : Ω, IsOpen (stabilizer Γ' (j x) : Set Γ'))
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x)) : Γ' →ₜ* Γ :=
  (existsUnique_continuousMonoidHom_apply_smul_eq (Γ := Γ) j h_open' h_fix).exists.choose

/-- The restriction homomorphism is compatible with {lean}`j`. -/
@[simp]
theorem apply_restrictHom_smul {Γ' Ω' : Type*} [Group Γ'] [TopologicalSpace Γ']
    [SeparatelyContinuousMul Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')
    (h_open' : ∀ x : Ω, IsOpen (stabilizer Γ' (j x) : Set Γ'))
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x))
    (g : Γ') (x : Ω) : j (restrictHom Γ j h_open' h_fix g • x) = g • j x :=
  (existsUnique_continuousMonoidHom_apply_smul_eq j h_open' h_fix).exists.choose_spec g x

/-- Every continuous homomorphism {lean}`Γ' →ₜ* Γ` compatible with {lean}`j` is the restriction
homomorphism. -/
theorem eq_restrictHom {Γ' Ω' : Type*} [Group Γ'] [TopologicalSpace Γ']
    [SeparatelyContinuousMul Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')
    (h_open' : ∀ x : Ω, IsOpen (stabilizer Γ' (j x) : Set Γ'))
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x))
    {ψ : Γ' →ₜ* Γ} (hψ : ∀ (g : Γ') (x : Ω), j (ψ g • x) = g • j x) :
    ψ = restrictHom Γ j h_open' h_fix :=
  (existsUnique_continuousMonoidHom_apply_smul_eq j h_open' h_fix).unique hψ
    (apply_restrictHom_smul j h_open' h_fix)

end Basic

/-! ### Restriction to a smaller base field -/

section Restrict

/-- The range of a compatible homomorphism {lean}`φ : Γ' →* Γ` from a profinite Galois group
{lean}`Γ'` of $`\Omega / L` into a group {lean}`Γ` acting faithfully on {lean}`Ω` is the subgroup of
{lean}`Γ` fixing {lean}`L` pointwise. -/
theorem range_eq_fixingSubgroup_of_smul_eq_smul {Γ Γ' L Ω : Type*} [Group Γ] [Group Γ']
    [TopologicalSpace Γ'] [Field L] [Field Ω] [Algebra L Ω] [MulSemiringAction Γ Ω]
    [FaithfulSMul Γ Ω] [MulSemiringAction Γ' Ω] [J : IsProfiniteGaloisGroup Γ' L Ω] (φ : Γ' →* Γ)
    (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    φ.range = fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by
  refine le_antisymm ?_ fun g hg ↦ ?_
  · rintro _ ⟨g', rfl⟩
    rw [mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    rw [hφ]
    exact smul_algebraMap g' y
  have h_agree_L (y : L) : algebraMap L Ω y = g • algebraMap L Ω y :=
    ((mem_fixingSubgroup_iff Γ).mp hg _ ⟨y, rfl⟩).symm
  obtain ⟨g', hg'⟩ : ∃ g' : Γ', ∀ x : Ω, g' • x = g • x :=
    exists_apply_smul_eq_of_comp_algebraMap_eq (Γ := Γ') (K := L) (RingHom.id Ω)
      (toRingHom Γ Ω g) (RingHom.ext h_agree_L)
  exact ⟨g', FaithfulSMul.eq_of_smul_eq_smul fun x ↦ (hφ g' x).trans (hg' x)⟩

/-- For a tower $`K \subseteq L \subseteq \Omega`, the range of a compatible homomorphism
{lean}`φ : Γ' →* Γ` has index $`[L : K]` in {lean}`Γ` (both sides are $`0` if $`[L : K]` is
infinite). -/
theorem index_range_eq_finrank_of_smul_eq_smul {Γ Γ' K L Ω : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group Γ'] [TopologicalSpace Γ'] [Field K] [Field L] [Field Ω] [Algebra K Ω] [Algebra L Ω]
    [Algebra K L] [IsScalarTower K L Ω] [MulSemiringAction Γ Ω] [MulSemiringAction Γ' Ω]
    [G : IsProfiniteGaloisGroup Γ K Ω] [IsProfiniteGaloisGroup Γ' L Ω] (φ : Γ' →* Γ)
    (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) : φ.range.index = finrank K L := by
  have := G.faithful
  rw [range_eq_fixingSubgroup_of_smul_eq_smul (L := L) φ hφ,
    ← comap_toAlgAut_fixingSubgroup_fieldRange (Γ := Γ) (K := K) (L := L) (Ω := Ω),
    index_comap_of_surjective _ (toAlgAut_surjective Γ K Ω)]
  rw [← finrank_eq_fixingSubgroup_index, (toAlgHom K L Ω).equivFieldRange.toLinearEquiv.finrank_eq]

variable {Γ Γ' : Type*} (K : Type*) {Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Group Γ']
  [TopologicalSpace Γ'] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  [G : IsProfiniteGaloisGroup Γ K Ω]

variable (L : Type*) [Field L] [Algebra L Ω] [MulSemiringAction Γ' Ω]
  [J : IsProfiniteGaloisGroup Γ' L Ω]

include G J in
/-- For a finite extension $`L / K` inside {lean}`Ω`, a compatible homomorphism {lean}`φ : Γ' →* Γ`
is an open embedding. -/
theorem isOpenEmbedding_of_smul_eq_smul [Algebra K L] [IsScalarTower K L Ω] [Module.Finite K L]
    (φ : Γ' →* Γ) (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) : IsOpenEmbedding φ := by
  have := J.faithful
  have := G.faithful
  have h_closedEmb := isClosedEmbedding_of_smul_eq_smul_of_isOpen_stabilizer G.isOpen_stabilizer
    J.isOpen_stabilizer φ hφ
  have : φ.range.FiniteIndex :=
    ⟨(index_range_eq_finrank_of_smul_eq_smul (K := K) (L := L) φ hφ).trans_ne finrank_pos.ne'⟩
  exact ⟨h_closedEmb.isEmbedding,
    isOpen_of_isClosed_of_finiteIndex φ.range h_closedEmb.isClosed_range⟩

end Restrict

/-! ### The infinite Galois correspondence -/

section GaloisCorrespondence

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [G : IsProfiniteGaloisGroup Γ K Ω]

include G

/-- Galois correspondence: the fixed field of the subgroup of {lean}`Γ` fixing an intermediate field
{lean}`L` of $`\Omega / K` pointwise is {lean}`L`. -/
@[simp]
theorem fixedPoints_fixingSubgroup (L : IntermediateField K Ω) :
    FixedPoints.intermediateField (F := K) (E := Ω) (fixingSubgroup Γ (L : Set Ω)) = L := by
  refine .trans (IntermediateField.ext fun x ↦ ?_) (InfiniteGalois.fixedField_fixingSubgroup L)
  simp [(toAlgAut_surjective Γ K Ω).forall, mem_fixingSubgroup_iff,
    IntermediateField.mem_fixedField_iff]

/-- Galois correspondence: the subgroup of {lean}`Γ` fixing the fixed field of a closed subgroup
{lean}`H` pointwise is {lean}`H`. -/
@[simp]
theorem fixingSubgroup_fixedPoints (H : Subgroup Γ) [IsClosed (H : Set Γ)] :
    fixingSubgroup Γ (FixedPoints.intermediateField (F := K) (E := Ω) H : Set Ω) = H := by
  have := G.faithful
  have := of_isClosed K (Ω := Ω) H
  have h_eq := range_eq_fixingSubgroup_of_smul_eq_smul (Ω := Ω)
    (L := FixedPoints.intermediateField (F := K) (E := Ω) H) H.subtype
    fun _ _ ↦ (Subgroup.smul_def _ _).symm
  have h_range : Set.range (algebraMap (FixedPoints.intermediateField (F := K) (E := Ω) H) Ω) =
      (FixedPoints.intermediateField (F := K) (E := Ω) H : Set Ω) :=
    Set.ext fun x ↦ by simp
  rwa [H.range_subtype, h_range, eq_comm] at h_eq

variable (K) in
/-- The subgroup of {lean}`Γ` fixing a subset of {lean}`Ω` pointwise is closed. This is a theorem
rather than an instance because {lean}`K` does not occur in its conclusion; use
{tactic}`have := isClosed_fixingSubgroup K S` to supply the {name}`IsClosed` argument of
{name}`of_isClosed` or {name}`fixingSubgroup_fixedPoints`. -/
theorem isClosed_fixingSubgroup (S : Set Ω) : IsClosed (fixingSubgroup Γ S : Set Γ) :=
  isClosed_fixingSubgroup_of_isClosed_stabilizer fun x _ ↦
    (stabilizer Γ x).isClosed_of_isOpen (G.isOpen_stabilizer x)

variable (Γ K Ω) in
/-- *Infinite Galois correspondence for {name}`IsProfiniteGaloisGroup`.* The order isomorphism
between intermediate fields of $`\Omega / K` and closed subgroups of {lean}`Γ` (with reverse
inclusion). -/
def intermediateFieldEquivClosedSubgroup : IntermediateField K Ω ≃o (ClosedSubgroup Γ)ᵒᵈ where
  toFun L := OrderDual.toDual ⟨fixingSubgroup Γ (L : Set Ω), isClosed_fixingSubgroup K _⟩
  invFun H := FixedPoints.intermediateField (F := K) (E := Ω) (OrderDual.ofDual H).toSubgroup
  left_inv L := fixedPoints_fixingSubgroup L
  right_inv H := by
    have : IsClosed ((OrderDual.ofDual H).toSubgroup : Set Γ) := (OrderDual.ofDual H).isClosed'
    exact OrderDual.ofDual.injective <| ClosedSubgroup.toSubgroup_injective <|
      fixingSubgroup_fixedPoints (K := K) (OrderDual.ofDual H).toSubgroup
  map_rel_iff' {L₁ L₂} := by
    -- Unfold the order dual and the closed-subgroup order to the subgroup order.
    change fixingSubgroup Γ (L₂ : Set Ω) ≤ fixingSubgroup Γ (L₁ : Set Ω) ↔ L₁ ≤ L₂
    refine ⟨fun h ↦ ?_, fun h ↦ fixingSubgroup_antitone Γ Ω h⟩
    rw [← fixedPoints_fixingSubgroup (Γ := Γ) L₁, ← fixedPoints_fixingSubgroup (Γ := Γ) L₂]
    intro x hx
    rw [FixedPoints.mem_intermediateField_iff] at hx ⊢
    exact MulAction.mem_fixedPoints.mp
      (fixedPoints_subgroup_antitone Γ Ω h (MulAction.mem_fixedPoints.mpr hx))

/-- The forward map of {name}`intermediateFieldEquivClosedSubgroup` sends {lean}`L` to its fixing
subgroup. This is not a simp lemma: simp instead rewrites the underlying subgroup
({forward}`toSubgroup_intermediateFieldEquivClosedSubgroup`) and membership
({forward}`mem_intermediateFieldEquivClosedSubgroup_iff`), since no simp lemma reduces membership in
a {name}`ClosedSubgroup` built with the anonymous constructor. -/
theorem intermediateFieldEquivClosedSubgroup_apply (L : IntermediateField K Ω) :
    intermediateFieldEquivClosedSubgroup Γ K Ω L =
      OrderDual.toDual ⟨fixingSubgroup Γ (L : Set Ω), isClosed_fixingSubgroup K _⟩ := (rfl)

/-- The underlying subgroup of the closed subgroup attached to {lean}`L` by
{name}`intermediateFieldEquivClosedSubgroup` is the fixing subgroup of {lean}`L`. -/
@[simp]
theorem toSubgroup_intermediateFieldEquivClosedSubgroup (L : IntermediateField K Ω) :
    (OrderDual.ofDual (intermediateFieldEquivClosedSubgroup Γ K Ω L)).toSubgroup =
      fixingSubgroup Γ (L : Set Ω) := (rfl)

/-- Membership in the closed subgroup attached to {lean}`L` by
{name}`intermediateFieldEquivClosedSubgroup` is membership in the fixing subgroup of {lean}`L`. -/
@[simp]
theorem mem_intermediateFieldEquivClosedSubgroup_iff (L : IntermediateField K Ω) (g : Γ) :
    g ∈ OrderDual.ofDual (intermediateFieldEquivClosedSubgroup Γ K Ω L) ↔
      g ∈ fixingSubgroup Γ (L : Set Ω) := Iff.rfl

/-- The inverse map of {name}`intermediateFieldEquivClosedSubgroup` sends {lean}`H` to its fixed
field. -/
@[simp]
theorem intermediateFieldEquivClosedSubgroup_symm_apply (H : (ClosedSubgroup Γ)ᵒᵈ) :
    (intermediateFieldEquivClosedSubgroup Γ K Ω).symm H =
      FixedPoints.intermediateField (F := K) (E := Ω) (OrderDual.ofDual H).toSubgroup := (rfl)

/-- The fixed field of a closed subgroup {lean}`H` of {lean}`Γ` has degree equal to the index of
{lean}`H` ($`0` if infinite). -/
theorem finrank_fixedPoints (H : Subgroup Γ) [IsClosed (H : Set Γ)] :
    finrank K (FixedPoints.intermediateField (F := K) (E := Ω) H) = H.index := by
  have := of_isClosed K (Ω := Ω) H
  have h_idx := index_range_eq_finrank_of_smul_eq_smul (K := K) (Ω := Ω)
    (L := FixedPoints.intermediateField (F := K) (E := Ω) H) H.subtype
    fun _ _ ↦ (Subgroup.smul_def _ _).symm
  rw [H.range_subtype] at h_idx
  exact h_idx.symm

/-- The subgroup of {lean}`Γ` fixing a finite-dimensional intermediate field {lean}`L` of
$`\Omega / K` pointwise is open. -/
theorem isOpen_fixingSubgroup (L : IntermediateField K Ω) [FiniteDimensional K L] :
    IsOpen (fixingSubgroup Γ (L : Set Ω) : Set Γ) := by
  have h_eq := comap_toAlgAut_fixingSubgroup_fieldRange (Γ := Γ) (K := K) (L := L) (Ω := Ω)
  -- For an intermediate field, the tower map is its inclusion and has field range `L`.
  have h_val : toAlgHom K L Ω = L.val := rfl
  rw [← IsScalarTower.toAlgHom_fieldRange K L Ω, h_val, fieldRange_val] at h_eq
  rw [← h_eq]
  exact L.fixingSubgroup_isOpen.preimage (continuous_toAlgAut Γ K Ω)

/-- The fixed field of an open subgroup {lean}`U` of {lean}`Γ` is finite-dimensional over {lean}`K`.
-/
theorem finiteDimensional_fixedPoints (U : Subgroup Γ) (hU : IsOpen (U : Set Γ)) :
    FiniteDimensional K (FixedPoints.intermediateField (F := K) (E := Ω) U) := by
  have : Finite (Γ ⧸ U) := U.quotient_finite_of_isOpen hU
  have h_pos : 0 < U.index := Nat.pos_of_ne_zero U.index_ne_zero_of_finite
  have := U.isClosed_of_isOpen hU
  exact .of_finrank_pos (by rwa [finrank_fixedPoints (K := K) U])

/-- The subgroup of {lean}`Γ` fixing an intermediate field {lean}`L` of $`\Omega / K` pointwise is
open if and only if {lean}`L` is finite-dimensional over {lean}`K`. -/
theorem isOpen_fixingSubgroup_iff (L : IntermediateField K Ω) :
    IsOpen (fixingSubgroup Γ (L : Set Ω) : Set Γ) ↔ FiniteDimensional K L := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isOpen_fixingSubgroup L⟩
  have := finiteDimensional_fixedPoints (K := K) (Ω := Ω) _ h
  rwa [fixedPoints_fixingSubgroup] at this

end GaloisCorrespondence

end IsProfiniteGaloisGroup

end TauCeti

