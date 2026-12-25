/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CocycleCount
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.AffineAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Selmer groups of a number field

Let $`K` be a field (a number field in the case of interest) inside a field $`\Omega`,
$`G_K = \operatorname{Gal}(\Omega/K)` with the Krull topology, and $`M` a $`G_K`-module with a
compatible topology. A place of $`\Omega` is a valuation subring $`A` of $`\Omega`, with
decomposition group $`D_A` and inertia group $`I_A \le D_A`; a _complex conjugation_ in $`G_K` is an
element acting as complex conjugation through some embedding a ring homomorphism from $`\Omega` to
$`\mathbb{C}`.

Fix a set $`S` of finite places of $`K`, a place $`A_v` of $`\Omega` above each $`v \in S`, a
subgroup $`\mathcal{L}_v \le H^1(D_{A_v}, M)` for each $`v \in S`, and a set $`P` of finite places.
The Selmer structure $`\mathcal{L}^P` ({forward}`TauCeti.GaloisRep.selmerStructure`), the relaxation
at the places above $`P \setminus S` of $`\mathcal{L} = \mathcal{L}^\emptyset`
({forward}`TauCeti.GaloisRep.unramifiedSelmerStructure`), has the local conditions

* $`\mathcal{L}_v` at $`A_v`, for $`v \in S`;
* all of $`H^1(D_A, M)` at the places $`A` above $`v \in P \setminus S`;
* the unramified classes $`\ker(H^1(D_A, M) \to H^1(I_A, M))` at the places $`A` above the finite
  places outside $`S \cup P`;
* $`0` in $`H^1(\langle c\rangle, M)` at each complex conjugation $`c`,

and its Selmer group $`H^1_{\mathcal{L}^P}(K, M)` is the group of the classes of $`H^1(G_K, M)`
whose restrictions satisfy them ({forward}`TauCeti.GaloisRep.mem_selmerGroup_selmerStructure_iff`).

The _Selmer cocycles_ $`Z(P)` ({forward}`TauCeti.GaloisRep.selmerCocycles`) are the cocycles of
$`G_K` that vanish on $`I_A` for every place $`A` above a finite place outside $`S \cup P`, whose
restriction to $`D_{A_v}` lies in a given group $`L_v` of functions for $`v \in S`, and that vanish
at every complex conjugation. When the inertia groups above the finite places outside $`S \cup P`
and the complex conjugations fix $`M`, and $`L_v` contains the coboundaries and has the classes
$`\mathcal{L}_v`, the Selmer cocycles are the cocycles whose class lies in
$`H^1_{\mathcal{L}^P}(K, M)`, and
$`\#Z(P) \cdot \#H^0(G_K, M) = \#H^1_{\mathcal{L}^P}(K, M) \cdot \#M`. Here and below $`\#X` is
{forward_lean}`Nat.card X`, which is $`0` for an infinite $`X`, so the counting identities need no
finiteness hypothesis. This file does not state the local count
$`\#(L_v \sqcap Z^1) \cdot \#H^0(D_{A_v}, M) = \#\mathcal{L}_v \cdot \#M`: it is
{name}`TauCeti.ContCohomology.natCard_inf_Z1_mul_natCard_H0` at $`G := D_{A_v}`, rewritten with
$`\pi(L_v \sqcap Z^1) = \mathcal{L}_v`.

## Main definitions

* {forward}`TauCeti.GaloisRep.SelmerPlace`: the places carrying a local condition.
* {forward}`TauCeti.GaloisRep.SelmerPlace.localSubgroup`: the local group at such a place.
* {forward}`TauCeti.GaloisRep.unramifiedSelmerStructure`: the Selmer structure
  $`\mathcal{L} = \mathcal{L}^\emptyset`.
* {forward}`TauCeti.GaloisRep.selmerStructure`: the Selmer structure $`\mathcal{L}^P`.
* {forward}`TauCeti.GaloisRep.selmerCocycles`: the Selmer cocycles $`Z(P)`.

## Main results

* {forward}`TauCeti.GaloisRep.mem_selmerGroup_selmerStructure_iff`: membership in
  $`H^1_{\mathcal{L}^P}(K, M)`.
* {forward}`TauCeti.GaloisRep.selmerStructure_empty`: $`\mathcal{L}^\emptyset = \mathcal{L}`.
* {forward}`TauCeti.GaloisRep.selmerGroup_unramifiedSelmerStructure_le`:
  $`H^1_{\mathcal{L}}(K, M) \le H^1_{\mathcal{L}^P}(K, M)`.
* {forward}`TauCeti.GaloisRep.mem_selmerCocycles_iff_mem_selmerGroup`: the Selmer cocycles are the
  cocycles of Selmer classes.
* {forward}`TauCeti.GaloisRep.B1_le_selmerCocycles`: the Selmer cocycles contain the coboundaries.
* {forward}`TauCeti.GaloisRep.natCard_selmerCocycles_mul_natCard_H0`:
  $`\#Z(P) \cdot \#H^0(G_K, M) = \#H^1_{\mathcal{L}^P}(K, M) \cdot \#M`.

## References

* R. Greenberg, _Galois representations with open image_, Ann. Math. Québec 40 (2016), §2.
* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press, 2000,
  I.5, for Selmer structures and unramified local conditions.

## Provenance

Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
[src/Lib/ClassField/GreenbergWiles/SelmerClasses.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/ClassField/GreenbergWiles/SelmerClasses.lean)
and
[src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean)
(Apache-2.0; descends from lsernau/grh-lean). Restated with Tau Ceti's Selmer structures on
continuous $`H^1`, Mathlib's decomposition and inertia subgroups of valuation subrings, and Tau
Ceti's places of $`\Omega` above a prime.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.ContCohomology

namespace TauCeti.GaloisRep

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- *The places carrying a local condition* of a Selmer structure of {lean}`K` relative to a set
{lean}`S` of finite places: one place for each $`v \in S`, the places of {lean}`Ω` above each finite
place outside {lean}`S`, and the complex conjugations in $`\operatorname{Gal}(\Omega/K)`. -/
inductive SelmerPlace
  /-- A finite place of {lean}`S`, where the local condition is prescribed. -/
  | ofMem (v : S)
  /-- A place {lean}`A` of {lean}`Ω` above a finite place $`v \notin S`. -/
  | ofLiesOver (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) (A : ValuationSubring Ω)
      (hA : A.LiesOver v)
  /-- A complex conjugation {lean}`c` of $`\operatorname{Gal}(\Omega/K)`. -/
  | ofConj (c : Ω ≃ₐ[K] Ω) (hc : ∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c)

variable {K Ω S}

/-- *The local group at a place carrying a local condition*: the decomposition group $`D_{A_v}` at
$`v \in S`, the decomposition group $`D_A` at a place {lean}`A` above a finite place outside
{lean}`S`, and the group $`\langle c\rangle` at a complex conjugation $`c`. -/
@[expose]
def SelmerPlace.localSubgroup (A : ∀ v : S, {B : ValuationSubring Ω // B.LiesOver v.val}) :
    SelmerPlace K Ω S → Subgroup (Ω ≃ₐ[K] Ω)
  | ofMem v => (A v).val.decompositionSubgroup K
  | ofLiesOver _ _ B _ => B.decompositionSubgroup K
  | ofConj c _ => Subgroup.zpowers c

section localSubgroup

variable (A : ∀ v : S, {B : ValuationSubring Ω // B.LiesOver v.val})

/-- The local group at $`v \in S` is the decomposition group $`D_{A_v}`. -/
@[simp]
theorem SelmerPlace.localSubgroup_ofMem (v : S) :
    (ofMem v).localSubgroup A = (A v).val.decompositionSubgroup K :=
  rfl

/-- The local group at a place {lean}`B` above a finite place outside {lean}`S` is its decomposition
group. -/
@[simp]
theorem SelmerPlace.localSubgroup_ofLiesOver (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S)
    (B : ValuationSubring Ω) (hB : B.LiesOver v) :
    (ofLiesOver v hv B hB).localSubgroup A = B.decompositionSubgroup K :=
  rfl

/-- The local group at a complex conjugation {lean}`c` is $`\langle c\rangle`. -/
@[simp]
theorem SelmerPlace.localSubgroup_ofConj (c : Ω ≃ₐ[K] Ω)
    (hc : ∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) :
    (ofConj c hc).localSubgroup A = Subgroup.zpowers c :=
  rfl

end localSubgroup

variable (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (Ω ≃ₐ[K] Ω) M] [ContinuousSMul (Ω ≃ₐ[K] Ω) M]
  (A : ∀ v : S, {B : ValuationSubring Ω // B.LiesOver v.val})

/-- *The Selmer structure $`\mathcal{L} = \mathcal{L}^\emptyset` of a number field.* Its local
conditions are $`\mathcal{L} v` at the place $`A(v)` above $`v \in S`, the unramified classes
$`\ker(H^1(D_B, M) \to H^1(I_B, M))` at the places $`B` above the finite places outside {lean}`S`,
and $`0` at the complex conjugations. -/
def unramifiedSelmerStructure
    (ℒ : ∀ v : S, AddSubgroup (H1 ((A v).val.decompositionSubgroup K) M)) :
    SelmerStructure (Ω ≃ₐ[K] Ω) M (fun i : SelmerPlace K Ω S ↦ i.localSubgroup A) fun _ ↦ M where
  groupHom _ := ContinuousMonoidHom.subgroupSubtype _
  coeffHom _ := AddMonoidHom.id M
  continuous_coeffHom _ := continuous_id
  coeffHom_smul _ := ContinuousMonoidHom.id_subgroupSubtype_smul M _
  localCondition
    | .ofMem v => ℒ v
    | .ofLiesOver _ _ B _ => (explicitRes1 _ M (B.inertiaSubgroup K)).ker
    | .ofConj _ _ => ⊥

/-- *The Selmer structure $`\mathcal{L}^P` of a number field*: $`\mathcal{L}` relaxed at the places
$`B` of {lean}`Ω` above the finite places of $`P \setminus S`. Its local conditions are
$`\mathcal{L} v` at the place $`A(v)` above $`v \in S`, everything at the places above
$`v \in P \setminus S`, the unramified classes $`\ker(H^1(D_B, M) \to H^1(I_B, M))` at the places
$`B` above the finite places outside $`S \cup P`, and $`0` at the complex conjugations. -/
def selmerStructure (ℒ : ∀ v : S, AddSubgroup (H1 ((A v).val.decompositionSubgroup K) M))
    (P : Set (HeightOneSpectrum (𝓞 K))) :
    SelmerStructure (Ω ≃ₐ[K] Ω) M (fun i : SelmerPlace K Ω S ↦ i.localSubgroup A) fun _ ↦ M :=
  (unramifiedSelmerStructure M A ℒ).relaxedAt
    {i | ∃ v hv B hB, i = .ofLiesOver v hv B hB ∧ v ∈ P}

variable {M A} {ℒ : ∀ v : S, AddSubgroup (H1 ((A v).val.decompositionSubgroup K) M)}
  {P : Set (HeightOneSpectrum (𝓞 K))}

/-- The group homomorphisms of $`\mathcal{L}` are the inclusions of the local groups. -/
@[simp]
theorem unramifiedSelmerStructure_groupHom (i : SelmerPlace K Ω S) :
    (unramifiedSelmerStructure M A ℒ).groupHom i =
      ContinuousMonoidHom.subgroupSubtype (i.localSubgroup A) :=
  (rfl)

/-- The coefficient homomorphisms of $`\mathcal{L}` are the identity of {lean}`M`. -/
@[simp]
theorem unramifiedSelmerStructure_coeffHom (i : SelmerPlace K Ω S) :
    (unramifiedSelmerStructure M A ℒ).coeffHom i = AddMonoidHom.id M :=
  (rfl)

/-- The local condition of $`\mathcal{L}` at $`v \in S` is {lean}`ℒ v`. -/
@[simp]
theorem unramifiedSelmerStructure_localCondition_ofMem (v : S) :
    (unramifiedSelmerStructure M A ℒ).localCondition (.ofMem v) = ℒ v :=
  (rfl)

/-- The local condition of $`\mathcal{L}` at a place {lean}`B` above a finite place outside
{lean}`S` is the group of unramified classes. -/
@[simp]
theorem unramifiedSelmerStructure_localCondition_ofLiesOver (v : HeightOneSpectrum (𝓞 K))
    (hv : v ∉ S) (B : ValuationSubring Ω) (hB : B.LiesOver v) :
    (unramifiedSelmerStructure M A ℒ).localCondition (.ofLiesOver v hv B hB) =
      (explicitRes1 _ M (B.inertiaSubgroup K)).ker :=
  (rfl)

/-- The local condition of $`\mathcal{L}` at a complex conjugation is $`0`. -/
@[simp]
theorem unramifiedSelmerStructure_localCondition_ofConj (c : Ω ≃ₐ[K] Ω)
    (hc : ∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) :
    (unramifiedSelmerStructure M A ℒ).localCondition (.ofConj c hc) = ⊥ :=
  (rfl)

/-- The localisation maps of $`\mathcal{L}` are the restrictions to the local groups. -/
@[simp]
theorem unramifiedSelmerStructure_localization (i : SelmerPlace K Ω S) :
    (unramifiedSelmerStructure M A ℒ).localization i = explicitRes1 _ M (i.localSubgroup A) := by
  rw [SelmerStructure.localization_eq_explicitMap1, explicitRes1_eq_explicitMap1]
  -- The `groupHom` and `coeffHom` fields of `𝓛` are the subgroup inclusion and the identity of `M`,
  -- the data `explicitRes1` is built from, so the two sides agree by projecting these fields.
  rfl

/-- The localisation maps of $`\mathcal{L}^P` are the restrictions to the local groups. -/
@[simp]
theorem selmerStructure_localization (i : SelmerPlace K Ω S) :
    (selmerStructure M A ℒ P).localization i = explicitRes1 _ M (i.localSubgroup A) := by
  rw [selmerStructure, SelmerStructure.relaxedAt_localization,
    unramifiedSelmerStructure_localization]

/-- The local condition of $`\mathcal{L}^P` at $`v \in S` is {lean}`ℒ v`. -/
@[simp]
theorem selmerStructure_localCondition_ofMem (v : S) :
    (selmerStructure M A ℒ P).localCondition (.ofMem v) = ℒ v := by
  rw [selmerStructure, SelmerStructure.relaxedAt_localCondition_of_notMem _ _
      (by rintro ⟨_, _, _, _, h, -⟩; cases h),
    unramifiedSelmerStructure_localCondition_ofMem]

/-- The local condition of $`\mathcal{L}^P` at a place {lean}`B` above a finite place outside
$`S \cup P` is the group of unramified classes. -/
@[simp]
theorem selmerStructure_localCondition_ofLiesOver_of_notMem {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S) (hvP : v ∉ P) (B : ValuationSubring Ω) (hB : B.LiesOver v) :
    (selmerStructure M A ℒ P).localCondition (.ofLiesOver v hv B hB) =
      (explicitRes1 _ M (B.inertiaSubgroup K)).ker := by
  rw [selmerStructure, SelmerStructure.relaxedAt_localCondition_of_notMem _ _
      (by rintro ⟨_, _, _, _, h, hw⟩; cases h; exact hvP hw),
    unramifiedSelmerStructure_localCondition_ofLiesOver]

/-- The local condition of $`\mathcal{L}^P` at a place above a finite place of $`P \setminus S` is
everything. -/
@[simp]
theorem selmerStructure_localCondition_ofLiesOver_of_mem {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S) (hvP : v ∈ P) (B : ValuationSubring Ω) (hB : B.LiesOver v) :
    (selmerStructure M A ℒ P).localCondition (.ofLiesOver v hv B hB) = ⊤ := by
  rw [selmerStructure, SelmerStructure.relaxedAt_localCondition_of_mem]
  exact ⟨v, hv, B, hB, rfl, hvP⟩

/-- The local condition of $`\mathcal{L}^P` at a complex conjugation is $`0`. -/
@[simp]
theorem selmerStructure_localCondition_ofConj (c : Ω ≃ₐ[K] Ω)
    (hc : ∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) :
    (selmerStructure M A ℒ P).localCondition (.ofConj c hc) = ⊥ := by
  rw [selmerStructure, SelmerStructure.relaxedAt_localCondition_of_notMem _ _
      (by rintro ⟨_, _, _, _, h, -⟩; cases h),
    unramifiedSelmerStructure_localCondition_ofConj]

variable (M A ℒ) in
/-- *$`\mathcal{L}^\emptyset = \mathcal{L}`*: relaxing at no place leaves $`\mathcal{L}` unchanged.
-/
@[simp]
theorem selmerStructure_empty : selmerStructure M A ℒ ∅ = unramifiedSelmerStructure M A ℒ := by
  simp [selmerStructure]

/-- *$`H^1_{\mathcal{L}}(K, M) \le H^1_{\mathcal{L}^P}(K, M)`*: the Selmer group of $`\mathcal{L}`
lies in that of $`\mathcal{L}^P`. -/
theorem selmerGroup_unramifiedSelmerStructure_le :
    (unramifiedSelmerStructure M A ℒ).selmerGroup ≤ (selmerStructure M A ℒ P).selmerGroup :=
  SelmerStructure.selmerGroup_le_selmerGroup_relaxedAt _ _

/-- *Membership in the Selmer group $`H^1_{\mathcal{L}^P}(K, M)`.* A class is Selmer exactly when
its restriction to $`D_{A_v}` lies in $`\mathcal{L} v` for every $`v \in S`, it is unramified at
every place of {lean}`Ω` above a finite place outside $`S \cup P`, and for every complex conjugation
$`c` its restriction to $`\langle c\rangle` is $`0`. -/
theorem mem_selmerGroup_selmerStructure_iff {x : H1 (Ω ≃ₐ[K] Ω) M} :
    x ∈ (selmerStructure M A ℒ P).selmerGroup ↔
      (∀ v : S, explicitRes1 _ M ((A v).val.decompositionSubgroup K) x ∈ ℒ v) ∧
      (∀ v ∉ S, v ∉ P → ∀ B : ValuationSubring Ω, B.LiesOver v →
        explicitRes1 _ M (B.inertiaSubgroup K) (explicitRes1 _ M (B.decompositionSubgroup K) x) =
          0) ∧
      ∀ c : Ω ≃ₐ[K] Ω, (∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) →
        explicitRes1 _ M (Subgroup.zpowers c) x = 0 := by
  rw [selmerStructure, SelmerStructure.mem_selmerGroup_relaxedAt_iff]
  simp only [unramifiedSelmerStructure_localization]
  -- The local group `i.localSubgroup A` occurs in the type of the local condition at `i`, so its
  -- equation lemmas are applied with `dsimp`.
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun v hv hvP B hB ↦ ?_, fun c hc ↦ ?_⟩, ?_⟩
  · have h₁ := h (.ofMem v) (by rintro ⟨_, _, _, _, h, -⟩; cases h)
    dsimp only [SelmerPlace.localSubgroup_ofMem,
      unramifiedSelmerStructure_localCondition_ofMem] at h₁
    exact h₁
  · have h₁ := h (.ofLiesOver v hv B hB) (by rintro ⟨_, _, _, _, h, hw⟩; cases h; exact hvP hw)
    dsimp only [SelmerPlace.localSubgroup_ofLiesOver,
      unramifiedSelmerStructure_localCondition_ofLiesOver] at h₁
    exact AddMonoidHom.mem_ker.1 h₁
  · have h₁ := h (.ofConj c hc) (by rintro ⟨_, _, _, _, h, -⟩; cases h)
    dsimp only [SelmerPlace.localSubgroup_ofConj,
      unramifiedSelmerStructure_localCondition_ofConj] at h₁
    exact AddSubgroup.mem_bot.1 h₁
  · rintro ⟨hS, hB, hc⟩ (v | ⟨v, hv, B, hB'⟩ | ⟨c, hc'⟩) hi
    · dsimp only [SelmerPlace.localSubgroup_ofMem, unramifiedSelmerStructure_localCondition_ofMem]
      exact hS v
    · dsimp only [SelmerPlace.localSubgroup_ofLiesOver,
        unramifiedSelmerStructure_localCondition_ofLiesOver]
      exact AddMonoidHom.mem_ker.2 (hB v hv (fun hvP ↦ hi ⟨v, hv, B, hB', rfl, hvP⟩) B hB')
    · dsimp only [SelmerPlace.localSubgroup_ofConj, unramifiedSelmerStructure_localCondition_ofConj]
      exact AddSubgroup.mem_bot.2 (hc c hc')

/-! ### Selmer cocycles -/

variable (M A) in
/-- *The Selmer cocycles $`Z(P)`.* For groups $`L(v)` of functions $`D_{A_v} \to M`, the continuous
cocycles $`z : \operatorname{Gal}(\Omega/K) \to M` whose restriction to $`D_{A_v}` lies in $`L(v)`
for $`v \in S`, that vanish on the inertia group of every place of {lean}`Ω` above a finite place
outside $`S \cup P`, and that vanish at every complex conjugation. -/
def selmerCocycles (L : ∀ v : S, AddSubgroup ((A v).val.decompositionSubgroup K → M))
    (P : Set (HeightOneSpectrum (𝓞 K))) : AddSubgroup ((Ω ≃ₐ[K] Ω) → M) :=
  Z1 _ M ⊓ (⨅ v : S, (L v).comap (LinearMap.funLeft ℤ M Subtype.val).toAddMonoidHom) ⊓
    (⨅ (v : HeightOneSpectrum (𝓞 K)) (_ : v ∉ S) (_ : v ∉ P) (B : ValuationSubring Ω)
      (_ : B.LiesOver v) (σ : B.decompositionSubgroup K) (_ : σ ∈ B.inertiaSubgroup K),
      (Pi.evalAddMonoidHom (fun _ ↦ M) (σ : Ω ≃ₐ[K] Ω)).ker) ⊓
    ⨅ (c : Ω ≃ₐ[K] Ω) (_ : ∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c),
      (Pi.evalAddMonoidHom (fun _ ↦ M) c).ker

variable {L : ∀ v : S, AddSubgroup ((A v).val.decompositionSubgroup K → M)}

omit [ContinuousSMul (Ω ≃ₐ[K] Ω) M] in
/-- Membership in the Selmer cocycles $`Z(P)`. -/
theorem mem_selmerCocycles_iff {z : (Ω ≃ₐ[K] Ω) → M} :
    z ∈ selmerCocycles M A L P ↔ z ∈ Z1 _ M ∧
      (∀ v : S, (fun g : (A v).val.decompositionSubgroup K ↦ z g) ∈ L v) ∧
      (∀ v ∉ S, v ∉ P → ∀ B : ValuationSubring Ω, B.LiesOver v →
        ∀ σ : B.decompositionSubgroup K, σ ∈ B.inertiaSubgroup K → z σ = 0) ∧
      ∀ c : Ω ≃ₐ[K] Ω, (∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) → z c = 0 := by
  have hres (v : S) : LinearMap.funLeft ℤ M Subtype.val z =
      fun g : (A v).val.decompositionSubgroup K ↦ z g :=
    funext fun g ↦ LinearMap.funLeft_apply _ _ _ _ _
  simp only [selmerCocycles, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, AddSubgroup.mem_comap,
    AddMonoidHom.mem_ker, Pi.evalAddMonoidHom_apply, and_assoc, LinearMap.toAddMonoidHom_coe, hres]

omit [ContinuousSMul (Ω ≃ₐ[K] Ω) M] in
/-- The Selmer cocycles are cocycles. -/
theorem selmerCocycles_le_Z1 : selmerCocycles M A L P ≤ Z1 _ M :=
  fun _ hz ↦ (mem_selmerCocycles_iff.1 hz).1

variable (hI : ∀ v ∉ S, v ∉ P → ∀ B : ValuationSubring Ω, B.LiesOver v →
    ∀ σ : B.decompositionSubgroup K, σ ∈ B.inertiaSubgroup K → ∀ m : M, (σ : Ω ≃ₐ[K] Ω) • m = m)
  (hc : ∀ c : Ω ≃ₐ[K] Ω, (∃ ι : Ω →+* ℂ, ComplexEmbedding.IsConj ι c) → ∀ m : M, c • m = m)
  (hL : ∀ v : S, B1 _ M ≤ L v)
  (hℒ : ∀ v : S, ((L v).addSubgroupOf (Z1 _ M)).map (H1pi _ M) = ℒ v)

include hI hc hL in
/-- *The Selmer cocycles contain the coboundaries.* Let the inertia groups above the finite places
outside $`S \cup P` and the complex conjugations act trivially on {lean}`M`, and for $`v \in S` let
$`L(v)` contain the coboundaries of $`D_{A_v}`. Then every coboundary of
$`\operatorname{Gal}(\Omega/K)` is a Selmer cocycle. -/
theorem B1_le_selmerCocycles : B1 _ M ≤ selmerCocycles M A L P := by
  intro b hb
  obtain ⟨a, ha⟩ := mem_B1_iff.1 hb
  refine mem_selmerCocycles_iff.2 ⟨B1_le_Z1 _ _ hb, fun v ↦ hL v (mem_B1_iff.2 ⟨a, fun g ↦ ha g⟩),
    fun v hv hvP B hB σ hσ ↦ ?_, fun c hc' ↦ ?_⟩
  · rw [← ha, hI v hv hvP B hB σ hσ a, sub_self]
  · rw [← ha, hc c hc' a, sub_self]

include hI hc hL hℒ in
/-- *Selmer cocycles are the cocycles of Selmer classes.* Let the inertia groups above the finite
places outside $`S \cup P` and the complex conjugations act trivially on {lean}`M`, and for
$`v \in S` let $`L(v)` contain the coboundaries of $`D_{A_v}` and have the classes $`\mathcal{L} v`.
Then a cocycle lies in $`Z(P)` exactly when its class lies in $`H^1_{\mathcal{L}^P}(K, M)`. -/
theorem mem_selmerCocycles_iff_mem_selmerGroup (z : Z1 (Ω ≃ₐ[K] Ω) M) :
    (z : (Ω ≃ₐ[K] Ω) → M) ∈ selmerCocycles M A L P ↔
      (z : H1 (Ω ≃ₐ[K] Ω) M) ∈ (selmerStructure M A ℒ P).selmerGroup := by
  rw [mem_selmerCocycles_iff, mem_selmerGroup_selmerStructure_iff]
  simp only [z.property, true_and]
  refine and_congr (forall_congr' fun v ↦ ?_) (and_congr
    (forall₂_congr fun v hv ↦ forall₂_congr fun hvP B ↦ forall_congr' fun hB ↦ ?_)
    (forall₂_congr fun c hc' ↦ ?_))
  · rw [explicitRes1_mk, ← hℒ v, H1pi_mem_map_addSubgroupOf_iff (hL v)]
    refine Iff.of_eq (congrArg (· ∈ L v) (funext fun g ↦ ?_))
    simp [cocyclesMap1_apply]
  · rw [explicitRes1_mk, Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self (B.inertiaSubgroup K)
      (fun σ m ↦ hI v hv hvP B hB σ σ.property m)]
    simp [cocyclesMap1_apply]
  · have hfix : Subgroup.zpowers c ≤ ⨅ m : M, MulAction.stabilizer _ m :=
      Subgroup.zpowers_le.2 (Subgroup.mem_iInf.2 fun m ↦ hc c hc' m)
    rw [Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self _
      (fun g m ↦ Subgroup.mem_iInf.1 (hfix g.property) m)]
    simp only [Subtype.forall]
    exact ⟨fun h g hg ↦ (mem_Z1_iff.1 z.property).2.apply_eq_zero_of_mem_zpowers hg h,
      fun h ↦ h c (Subgroup.mem_zpowers c)⟩

include hI hc hL hℒ in
/-- *Counting Selmer cocycles.* Let the inertia groups above the finite places outside $`S \cup P`
and the complex conjugations act trivially on {lean}`M`, and for $`v \in S` let $`L(v)` contain the
coboundaries of $`D_{A_v}` and have the classes $`\mathcal{L} v`. Then
$`\#Z(P) \cdot \#H^0(\operatorname{Gal}(\Omega/K), M) = \#H^1_{\mathcal{L}^P}(K, M) \cdot \#M`,
where $`\#X` is {forward_lean}`Nat.card X` ($`0` for an infinite $`X`), so no finiteness hypothesis
is needed. -/
theorem natCard_selmerCocycles_mul_natCard_H0 :
    Nat.card (selmerCocycles M A L P) * Nat.card (H0 (Ω ≃ₐ[K] Ω) M) =
      Nat.card (selmerStructure M A ℒ P).selmerGroup * Nat.card M := by
  have hcomap : (selmerCocycles M A L P).addSubgroupOf (Z1 _ M) =
      (selmerStructure M A ℒ P).selmerGroup.comap (H1pi _ M) := by
    ext z
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap]
    exact mem_selmerCocycles_iff_mem_selmerGroup hI hc hL hℒ z
  rw [natCard_mul_natCard_H0_of_B1_le_of_le_Z1 (B1_le_selmerCocycles hI hc hL)
    selmerCocycles_le_Z1, hcomap,
    AddSubgroup.map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective _)]

end TauCeti.GaloisRep
