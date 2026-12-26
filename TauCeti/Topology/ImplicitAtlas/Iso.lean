/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Isomorphisms of implicit atlases

Two implicit atlases $`\mathcal{A}` and $`\mathcal{A}'` on the same space $`X`, indexed by the same
set $`A`, are _isomorphic_ when their data correspond under identifications of all the pieces
({forward}`TauCeti.ImplicitAtlas.Core.Iso`):

* group isomorphisms $`\sigma_{\alpha} : \Gamma_{\alpha} \simeq_{*} \Gamma'_{\alpha}` and linear
  isomorphisms $`L_{\alpha} : E_{\alpha} \simeq E'_{\alpha}` intertwining the obstruction
  representations,
  $`L_{\alpha} (\rho_{\alpha}(g) v) = \rho'_{\alpha}(\sigma_{\alpha} g) (L_{\alpha} v)`;
* homeomorphisms $`\Phi_I : X_I \simeq_{t} X'_I` of the thickenings, equivariant along the products
  $`\Gamma_I \simeq_{*} \Gamma'_I` of the $`\sigma_{\alpha}`, over the identity of $`X` at
  $`I = \emptyset`;
* carrying the Kuranishi maps to the Kuranishi maps,
  $`s'_{\alpha} \circ \Phi_I = L_{\alpha} \circ s_{\alpha}`, the regular loci to the regular loci,
  and the footprint maps to the footprint maps, $`\psi'_{IJ} \circ \Phi_J = \Phi_I \circ \psi_{IJ}`
  on the zero sets $`Z_{IJ}`, which $`\Phi_J` carries onto $`Z'_{IJ}`
  ({forward}`TauCeti.ImplicitAtlas.Core.Iso.thickeningHomeomorph_mem_kuranishiZeroSet_iff`).

Isomorphisms are among the refinements of Pardon, Section 5.2, under which the virtual fundamental
class is to be compared; that comparison is not treated here. The local product model of an implicit
atlas over its regular locus is not part of the data compared: isomorphisms are defined for
{name}`TauCeti.ImplicitAtlas.Core`, so the same notion applies to implicit atlases
(through {name}`TauCeti.ImplicitAtlas.toCore`) and to implicit atlases with boundary.

Isomorphisms form a groupoid: they have identities ({forward}`TauCeti.ImplicitAtlas.Core.Iso.refl`),
inverses ({forward}`TauCeti.ImplicitAtlas.Core.Iso.symm`) and composites
({forward}`TauCeti.ImplicitAtlas.Core.Iso.trans`), subject to the unit, associativity and inverse
laws ({forward}`TauCeti.ImplicitAtlas.Core.Iso.refl_trans`,
{forward}`TauCeti.ImplicitAtlas.Core.Iso.trans_refl`,
{forward}`TauCeti.ImplicitAtlas.Core.Iso.trans_assoc`,
{forward}`TauCeti.ImplicitAtlas.Core.Iso.self_trans_symm`,
{forward}`TauCeti.ImplicitAtlas.Core.Iso.symm_trans_self`). Isomorphic atlases have the same regular
footprints $`V_I \subseteq X` ({forward}`TauCeti.ImplicitAtlas.Core.Iso.footprint_eq`). The
relabellings of {module -checked}`TauCeti.Topology.ImplicitAtlas.Subatlas` are functorial in
isomorphisms and compose up to isomorphism.

## Main definitions

* {forward}`TauCeti.ImplicitAtlas.Core.Iso`: an isomorphism of implicit atlases on $`X` indexed by
  $`A`.
* {forward}`TauCeti.ImplicitAtlas.Core.Iso.refl`, {forward}`TauCeti.ImplicitAtlas.Core.Iso.symm`,
  {forward}`TauCeti.ImplicitAtlas.Core.Iso.trans`: the identity, inverse and composite isomorphisms.

## Main results

* {forward}`TauCeti.ImplicitAtlas.Core.Iso.thickeningHomeomorph_mem_kuranishiZeroSet_iff`: an
  isomorphism carries the zero sets $`Z_{IJ}` onto the zero sets $`Z'_{IJ}`.
* {forward}`TauCeti.ImplicitAtlas.Core.Iso.footprint_eq`: isomorphic atlases have the same regular
  footprints.
* {forward}`TauCeti.ImplicitAtlas.Core.Iso.trans_assoc`,
  {forward}`TauCeti.ImplicitAtlas.Core.Iso.self_trans_symm` and the other groupoid laws.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 and Section 5.2.
-/

public section

open Set

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {Γ' : A → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
  {E' : A → Type*} [∀ α, NormedAddCommGroup (E' α)] [∀ α, NormedSpace ℝ (E' α)]
  [∀ α, FiniteDimensional ℝ (E' α)] {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
  {Γ'' : A → Type*} [∀ α, Group (Γ'' α)] [∀ α, Finite (Γ'' α)]
  {E'' : A → Type*} [∀ α, NormedAddCommGroup (E'' α)] [∀ α, NormedSpace ℝ (E'' α)]
  [∀ α, FiniteDimensional ℝ (E'' α)] {ρ'' : ∀ α, Representation ℝ (Γ'' α) (E'' α)}
  {T'' : Finset A → Type*} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ'' α) →* (T'' I ≃ₜ T'' I)}
  {Γ''' : A → Type*} [∀ α, Group (Γ''' α)] [∀ α, Finite (Γ''' α)]
  {E''' : A → Type*} [∀ α, NormedAddCommGroup (E''' α)] [∀ α, NormedSpace ℝ (E''' α)]
  [∀ α, FiniteDimensional ℝ (E''' α)] {ρ''' : ∀ α, Representation ℝ (Γ''' α) (E''' α)}
  {T''' : Finset A → Type*} [∀ I, TopologicalSpace (T''' I)] [∀ I, T2Space (T''' I)]
  {act''' : ∀ I : Finset A, ((α : I) → Γ''' α) →* (T''' I ≃ₜ T''' I)}

/-- An *isomorphism of implicit atlases* $`\mathcal{A} \cong \mathcal{A}'` on the same space
{lean}`X`, indexed by the same set {lean}`A`: group isomorphisms
$`\sigma_{\alpha} : \Gamma_{\alpha} \simeq_{*} \Gamma'_{\alpha}` and linear isomorphisms
$`L_{\alpha} : E_{\alpha} \simeq E'_{\alpha}` intertwining the obstruction representations, and
homeomorphisms $`\Phi_I : X_I \simeq_{t} X'_I` of the thickenings, equivariant along the
$`\sigma_{\alpha}` and over the identity of {lean}`X` at $`I = \emptyset`, which carry the Kuranishi
maps, the regular loci and the footprint maps of {lean}`𝒜` to those of {lean}`𝒜'`. -/
@[ext]
structure Iso (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)
    (𝒜' : ImplicitAtlas.Core Γ' E' ρ' T' act' X) where
  /-- The isomorphism $`\sigma_{\alpha} : \Gamma_{\alpha} \simeq_{*} \Gamma'_{\alpha}` of the
  isotropy groups. -/
  groupEquiv (α : A) : Γ α ≃* Γ' α
  /-- The isomorphism $`L_{\alpha} : E_{\alpha} \simeq E'_{\alpha}` of the obstruction spaces. -/
  obstructionEquiv (α : A) : E α ≃ₗ[ℝ] E' α
  /-- $`L_{\alpha}` intertwines the obstruction representations along $`\sigma_{\alpha}`. -/
  obstructionEquiv_rep (α : A) (g : Γ α) (v : E α) :
    obstructionEquiv α (ρ α g v) = ρ' α (groupEquiv α g) (obstructionEquiv α v)
  /-- The homeomorphism $`\Phi_I : X_I \simeq_{t} X'_I` of the thickenings. -/
  thickeningHomeomorph (I : Finset A) : T I ≃ₜ T' I
  /-- $`\Phi_I` is equivariant along the isomorphism $`\Gamma_I \simeq_{*} \Gamma'_I` given by the
  $`\sigma_{\alpha}`.
-/
  thickeningHomeomorph_act (I : Finset A) (g : (α : I) → Γ α) (x : T I) :
    thickeningHomeomorph I (act I g x) =
      act' I (fun α ↦ groupEquiv α (g α)) (thickeningHomeomorph I x)
  /-- $`\Phi_{\emptyset}` lies over the identity of {lean}`X`. -/
  baseHomeomorph_thickeningHomeomorph (x : T ∅) :
    𝒜'.baseHomeomorph (thickeningHomeomorph ∅ x) = 𝒜.baseHomeomorph x
  /-- $`s'_{\alpha} \circ \Phi_I = L_{\alpha} \circ s_{\alpha}`. -/
  kuranishi_thickeningHomeomorph (I : Finset A) (α : I) (x : T I) :
    𝒜'.kuranishi I α (thickeningHomeomorph I x) = obstructionEquiv α (𝒜.kuranishi I α x)
  /-- $`\Phi_I` carries the regular locus $`X_I^{\mathrm{reg}}` onto $`X'^{\mathrm{reg}}_I`. -/
  thickeningHomeomorph_mem_regLocus_iff (I : Finset A) (x : T I) :
    thickeningHomeomorph I x ∈ 𝒜'.regLocus I ↔ x ∈ 𝒜.regLocus I
  /-- $`\psi'_{IJ} \circ \Phi_J = \Phi_I \circ \psi_{IJ}` on the zero set $`Z_{IJ}`. -/
  footprintMap_thickeningHomeomorph ⦃I J : Finset A⦄ (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J)
    (hx : thickeningHomeomorph J x ∈ kuranishiZeroSet 𝒜'.kuranishi I J) :
    𝒜'.footprintMap h ⟨thickeningHomeomorph J x, hx⟩ =
      thickeningHomeomorph I (𝒜.footprintMap h x)

namespace Iso

attribute [simp] obstructionEquiv_rep thickeningHomeomorph_act baseHomeomorph_thickeningHomeomorph
  kuranishi_thickeningHomeomorph thickeningHomeomorph_mem_regLocus_iff

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ' E' ρ' T' act' X}
  {𝒜'' : ImplicitAtlas.Core Γ'' E'' ρ'' T'' act'' X}
  {𝒜''' : ImplicitAtlas.Core Γ''' E''' ρ''' T''' act''' X}

/-- An isomorphism carries the zero set $`Z_{IJ}` of {lean}`𝒜` onto the zero set $`Z'_{IJ}` of
{lean}`𝒜'`.
-/
theorem thickeningHomeomorph_mem_kuranishiZeroSet_iff (Φ : 𝒜.Iso 𝒜') {I J : Finset A}
    {x : T J} :
    Φ.thickeningHomeomorph J x ∈ kuranishiZeroSet 𝒜'.kuranishi I J ↔
      x ∈ kuranishiZeroSet 𝒜.kuranishi I J := by
  simp only [mem_kuranishiZeroSet, Φ.kuranishi_thickeningHomeomorph,
    LinearEquiv.map_eq_zero_iff]

/-- $`\psi'_{IJ} \circ \Phi_J = \Phi_I \circ \psi_{IJ}`, with the domain of $`\psi'_{IJ}` supplied
by {name}`TauCeti.ImplicitAtlas.Core.Iso.thickeningHomeomorph_mem_kuranishiZeroSet_iff`. -/
@[simp]
theorem footprintMap_thickeningHomeomorph_mk (Φ : 𝒜.Iso 𝒜') {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) :
    𝒜'.footprintMap h
        ⟨Φ.thickeningHomeomorph J x, Φ.thickeningHomeomorph_mem_kuranishiZeroSet_iff.2 x.property⟩ =
      Φ.thickeningHomeomorph I (𝒜.footprintMap h x) :=
  Φ.footprintMap_thickeningHomeomorph h x _

variable (𝒜) in
/-- The identity isomorphism of an implicit atlas. -/
def refl : 𝒜.Iso 𝒜 where
  groupEquiv _ := MulEquiv.refl _
  obstructionEquiv _ := LinearEquiv.refl ℝ _
  obstructionEquiv_rep _ _ _ := rfl
  thickeningHomeomorph _ := Homeomorph.refl _
  thickeningHomeomorph_act _ _ _ := rfl
  baseHomeomorph_thickeningHomeomorph _ := rfl
  kuranishi_thickeningHomeomorph _ _ _ := rfl
  thickeningHomeomorph_mem_regLocus_iff _ _ := Iff.rfl
  footprintMap_thickeningHomeomorph _ _ _ _ _ := rfl

variable (𝒜) in
@[simp]
theorem refl_groupEquiv (α : A) : (refl 𝒜).groupEquiv α = MulEquiv.refl _ :=
  (rfl)

variable (𝒜) in
@[simp]
theorem refl_obstructionEquiv (α : A) : (refl 𝒜).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  (rfl)

variable (𝒜) in
@[simp]
theorem refl_thickeningHomeomorph (I : Finset A) :
    (refl 𝒜).thickeningHomeomorph I = Homeomorph.refl _ :=
  (rfl)

/-- The inverse of an isomorphism of implicit atlases. -/
def symm (Φ : 𝒜.Iso 𝒜') : 𝒜'.Iso 𝒜 where
  groupEquiv α := (Φ.groupEquiv α).symm
  obstructionEquiv α := (Φ.obstructionEquiv α).symm
  obstructionEquiv_rep α g v := (Φ.obstructionEquiv α).injective <| by
    rw [LinearEquiv.apply_symm_apply, Φ.obstructionEquiv_rep, MulEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  thickeningHomeomorph I := (Φ.thickeningHomeomorph I).symm
  thickeningHomeomorph_act I g x := (Φ.thickeningHomeomorph I).injective <| by
    simp only [Homeomorph.apply_symm_apply, Φ.thickeningHomeomorph_act, MulEquiv.apply_symm_apply]
  baseHomeomorph_thickeningHomeomorph x := by
    rw [← Φ.baseHomeomorph_thickeningHomeomorph, Homeomorph.apply_symm_apply]
  kuranishi_thickeningHomeomorph I α x := (Φ.obstructionEquiv α).injective <| by
    rw [← Φ.kuranishi_thickeningHomeomorph, Homeomorph.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [← Φ.thickeningHomeomorph_mem_regLocus_iff, Homeomorph.apply_symm_apply]
  footprintMap_thickeningHomeomorph I J h x hx := (Φ.thickeningHomeomorph I).injective <| by
    rw [Homeomorph.apply_symm_apply,
      ← Φ.footprintMap_thickeningHomeomorph h ⟨_, hx⟩
        (by rw [Homeomorph.apply_symm_apply]; exact x.property)]
    exact congrArg (𝒜'.footprintMap h) (Subtype.ext (by simp))

@[simp]
theorem symm_groupEquiv (Φ : 𝒜.Iso 𝒜') (α : A) :
    Φ.symm.groupEquiv α = (Φ.groupEquiv α).symm :=
  (rfl)

@[simp]
theorem symm_obstructionEquiv (Φ : 𝒜.Iso 𝒜') (α : A) :
    Φ.symm.obstructionEquiv α = (Φ.obstructionEquiv α).symm :=
  (rfl)

@[simp]
theorem symm_thickeningHomeomorph (Φ : 𝒜.Iso 𝒜') (I : Finset A) :
    Φ.symm.thickeningHomeomorph I = (Φ.thickeningHomeomorph I).symm :=
  (rfl)

/-- The composite of two isomorphisms of implicit atlases. -/
def trans (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') : 𝒜.Iso 𝒜'' where
  groupEquiv α := (Φ.groupEquiv α).trans (Ψ.groupEquiv α)
  obstructionEquiv α := (Φ.obstructionEquiv α).trans (Ψ.obstructionEquiv α)
  obstructionEquiv_rep α g v := by
    simp only [LinearEquiv.trans_apply, MulEquiv.trans_apply, Φ.obstructionEquiv_rep,
      Ψ.obstructionEquiv_rep]
  thickeningHomeomorph I := (Φ.thickeningHomeomorph I).trans (Ψ.thickeningHomeomorph I)
  thickeningHomeomorph_act I g x := by
    simp only [Homeomorph.trans_apply, Φ.thickeningHomeomorph_act, Ψ.thickeningHomeomorph_act,
      MulEquiv.trans_apply]
  baseHomeomorph_thickeningHomeomorph x := by
    rw [Homeomorph.trans_apply, Ψ.baseHomeomorph_thickeningHomeomorph,
      Φ.baseHomeomorph_thickeningHomeomorph]
  kuranishi_thickeningHomeomorph I α x := by
    rw [Homeomorph.trans_apply, Ψ.kuranishi_thickeningHomeomorph,
      Φ.kuranishi_thickeningHomeomorph, LinearEquiv.trans_apply]
  thickeningHomeomorph_mem_regLocus_iff I x := by
    rw [Homeomorph.trans_apply, Ψ.thickeningHomeomorph_mem_regLocus_iff,
      Φ.thickeningHomeomorph_mem_regLocus_iff]
  footprintMap_thickeningHomeomorph I J h x hx :=
    (Ψ.footprintMap_thickeningHomeomorph h
      ⟨_, Φ.thickeningHomeomorph_mem_kuranishiZeroSet_iff.2 x.property⟩ hx).trans
      (congrArg (Ψ.thickeningHomeomorph I) (Φ.footprintMap_thickeningHomeomorph_mk h x))

@[simp]
theorem trans_groupEquiv (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') (α : A) :
    (Φ.trans Ψ).groupEquiv α = (Φ.groupEquiv α).trans (Ψ.groupEquiv α) :=
  (rfl)

@[simp]
theorem trans_obstructionEquiv (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') (α : A) :
    (Φ.trans Ψ).obstructionEquiv α = (Φ.obstructionEquiv α).trans (Ψ.obstructionEquiv α) :=
  (rfl)

@[simp]
theorem trans_thickeningHomeomorph (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') (I : Finset A) :
    (Φ.trans Ψ).thickeningHomeomorph I =
      (Φ.thickeningHomeomorph I).trans (Ψ.thickeningHomeomorph I) :=
  (rfl)

@[simp]
theorem symm_symm (Φ : 𝒜.Iso 𝒜') : Φ.symm.symm = Φ :=
  (rfl)

variable (𝒜) in
@[simp]
theorem refl_symm : (refl 𝒜).symm = refl 𝒜 :=
  (rfl)

@[simp]
theorem refl_trans (Φ : 𝒜.Iso 𝒜') : (refl 𝒜).trans Φ = Φ :=
  (rfl)

@[simp]
theorem trans_refl (Φ : 𝒜.Iso 𝒜') : Φ.trans (refl 𝒜') = Φ :=
  (rfl)

theorem trans_assoc (Φ : 𝒜.Iso 𝒜') (Ψ : 𝒜'.Iso 𝒜'') (Χ : 𝒜''.Iso 𝒜''') :
    (Φ.trans Ψ).trans Χ = Φ.trans (Ψ.trans Χ) :=
  (rfl)

@[simp]
theorem self_trans_symm (Φ : 𝒜.Iso 𝒜') : Φ.trans Φ.symm = refl 𝒜 := by
  ext <;> simp

@[simp]
theorem symm_trans_self (Φ : 𝒜.Iso 𝒜') : Φ.symm.trans Φ = refl 𝒜' := by
  ext <;> simp

/-- The regular footprint $`V_I` of {lean}`𝒜` lies in that of an isomorphic atlas. -/
theorem footprint_subset (Φ : 𝒜.Iso 𝒜') (I : Finset A) : 𝒜.footprint I ⊆ 𝒜'.footprint I := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := 𝒜.mem_footprint.1 hy
  refine 𝒜'.mem_footprint.2 ⟨⟨Φ.thickeningHomeomorph I x,
    Φ.thickeningHomeomorph_mem_kuranishiZeroSet_iff.2 x.property⟩,
    (Φ.thickeningHomeomorph_mem_regLocus_iff I x).2 hx, ?_⟩
  rw [Φ.footprintMap_thickeningHomeomorph_mk, Φ.baseHomeomorph_thickeningHomeomorph]

/-- *Isomorphic atlases have the same regular footprints*: $`V'_I = V_I \subseteq X`. -/
theorem footprint_eq (Φ : 𝒜.Iso 𝒜') (I : Finset A) : 𝒜'.footprint I = 𝒜.footprint I :=
  (Φ.symm.footprint_subset I).antisymm (Φ.footprint_subset I)

/-- Footprints $`V_{s i}` that cover {lean}`X` for {lean}`𝒜` cover {lean}`X` for an isomorphic
atlas. -/
theorem iUnion_footprint_eq_univ (Φ : 𝒜.Iso 𝒜') {ι : Type*} {s : ι → Finset A}
    (h : ⋃ i, 𝒜.footprint (s i) = univ) : ⋃ i, 𝒜'.footprint (s i) = univ := by
  simpa only [Φ.footprint_eq] using h

end Iso

end TauCeti.ImplicitAtlas.Core
