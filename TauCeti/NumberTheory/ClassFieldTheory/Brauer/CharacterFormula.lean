/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Formation
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.OpenSubgroup
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Character
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.FieldArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CarryCocycle
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
import scripts.DocRoles

set_option doc.verso true

/-!
# The character formula on carry classes

Let $`K` be a field with absolute Galois group $`G_K = \operatorname{Gal}(K^s/K)`, let
$`\chi : G_K \to \mathbb{Q}/\mathbb{Z}` be a character with open kernel and $`a \in K^x`. The carry
cocycle {name}`TauCeti.ContCohomology.characterCarryCocycle` of $`\chi` and $`a` represents the
Brauer class usually written $`a \cup \delta\chi`. This file proves the *character formula* for it:
for a class formation on the units formation of $`K` whose invariant on every layer is a map
$`\iota : \operatorname{Br} K \to \mathbb{Q}/\mathbb{Z}` after inflation,

```
ι (a ∪ δχ) = χ (Art a),
```

where $`\operatorname{Art}` is the Artin map of the class formation
({forward (full := TauCeti.ClassFieldTheory.ClassFormation.apply_characterCarryCocycle_of_mk_eq_fieldArtinMap)}`ClassFormation.apply_characterCarryCocycle_of_mk_eq_fieldArtinMap`).
For a nonarchimedean local field this is
$`\operatorname{inv}_K(a \cup \delta\chi) = \chi(\operatorname{Art}_K(a))` for the local invariant
{forward_lean (ns := TauCeti.ClassFieldTheory.ClassFormation)}`invMap` and the absolute local Artin
map {forward_lean (ns := TauCeti.ClassFieldTheory)}`artinMap`
({forward (full := TauCeti.ClassFieldTheory.invMap_characterCarryCocycle_of_mk_eq_artinMap)}`invMap_characterCarryCocycle_of_mk_eq_artinMap`),
with no hypothesis on the ramification of $`\chi`; at an infinite place it is the same formula for
the archimedean invariant {forward}`TauCeti.ClassFieldTheory.infiniteInvMap` and Artin map
{forward}`TauCeti.ClassFieldTheory.infiniteArtinAt`
({forward (full := TauCeti.ClassFieldTheory.infiniteInvMap_characterCarryCocycle_of_mk_eq_infiniteArtinAt)}`infiniteInvMap_characterCarryCocycle_of_mk_eq_infiniteArtinAt`).

The local formula holds on every open subgroup $`H` of $`G_K`, read by its invariant
{forward_lean (ns := TauCeti.ClassFieldTheory.ClassFormation)}`subgroupInvMap`, the local invariant
of its corestriction to $`G_K`. Such a subgroup is the subgroup $`\operatorname{Gal}(K^s/\sigma(L))`
fixing the image of a finite extension $`L/K` under a $`K`-embedding $`\sigma : L \to K^s`, and for
a character $`\psi` of it and $`b \in L^x`,

```
inv_H (σ b ∪ δψ) = ψ (Art_L b),
```

the Artin symbol being read in $`H` along $`G_L \simeq \operatorname{Gal}(K^s/\sigma(L))`
({forward (full := TauCeti.ClassFieldTheory.subgroupInvMap_characterCarryCocycle_of_mk_eq_artinMap)}`subgroupInvMap_characterCarryCocycle_of_mk_eq_artinMap`).
Since the local Artin symbols are dense in $`G_L^{ab}`, every value of $`\psi` is the invariant of a
carry class of $`\psi`
({forward (full := TauCeti.ClassFieldTheory.exists_subgroupInvMap_characterCarryCocycle_eq)}`exists_subgroupInvMap_characterCarryCocycle_eq`).
These evaluate the summands of the Mackey formula for the invariant of a corestricted idele class
({name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Global.CorestrictionLocalization")}`TauCeti.ClassFieldTheory.invMap_ideleBrLocalization_explicitCor2`)
on carry classes: by naturality ({name}`TauCeti.ContCohomology.explicitMap2_characterCarryCocycle`),
each summand is the invariant of a carry class over an open subgroup of a local absolute Galois
group.

The proof compares the carry class with the class $`a_0 \cup \delta\chi` in the character formula
{name (full := TauCeti.ClassFieldTheory.ClassFormation.character_artinMap)}`ClassFormation.character_artinMap`
of a finite layer. On the layer $`V \triangleleft G_K` of an open normal subgroup $`V` on which
$`\chi` vanishes, the cup product $`a_0 \cup \delta\chi` is represented by the carry cocycle of the
character of $`G_K / V` induced by $`\chi`
({name}`TauCeti.ClassFieldTheory.NormalLayer.artinCharacterCup_groundLevelEquiv_eq_H2π`), whose
inflation to $`G_K` is the carry cocycle of $`\chi`
({forward (full := TauCeti.ClassFieldTheory.brInfl_artinCharacterCup)}`brInfl_artinCharacterCup`).

These are the local factors of a sum of local invariants of a global carry class: the global class
localizes to the carry classes of the restricted characters
({name (scope := "TauCeti.NumberTheory.ClassFieldTheory.Global.CharacterCarry")}`TauCeti.ClassFieldTheory.ideleBrLocalization_characterCarryCocycle`),
and the character formula turns the sum of their invariants into the value of the character on a
product of local Artin symbols.

## Main results

* {forward}`TauCeti.ClassFieldTheory.brInfl_artinCharacterCup`: on the layer of an open normal
  subgroup, the inflation of $`a_0 \cup \delta\chi` is the carry class of the character read on
  $`G_K`.
* {forward}`TauCeti.ClassFieldTheory.ClassFormation.apply_characterCarryCocycle_of_mk_eq_fieldArtinMap`:
  the character formula on carry classes for a class formation on the units formation.
* {forward}`TauCeti.ClassFieldTheory.invMap_characterCarryCocycle_of_mk_eq_artinMap`: the local
  character formula $`\operatorname{inv}_K(a \cup \delta\chi) = \chi(\operatorname{Art}_K(a))`.
* {forward}`TauCeti.ClassFieldTheory.infiniteInvMap_characterCarryCocycle_of_mk_eq_infiniteArtinAt`:
  the archimedean character formula
  $`\operatorname{inv}_w(a \cup \delta\chi) = \chi(\operatorname{Art}_w(a))`.
* {forward}`TauCeti.ClassFieldTheory.subgroupInvMap_characterCarryCocycle_of_mk_eq_artinMap`: the
  local character formula
  $`\operatorname{inv}_H(\sigma(b) \cup \delta\psi) = \psi(\operatorname{Art}_L(b))` on the open
  subgroup $`H = \operatorname{Gal}(K^s/\sigma(L))`.
* {forward}`TauCeti.ClassFieldTheory.exists_subgroupInvMap_characterCarryCocycle_eq`: every value of
  a character of an open subgroup is the invariant of one of its carry classes.

## References

* J.-P. Serre, _Local Fields_, Chapter XI, §3, and Chapter XIV, §1.
* J. S. Milne, _Class Field Theory_, Chapter VII, §8.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory MonoidalCategory NormalLayer ContCohomology

variable {K : Type} [Field K]

/-! ### The carry class on a layer of the units formation -/

section Layer

variable (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))

/-- *The inflation of the Artin character cup is the carry class.* Let {lean}`χ` be a character of
the abelianized Galois group of the layer $`V \triangleleft G_K`, and let
$`\psi : G_K \to \mathbb{Q}/\mathbb{Z}` be the same character read on $`G_K`. Then for $`a \in K^x`
the inflation to {lean}`Br K` of the class $`a_0 \cup \delta\chi` of the character formula is the
Brauer class of the carry cocycle of {lean}`ψ` and {lean}`a`. -/
theorem brInfl_artinCharacterCup
    (χ : Additive (Group.Abelianization (ofOpenNormal V).Gal) →+ AddCircle (1 : ℚ))
    (ψ : Additive (AbsoluteGaloisGroup K) →+ AddCircle (1 : ℚ))
    (hχψ : ∀ g : AbsoluteGaloisGroup K, ψ (.ofMul g) =
      χ (.ofMul (Group.Abelianization.of
        ((galOfOpenNormalEquiv V).symm (g : AbsoluteGaloisGroup K ⧸ V.toSubgroup)))))
    (a : Kˣ) :
    brInfl V ((ofOpenNormal V).artinCharacterCup (unitsFormation K)
        (localGroundEquiv K V (.ofMul a)) χ) =
      -- `ψ` vanishes on the open subgroup `V`, so its kernel is open.
      unitsRepH2Equiv K (characterCarryCocycle ψ
        (AddSubgroup.isOpen_mono (H₁ := V.toSubgroup.toAddSubgroup)
          (fun g hg ↦ by
            rw [AddMonoidHom.mem_ker, ← ofMul_toMul g, hχψ,
              (QuotientGroup.eq_one_iff g.toMul).2 hg]
            simp)
          (V.isOpen.preimage continuous_toMul))
        (baseUnitsEquivInvariants K (.ofMul a)) : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K)) := by
  rw [← LinearEquiv.apply_symm_apply ((ofOpenNormal V).groundLevelEquiv (unitsFormation K))
      (localGroundEquiv K V (.ofMul a)),
    artinCharacterCup_groundLevelEquiv_eq_H2π (ofOpenNormal V) (unitsFormation K)]
  refine brInfl_H2π V _ (characterCarryCocycle ψ _ (baseUnitsEquivInvariants K (.ofMul a)))
    fun g h ↦ ?_
  simp only [characterCarryCocycle_apply, TauCeti.groupCohomology.characterCarryCocycles₂_apply,
    characterCarry_galOfOpenNormalEquiv_symm V χ ψ hχψ g h, AddSubgroupClass.coe_zsmul,
    map_zsmul]
  congr 1
  rw [groundLevelEquiv_symm_apply_coe, localGroundEquiv_apply_coe, AddEquiv.symm_apply_apply]
  exact Additive.toMul.injective (Units.ext (by simp))

end Layer

/-! ### The character formula on carry classes -/

namespace ClassFormation

variable (cf : ClassFormation (unitsFormation K)) (ι : Br K →+ AddCircle (1 : ℚ))

/-- *The character formula on carry classes.* Let {lean}`cf` be a class formation on the units
formation of {lean}`K` whose invariant on the layer of every open normal subgroup $`V` is
$`\iota \circ \operatorname{brInfl}(V)` (see {name}`brInfl`) for a homomorphism
$`\iota : \operatorname{Br} K \to \mathbb{Q}/\mathbb{Z}`. Let
$`\chi : G_K \to \mathbb{Q}/\mathbb{Z}` be a character with open kernel and $`a \in K^\times`. If
$`\sigma \in \operatorname{Gal}(\overline{K}/K)` (with $`\overline{K}` the
{name}`AlgebraicClosure` of $`K`) represents the Artin symbol of $`a`, its image under
{lean}`cf.fieldArtinMap`, then $`\iota(a \cup \delta\chi) = \chi(\sigma)`, where
$`a \cup \delta\chi` is the Brauer class of the carry cocycle of $`\chi` and $`a`. -/
theorem apply_characterCarryCocycle_of_mk_eq_fieldArtinMap
    (hι : ∀ (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
      (x : (ofOpenNormal V).H (unitsFormation K) 2),
      cf.inv (ofOpenNormal V) x = ι (brInfl V x))
    (χ : Additive (AbsoluteGaloisGroup K) →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) (a : Kˣ)
    (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = cf.fieldArtinMap a) :
    ι (unitsRepH2Equiv K (characterCarryCocycle χ hχ (baseUnitsEquivInvariants K (.ofMul a)) :
        H2 (AbsoluteGaloisGroup K) (UnitsCoeff K))) =
      χ (.ofMul (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K)) := by
  -- An open normal subgroup `V` of `G_K` on which `χ` vanishes, and the character `χbar` of the
  -- abelianized Galois group of the layer `V ◁ G_K` that `χ` induces.
  have : T2Space (AbsoluteGaloisGroup K) := krullTopology_t2
  have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hχ.preimage continuous_ofMul) (by simp)
  let χm : AbsoluteGaloisGroup K →* Multiplicative (AddCircle (1 : ℚ)) :=
    AddMonoidHom.toMultiplicativeRight χ
  have hVχ : V.toSubgroup ≤ χm.ker := fun g hg ↦ by
    simpa [χm] using hV hg
  let χbar : Additive (Group.Abelianization (ofOpenNormal V).Gal) →+ AddCircle (1 : ℚ) :=
    MonoidHom.toAdditiveLeft (Group.Abelianization.lift
      ((QuotientGroup.lift V.toSubgroup χm hVχ).comp (galOfOpenNormalEquiv V).toMonoidHom))
  have hχbar (g : AbsoluteGaloisGroup K) : χ (.ofMul g) = χbar (.ofMul (Group.Abelianization.of
      ((galOfOpenNormalEquiv V).symm (g : AbsoluteGaloisGroup K ⧸ V.toSubgroup)))) := by
    simp [χbar, χm]
  -- The character formula of the layer, with the Artin symbol of the layer read off `σ`.
  have hmem : (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K) ∈
      (ofOpenNormal V).ground := by
    simp
  have hsymm : (galOfOpenNormalEquiv V).symm
      (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K ⧸ V.toSubgroup) =
      ((⟨_, hmem⟩ : (ofOpenNormal V).ground) : (ofOpenNormal V).Gal) := by
    rw [MulEquiv.symm_apply_eq, galOfOpenNormalEquiv_mk]
  rw [← brInfl_artinCharacterCup V χbar χ hχbar a, ← hι, character_artinMap,
    ← groundEquivOfOpenNormal_unitsLevelEquiv, ← abelianizationRestrict_absoluteArtinMap,
    absoluteArtinMap_eq_of_mk_eq_fieldArtinMap cf a σ hσ, abelianizationRestrict_mk V ⟨_, hmem⟩,
    ← hsymm, ← hχbar]

end ClassFormation

/-- *The local character formula*
$`\operatorname{inv}_K(a \cup \delta\chi) = \chi(\operatorname{Art}_K(a))`. For a nonarchimedean
local field {lean}`K`, a character $`\chi : G_K \to \mathbb{Q}/\mathbb{Z}` with open kernel and
$`a \in K^x`, if {lean}`σ` in $`\operatorname{Gal}(\operatorname{AlgebraicClosure}(K)/K)` represents
the absolute local Artin symbol {lean}`artinMap K a`, then the local invariant of the Brauer class
of the carry cocycle of {lean}`χ` and {lean}`a` is $`\chi(\sigma)`. -/
theorem invMap_characterCarryCocycle_of_mk_eq_artinMap [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (χ : Additive (AbsoluteGaloisGroup K) →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup K)))) (a : Kˣ)
    (σ : Field.absoluteGaloisGroup K)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K a) :
    invMap K (unitsRepH2Equiv K (characterCarryCocycle χ hχ
        (baseUnitsEquivInvariants K (.ofMul a)) : H2 (AbsoluteGaloisGroup K) (UnitsCoeff K))) =
      χ (.ofMul (absoluteGaloisGroupRestrictEquiv K σ : AbsoluteGaloisGroup K)) :=
  (localClassFormation K).apply_characterCarryCocycle_of_mk_eq_fieldArtinMap (invMap K)
    (localClassFormation_inv K) χ hχ a σ
    (hσ.trans ((artinMap_apply K a).trans ((localClassFormation K).fieldArtinMap_apply a).symm))

/-- *The archimedean character formula*
$`\operatorname{inv}_w(a \cup \delta\chi) = \chi(\operatorname{Art}_w(a))`. For an infinite place
{lean}`w` of a field {lean}`K`, a character $`\chi : G_{K_w} \to \mathbb{Q}/\mathbb{Z}` and
$`a \in K_w^x`, if {lean}`σ` in $`\operatorname{Gal}(\operatorname{AlgebraicClosure}(K_w)/K_w)`
represents the archimedean Artin symbol {lean}`infiniteArtinAt w a`, then the archimedean invariant
of the Brauer class of the carry cocycle of {lean}`χ` and {lean}`a` is $`\chi(\sigma)`. No
hypothesis on {lean}`χ` is needed: $`G_{K_w}` is finite, so the kernel of {lean}`χ` is open. -/
theorem infiniteInvMap_characterCarryCocycle_of_mk_eq_infiniteArtinAt
    (w : NumberField.InfinitePlace K)
    (χ : Additive (AbsoluteGaloisGroup w.Completion) →+ AddCircle (1 : ℚ))
    (a : w.Completionˣ) (σ : Field.absoluteGaloisGroup w.Completion)
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization w.Completion) = infiniteArtinAt w a) :
    infiniteInvMap w (unitsRepH2Equiv w.Completion (characterCarryCocycle χ (isOpen_discrete _)
        (baseUnitsEquivInvariants w.Completion (.ofMul a)) :
          H2 (AbsoluteGaloisGroup w.Completion) (UnitsCoeff w.Completion))) =
      χ (.ofMul (absoluteGaloisGroupRestrictEquiv w.Completion σ :
        AbsoluteGaloisGroup w.Completion)) :=
  (infiniteClassFormation w).apply_characterCarryCocycle_of_mk_eq_fieldArtinMap
    (infiniteInvMap w) (infiniteClassFormation_inv w) χ (isOpen_discrete _) a σ
    (hσ.trans ((infiniteArtinAt_apply w a).trans
      ((infiniteClassFormation w).fieldArtinMap_apply a).symm))

/-! ### Open subgroups of a local absolute Galois group -/

section OpenSubgroup

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- *The local character formula on an open subgroup*
$`\operatorname{inv}_H(\sigma(b) \cup \delta\psi) = \psi(\operatorname{Art}_L(b))`. Let $`L/K` be a
finite extension of nonarchimedean local fields, embedded in $`K^s` by {lean}`σ`, so that
$`H = \operatorname{Gal}(K^s/\sigma(L))` is an open subgroup of $`G_K`. For a character
$`\psi : H \to \mathbb{Q}/\mathbb{Z}` with open kernel and $`b \in L^x`, if {lean}`ρ` in
$`\operatorname{Gal}(\operatorname{AlgebraicClosure}(L)/L)` represents the absolute local Artin
symbol {lean}`artinMap L b`, then the invariant of {name}`H` of the carry class of {lean}`ψ` and of
the invariant {lean}`σ b` is {lean}`ψ` of the image of {lean}`ρ` in {name}`H` along $`G_L \simeq H`.
-/
theorem subgroupInvMap_characterCarryCocycle_of_mk_eq_artinMap {L : Type} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [ValuativeExtension K L] [FiniteDimensional K L] (σ : L →ₐ[K] SeparableClosure K)
    (ψ : Additive ↥σ.fieldRange.fixingSubgroup →+ AddCircle (1 : ℚ))
    (hψ : IsOpen (ψ.ker : Set (Additive ↥σ.fieldRange.fixingSubgroup))) (b : Lˣ)
    (ρ : Field.absoluteGaloisGroup L)
    (hρ : (ρ : Field.absoluteGaloisGroupAbelianization L) = artinMap L b) :
    subgroupInvMap K σ.fieldRange.fixingSubgroup (isOpen_fixingSubgroup_fieldRange K L σ)
        (characterCarryCocycle ψ hψ (embeddedUnitsInvariants K L σ b) :
          H2 ↥σ.fieldRange.fixingSubgroup (UnitsCoeff K)) =
      ψ (.ofMul (absoluteGaloisGroupEquivFixingSubgroup K L σ
        (absoluteGaloisGroupRestrictEquiv L ρ))) := by
  let T := absoluteGaloisGroupEquivFixingSubgroup K L σ
  -- `ψ` read on `G_L` along `T`; its kernel is open.
  let χ : Additive (AbsoluteGaloisGroup L) →+ AddCircle (1 : ℚ) :=
    ψ.comp (T : AbsoluteGaloisGroup L →* ↥σ.fieldRange.fixingSubgroup).toAdditive
  have hχ : IsOpen (χ.ker : Set (Additive (AbsoluteGaloisGroup L))) := by
    rw [← AddMonoidHom.comap_ker, AddSubgroup.coe_comap]
    exact hψ.preimage (continuous_ofMul.comp (T.continuous.comp continuous_toMul))
  have hχψ : χ.comp (T.symm.toContinuousMonoidHom :
      ↥σ.fieldRange.fixingSubgroup →* AbsoluteGaloisGroup L).toAdditive = ψ :=
    AddMonoidHom.ext fun h ↦ by simp [χ]
  -- The carry class over `H` is transported from the carry class over `G_L` of `χ` and `b`.
  have hcarry : (characterCarryCocycle ψ hψ (embeddedUnitsInvariants K L σ b) :
      H2 ↥σ.fieldRange.fixingSubgroup (UnitsCoeff K)) = explicitMap2 _ _ _ _
        (T.symm.toContinuousMonoidHom)
        (unitsCoeffMapSymm K L σ) continuous_of_discreteTopology (unitsCoeffMapSymm_smul K L σ)
        ((unitsRepH2Equiv L).symm (unitsRepH2Equiv L
          (characterCarryCocycle χ hχ (baseUnitsEquivInvariants L (.ofMul b))))) := by
    rw [AddEquiv.symm_apply_apply, explicitMap2_characterCarryCocycle
      T.symm.toContinuousMonoidHom _ _
      (unitsCoeffMapSymm_smul K L σ)]
    congr 2
    · simp only [hχψ]
    · exact Subtype.ext
        ((unitsCoeffMapSymm_coe_baseUnitsEquivInvariants K L σ (.ofMul b)).symm.trans
          (coe_explicitMap0 _ _ _ _ _ _).symm)
  rw [hcarry, subgroupInvMap_explicitMap2,
    invMap_characterCarryCocycle_of_mk_eq_artinMap χ hχ b ρ hρ]
  -- `χ` is `ψ` read along `T`.
  rfl

/-- *Every value of a character of an open subgroup is the invariant of a carry class.* For an open
subgroup {name}`H` of $`G_K`, a character $`\psi : H \to \mathbb{Q}/\mathbb{Z}` with open kernel and
$`h \in H`, some invariant $`b \in ((K^s)^x)^H` has
$`\operatorname{inv}_H(b \cup \delta\psi) = \psi(h)`. -/
theorem exists_subgroupInvMap_characterCarryCocycle_eq (H : Subgroup (AbsoluteGaloisGroup K))
    [H.FiniteIndex] (hH : IsOpen (H : Set (AbsoluteGaloisGroup K)))
    (ψ : Additive H →+ AddCircle (1 : ℚ)) (hψ : IsOpen (ψ.ker : Set (Additive H))) (h : H) :
    ∃ b : H0 H (UnitsCoeff K),
      subgroupInvMap K H hH (characterCarryCocycle ψ hψ b : H2 H (UnitsCoeff K)) =
        ψ (.ofMul h) := by
  -- `H` is the subgroup fixing its fixed field `E`, which is finite over `K`.
  obtain ⟨E, _, rfl⟩ : ∃ E : IntermediateField K (SeparableClosure K),
      FiniteDimensional K E ∧ E.val.fieldRange.fixingSubgroup = H := by
    let U : OpenSubgroup (AbsoluteGaloisGroup K) := ⟨H, hH⟩
    refine ⟨_, finiteDimensional_fixedField_toSubgroup U, ?_⟩
    rw [IntermediateField.fieldRange_val, ← toSubgroup_eq_fixingSubgroup_of_fixedField_eq rfl]
  -- Instance search for these two times out here, first trying the `IntermediateField` instance
  -- `Algebra E X` from `Algebra (SeparableClosure K) X`, so provide the canonical ones directly.
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra'
  let : Module E (SeparableClosure E) := Algebra.toModule
  let T := absoluteGaloisGroupEquivFixingSubgroup K E E.val
  let e := absoluteGaloisGroupRestrictEquiv E
  -- The elements on which `ψ` takes the value `ψ(h)` form an open set, `ψ` being locally constant.
  let S : Set (Field.absoluteGaloisGroup E) := {ρ | ψ (.ofMul (T (e ρ))) = ψ (.ofMul h)}
  have hS : IsOpen S := ((ψ.isLocallyConstant_of_isOpen_ker hψ).comp_continuous
    (continuous_ofMul.comp (T.continuous.comp e.continuous))).isOpen_fiber _
  have hh : e.symm (T.symm h) ∈ S := by simp [S]
  -- The canonical structure of nonarchimedean local field on `E`.
  let _ := algebraicExtensionValuativeRel K E
  let _ := algebraicExtensionNormedFieldTopology K E
  have := finiteExtension_isNonarchimedeanLocalField K E
  have := algebraicExtension_valuativeExtension K E
  obtain ⟨b, ρ, hρS, hρ⟩ := (denseRange_artinMap E).exists_mem_open
    (QuotientGroup.isOpenMap_coe _ hS) ⟨_, Set.mem_image_of_mem _ hh⟩
  exact ⟨embeddedUnitsInvariants K E E.val b,
    (subgroupInvMap_characterCarryCocycle_of_mk_eq_artinMap E.val ψ hψ b ρ hρ).trans hρS⟩

end OpenSubgroup

end TauCeti.ClassFieldTheory
