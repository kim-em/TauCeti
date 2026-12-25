/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change and Galois action on finite adelic unitary groups

For CM fields $`K`, $`L`, a ring homomorphism $`\mathbb{A}_f(K) \to \mathbb{A}_f(L)` commuting with
complex conjugation maps $`G_f(K) = U(1_n)(\mathbb{A}_f(K))`
({name}`TauCeti.finiteAdelicUnitaryGroup`) to $`G_f(L)` entry by entry
({name}`TauCeti.finiteAdelicUnitaryGroup.map`, with the transport
{name}`TauCeti.finiteAdelicUnitaryGroup.mapEquiv` along field isomorphisms). Transport of finite
adeles along field isomorphisms and their extension along $`L / K` commute with conjugation, giving
the action of $`\operatorname{Gal}(L/K)` on $`G_f(L)` and the base change $`bc : G_f(K) \to G_f(L)`,
which carries elements supported on a set $`S` of places of $`K` to elements supported on the places
of $`L` above $`S` ({name}`IsDedekindDomain.HeightOneSpectrum.primesAbove`).

## Main definitions

* {forward}`TauCeti.finiteAdelicUnitaryGroup.galoisAction` (explicit arguments $`K` and
  $`\iota`): the action of $`\operatorname{Gal}(L/K)` on $`G_f(L)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.baseChange` (explicit arguments $`K`, $`L` and
  $`\iota`): the base change $`G_f(K) \to G_f(L)`.

## Main results

* {forward}`TauCeti.finiteAdelicUnitaryGroup.proj_baseChange`: the components at a finite place;
  {forward}`TauCeti.finiteAdelicUnitaryGroup.baseChange_injective`: base change is injective.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.baseChange_self`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.baseChange_comp_baseChange`: the identity and tower
  laws.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.galoisAction_baseChange`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.mapEquiv_baseChange`: $`\operatorname{Gal}(L/K)` fixes
  base change; {forward}`TauCeti.finiteAdelicUnitaryGroup.continuous_galoisAction`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.baseChange_mem_integralAdelicUnitaryGroup_iff`,
  {forward}`TauCeti.finiteAdelicUnitaryGroup.baseChange_mem_supportedOn_iff`: integrality and
  supports are preserved and reflected.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
[src/Lib/GaloisRep/BaseChange/Defs.lean][Defs] (the source's base-change map on $`G_f`, the source's
Galois action on $`G_f`) and
[src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean][CommutingHeckeFamilies] (the source's
lemma computing the Galois action at a place, the source's lemma computing the base change at a
place, the source's continuity lemma for the base change, the source's lemma that the base change
preserves the standard level, the source's lemma that the base change preserves support).

[Defs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/Defs.lean
[CommutingHeckeFamilies]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/CommutingHeckeFamilies.lean
-/

public section
noncomputable section

open NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open Matrix (GeneralLinearGroup)
open scoped NumberField.AdeleRing

namespace TauCeti

variable {K L : Type*} [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L]
  [IsCMField L] {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace finiteAdelicUnitaryGroup

variable (K ι) in
/-- The action of $`\operatorname{Gal}(L/K)` on $`G_f(L)`, entry by entry: $`\sigma` acts by
transport along $`\sigma`. -/
def galoisAction [Algebra K L] : (L ≃ₐ[K] L) →* MulAut (finiteAdelicUnitaryGroup L ι) where
  toFun σ := mapEquiv ι σ.toRingEquiv
  -- By definition, `1` is `refl` and `σ * τ` is `τ.trans σ` in both `L ≃ₐ[K] L` and `MulAut`.
  map_one' := mapEquiv_refl L ι
  map_mul' σ τ := (mapEquiv_trans τ.toRingEquiv σ.toRingEquiv).symm

omit [NumberField K] [IsCMField K] in
/-- $`\sigma \in \operatorname{Gal}(L/K)` acts on $`G_f(L)` by transport along {lean}`σ`. -/
@[simp]
theorem galoisAction_apply [Algebra K L] (σ : L ≃ₐ[K] L) (g : finiteAdelicUnitaryGroup L ι) :
    galoisAction K ι σ g = mapEquiv ι σ.toRingEquiv g :=
  (rfl)

omit [NumberField K] [IsCMField K] in
/-- Each $`\sigma \in \operatorname{Gal}(L/K)` acts continuously on $`G_f(L)`. -/
theorem continuous_galoisAction [Algebra K L] (σ : L ≃ₐ[K] L) :
    Continuous (galoisAction K ι σ) :=
  continuous_mapEquiv σ.toRingEquiv

end finiteAdelicUnitaryGroup

open finiteAdelicUnitaryGroup

section BaseChange

variable [Algebra K L]

variable (K L ι) in
/-- The *base change* $`G_f(K) \to G_f(L)` for an extension $`L / K` of CM fields, induced by the
extension of finite adeles. -/
def finiteAdelicUnitaryGroup.baseChange :
    finiteAdelicUnitaryGroup K ι →* finiteAdelicUnitaryGroup L ι :=
  map ι (finiteAdeleExtension (𝓞 K) K (𝓞 L) L) (finiteAdeleExtension_star K L)

/-- As an invertible matrix, the base change of {lean}`g` is {lean}`g` with the extension of finite
adeles applied to its entries. -/
@[simp]
theorem finiteAdelicUnitaryGroup.coe_baseChange (g : finiteAdelicUnitaryGroup K ι) :
    (baseChange K L ι g : GL ι 𝔸ᶠ[L]) =
      GeneralLinearGroup.map (finiteAdeleExtension (𝓞 K) K (𝓞 L) L) (g : GL ι 𝔸ᶠ[K]) :=
  coe_map _ _ _

omit [Algebra K L] in
/-- Base change along the trivial extension $`K / K` is the identity. -/
@[simp]
theorem finiteAdelicUnitaryGroup.baseChange_self : baseChange K K ι = MonoidHom.id _ :=
  MonoidHom.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by
    simp only [coe_baseChange, GeneralLinearGroup.map_apply, MonoidHom.id_apply]
    -- The algebra `𝓞 K → 𝓞 K` induced by `Algebra.id K` is the identity algebra, which is the
    -- one `finiteAdeleExtension_self` is stated for, up to unfolding instances.
    exact RingHom.congr_fun (finiteAdeleExtension_self (𝓞 K) K) _

/-- *Base change in a tower* $`K \subseteq L \subseteq M`: base change to {lean}`L` and then to
{lean}`M` is base change to {lean}`M`. -/
@[simp]
theorem finiteAdelicUnitaryGroup.baseChange_comp_baseChange {M : Type*} [Field M]
    [NumberField M] [IsCMField M] [Algebra L M] [Algebra K M] [IsScalarTower K L M] :
    (baseChange L M ι).comp (baseChange K L ι) = baseChange K M ι :=
  MonoidHom.ext fun g ↦ Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by
    simpa only [MonoidHom.comp_apply, coe_baseChange, GeneralLinearGroup.map_apply,
      RingHom.comp_apply] using
      RingHom.congr_fun (finiteAdeleExtension_comp (𝓞 K) K (𝓞 L) L (𝓞 M) M) _

/-- Base change is continuous. -/
theorem finiteAdelicUnitaryGroup.continuous_baseChange : Continuous (baseChange K L ι) :=
  continuous_map (continuous_finiteAdeleExtension (𝓞 K) K (𝓞 L) L)

/-- Base change is injective. -/
theorem finiteAdelicUnitaryGroup.baseChange_injective :
    Function.Injective (baseChange K L ι) := fun g g' h ↦
  Subtype.ext <| Matrix.GeneralLinearGroup.map_injective (finiteAdeleExtension_injective K L) <| by
    simpa only [coe_baseChange] using congrArg Subtype.val h

/-- *Base change at a place.* The component of the base change of {lean}`g` at a finite place
{lean}`w` of {lean}`L` is the image of the component of {lean}`g` at the place $`v` of {lean}`K`
below {lean}`w` under $`K_v \to L_w`. -/
@[simp]
theorem finiteAdelicUnitaryGroup.proj_baseChange (g : finiteAdelicUnitaryGroup K ι)
    (w : HeightOneSpectrum (𝓞 L)) :
    proj L ι w (baseChange K L ι g) =
      GeneralLinearGroup.map (adicCompletionExtension K L (w.under (𝓞 K)) w)
        (proj K ι (w.under (𝓞 K)) g) :=
  GeneralLinearGroup.ext fun i j ↦ by simp

/-- $`\operatorname{Gal}(L/K)` fixes the base change of every element of $`G_f(K)`. -/
theorem finiteAdelicUnitaryGroup.galoisAction_baseChange (σ : L ≃ₐ[K] L)
    (g : finiteAdelicUnitaryGroup K ι) :
    galoisAction K ι σ (baseChange K L ι g) = baseChange K L ι g :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by
    simpa only [galoisAction_apply, coe_mapEquiv, coe_baseChange, finiteAdeleGaloisAction_apply,
      GeneralLinearGroup.map_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using
      finiteAdeleGaloisAction_finiteAdeleExtension K L σ ((g : GL ι 𝔸ᶠ[K]) i j)

/-- $`\operatorname{Gal}(L/K)` fixes base change, in the form
$`\operatorname{mapEquiv}(\iota, \sigma)` that {name}`galoisAction_apply` produces. -/
@[simp]
theorem finiteAdelicUnitaryGroup.mapEquiv_baseChange (σ : L ≃ₐ[K] L)
    (g : finiteAdelicUnitaryGroup K ι) :
    mapEquiv ι σ.toRingEquiv (baseChange K L ι g) = baseChange K L ι g :=
  (galoisAction_apply σ (baseChange K L ι g)).symm.trans (galoisAction_baseChange σ g)

/-- An element of $`G_f(K)` lies in the integral subgroup $`K_0` exactly when its base change lies
in the integral subgroup $`K_0` of $`G_f(L)`. -/
@[simp]
theorem finiteAdelicUnitaryGroup.baseChange_mem_integralAdelicUnitaryGroup_iff
    {g : finiteAdelicUnitaryGroup K ι} :
    baseChange K L ι g ∈ integralAdelicUnitaryGroup L ι ↔ g ∈ integralAdelicUnitaryGroup K ι := by
  simp only [mem_integralAdelicUnitaryGroup_iff, coe_baseChange, GeneralLinearGroup.map_apply,
    finiteAdeleExtension_mem_integralAdeles_iff]

/-- Base change maps the elements supported on a set {lean}`S` of finite places of {lean}`K` to
elements supported on the places of {lean}`L` above {lean}`S`. -/
theorem finiteAdelicUnitaryGroup.baseChange_mem_supportedOn {S : Set (HeightOneSpectrum (𝓞 K))}
    {g : finiteAdelicUnitaryGroup K ι} (hg : g ∈ supportedOn K ι S) :
    baseChange K L ι g ∈ supportedOn L ι (primesAbove (𝓞 K) (𝓞 L) S) := by
  rw [mem_supportedOn_iff] at hg ⊢
  intro w hw
  rw [proj_baseChange, hg _ ((mem_primesAbove_iff ..).not.1 hw), map_one]

/-- An element of $`G_f(K)` is supported on a set {lean}`S` of finite places of {lean}`K` exactly
when its base change is supported on the places of {lean}`L` above {lean}`S`. -/
theorem finiteAdelicUnitaryGroup.baseChange_mem_supportedOn_iff
    {S : Set (HeightOneSpectrum (𝓞 K))} {g : finiteAdelicUnitaryGroup K ι} :
    baseChange K L ι g ∈ supportedOn L ι (primesAbove (𝓞 K) (𝓞 L) S) ↔ g ∈ supportedOn K ι S := by
  refine ⟨fun h ↦ ?_, baseChange_mem_supportedOn⟩
  rw [mem_supportedOn_iff] at h ⊢
  intro v hv
  -- Lift `v` to a place `w` of `L`; the local matrix map at `w` is injective.
  obtain ⟨w, rfl⟩ := under_surjective (𝓞 K) (𝓞 L) v
  have hw := h w ((mem_primesAbove_iff ..).not.2 hv)
  rw [proj_baseChange] at hw
  refine Matrix.GeneralLinearGroup.map_injective
    (adicCompletionExtension K L (w.under (𝓞 K)) w).injective ?_
  simpa only [map_one] using hw

end BaseChange

end TauCeti
