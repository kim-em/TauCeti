/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Restrict
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Sheaf
public import TauCeti.Topology.Sheaves.Adapted
public import TauCeti.Topology.Spectral.LocallySpectral
import scripts.DocRoles

set_option doc.verso true

/-!
# Pre-adic spaces: locally affinoid objects of $`\mathcal{V}^{\mathrm{pre}}`

An open subset $`U` of an object $`X` of $`\mathcal{V}^{\mathrm{pre}}` is an _open affinoid
subspace_ if $`X` restricted to $`U` is an affinoid pre-adic space. $`X` is _locally affinoid_ if
its open affinoid subspaces cover it. Wedhorn's pre-adic spaces are the locally affinoid objects
whose structure presheaf is adapted to the open affinoid subspaces: on every open $`V`, the presheaf
is the limit of its values on the open affinoid subspaces contained in $`V`. Their full subcategory
of $`\mathcal{V}^{\mathrm{pre}}` is Wedhorn's category $`(\mathrm{PreAd})`, here
{forward}`TauCeti.WedhornPreAdicSpace`.

Adaptedness is what lets the sheaf condition on an object of $`\mathcal{V}^{\mathrm{pre}}` be
checked on its open affinoid subspaces alone, once those form a basis of the topology: an object
whose open affinoid subspaces form a basis, whose presheaf is adapted to them and is a sheaf on
them, for the topology restricted to them, is sheafy. That the open affinoid subspaces of a locally
affinoid object form a basis is not proved here, so the basis is a hypothesis of
{forward (full := TauCeti.PreAdicSpace.isSheafy_of_isAdapted_of_isSheaf_affinoidOpens)}`isSheafy_of_isAdapted_of_isSheaf_affinoidOpens`.
Applied to a pre-adic space, whose presheaf is adapted by definition, this is the mechanism behind
Wedhorn's Remark 8.27, which produces adic spaces from pre-adic spaces covered by sheafy affinoids.

Conversely, a sheaf is adapted to every basis, so a sheafy object of $`\mathcal{V}^{\mathrm{pre}}`
whose open affinoid subspaces form a basis is pre-adic. This is the remark following Wedhorn's
Definition 8.22 that every adic space is a pre-adic space: adic spaces are the sheafy pre-adic
spaces.

Affinoid pre-adic spaces are locally affinoid, and being locally affinoid is invariant under
isomorphism in $`\mathcal{V}^{\mathrm{pre}}`, since an isomorphism carries the restriction to an
open isomorphically onto the restriction to its image ({name}`TauCeti.PreAdicSpace.restrictIso`).
This transport works for the opens on which the restriction satisfies any isomorphism-closed object
property $`P` ({name}`TauCeti.PreAdicSpace.propOpens`, with the restriction API); the open affinoid
subspaces are the case {forward_lean (ns := TauCeti.PreAdicSpace.isPreAdic)}`P = isAffinoid`.

## Main definitions

* {forward}`TauCeti.PreAdicSpace.affinoidOpens`: the open affinoid subspaces of an object of
  $`\mathcal{V}^{\mathrm{pre}}`.
* {forward}`TauCeti.PreAdicSpace.isLocallyAffinoid`: the locally affinoid objects of
  $`\mathcal{V}^{\mathrm{pre}}`.
* {forward}`TauCeti.PreAdicSpace.isPreAdic`: Wedhorn's pre-adic spaces.
* {forward}`TauCeti.WedhornPreAdicSpace`: Wedhorn's category $`(\mathrm{PreAd})`, the full
  subcategory of $`\mathcal{V}^{\mathrm{pre}}` of pre-adic spaces.

## Main results

* {forward}`TauCeti.PreAdicSpace.isLocallyAffinoid_of_isAffinoid`: affinoid pre-adic spaces are
  locally affinoid.
* {forward}`TauCeti.PreAdicSpace.isLocallyAffinoid.isLocallySpectralSpace`: the underlying space of
  a locally affinoid object is locally spectral.
* {forward}`TauCeti.PreAdicSpace.isSheafy_of_isAdapted_of_isSheaf_affinoidOpens`: an object of
  $`\mathcal{V}^{\mathrm{pre}}` whose open affinoid subspaces form a basis and whose presheaf is
  adapted to them and a sheaf on them is sheafy.
* {forward}`TauCeti.PreAdicSpace.isPreAdic_of_isSheafy`: a sheafy object of
  $`\mathcal{V}^{\mathrm{pre}}` whose open affinoid subspaces form a basis is pre-adic.
* {forward}`TauCeti.PreAdicSpace.isLocallyAffinoid.instIsClosedUnderIsomorphisms`,
  {forward}`TauCeti.PreAdicSpace.isPreAdic.instIsClosedUnderIsomorphisms`: being locally affinoid,
  and being pre-adic, are invariant under isomorphism.

## References

* T. Wedhorn, _Adic Spaces_, arXiv:1910.05934v1, Remark and Definition 8.9, Remark and
  Definition 8.10, Definition 8.22, and Remark 8.27.
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti

universe u

namespace PreAdicSpace

variable (X : PreAdicSpace.{u})

/-! ### Open affinoid subspaces and locally affinoid objects -/

/-- The open affinoid subspaces of an object {lean}`X` of $`\mathcal{V}^{\mathrm{pre}}`: the opens
$`U` such that {lean}`X` restricted to $`U` is an affinoid pre-adic space. -/
abbrev affinoidOpens : Set (Opens X) :=
  X.propOpens isAffinoid

/-- An object of $`\mathcal{V}^{\mathrm{pre}}` is locally affinoid when its open affinoid subspaces
cover it. -/
@[expose] def isLocallyAffinoid : ObjectProperty PreAdicSpace.{u} :=
  fun X ↦ ∀ x : X, ∃ U ∈ X.affinoidOpens, x ∈ U

/-- {lean}`X` is locally affinoid exactly when the union of its open affinoid subspaces is
{lean}`X`. -/
theorem isLocallyAffinoid_iff_sSup_eq_top : isLocallyAffinoid X ↔ sSup X.affinoidOpens = ⊤ := by
  refine ⟨fun h ↦ SetLike.ext fun x ↦ ?_, fun h x ↦ Opens.mem_sSup.mp ?_⟩
  · simpa [Opens.mem_sSup] using h x
  · rw [h]
    exact Opens.mem_top x

variable {X} in
/-- An open affinoid subspace is quasi-compact: its underlying space is spectral. -/
theorem isCompact_of_mem_affinoidOpens {U : Opens X} (hU : U ∈ X.affinoidOpens) :
    IsCompact (U : Set X) :=
  isCompact_iff_compactSpace.mpr
    (spectralSpace_of_isAffinoid ((mem_propOpens_iff _).mp hU)).toCompactSpace

/-- *A locally affinoid object of $`\mathcal{V}^{\mathrm{pre}}` is locally spectral*: every point
lies in an open affinoid subspace, whose underlying space is spectral. -/
theorem isLocallyAffinoid.isLocallySpectralSpace {X : PreAdicSpace.{u}}
    (hX : isLocallyAffinoid X) : IsLocallySpectralSpace X :=
  isLocallySpectralSpace_iff.mpr fun x ↦
    let ⟨U, hU, hxU⟩ := hX x
    ⟨U, U.isOpen, hxU, spectralSpace_of_isAffinoid ((mem_propOpens_iff _).mp hU)⟩

/-- For a locally affinoid object {lean}`X`, the indexed supremum of its open affinoid subspaces is
{lean}`(⊤ : Opens X)`. -/
theorem isLocallyAffinoid.iSup_affinoidOpens_eq_top {X : PreAdicSpace.{u}}
    (hX : isLocallyAffinoid X) : ⨆ O : X.affinoidOpens, O.val = ⊤ :=
  (sSup_eq_iSup' _).symm.trans ((isLocallyAffinoid_iff_sSup_eq_top X).mp hX)

/-- Affinoid pre-adic spaces are locally affinoid. -/
theorem isLocallyAffinoid_of_isAffinoid {X : PreAdicSpace.{u}} (hX : isAffinoid X) :
    isLocallyAffinoid X :=
  fun _ ↦ ⟨⊤, (top_mem_propOpens_iff X isAffinoid).mpr hX, trivial⟩

/-- An object of $`\mathcal{V}^{\mathrm{pre}}` whose open affinoid subspaces form a basis is locally
affinoid. -/
theorem isLocallyAffinoid_of_isBasis_affinoidOpens {X : PreAdicSpace.{u}}
    (hB : Opens.IsBasis X.affinoidOpens) : isLocallyAffinoid X :=
  exists_mem_propOpens_of_isBasis hB

/-- Being locally affinoid is invariant under isomorphism in $`\mathcal{V}^{\mathrm{pre}}`. -/
instance isLocallyAffinoid.instIsClosedUnderIsomorphisms :
    isLocallyAffinoid.{u}.IsClosedUnderIsomorphisms where
  of_iso e hX := exists_mem_propOpens_of_iso isAffinoid e.symm hX

/-! ### Pre-adic spaces -/

/-- Wedhorn's pre-adic spaces: the locally affinoid objects of $`\mathcal{V}^{\mathrm{pre}}` whose
structure presheaf is adapted to the open affinoid subspaces, in the sense that on every open $`V`
it is the limit of its values on the open affinoid subspaces contained in $`V`. Their full
subcategory of $`\mathcal{V}^{\mathrm{pre}}` is Wedhorn's category $`(\mathrm{PreAd})`,
{forward}`TauCeti.WedhornPreAdicSpace`. -/
@[expose] def isPreAdic : ObjectProperty PreAdicSpace.{u} :=
  fun X ↦ isLocallyAffinoid X ∧ X.toPresheafedSpace.presheaf.IsAdapted X.affinoidOpens

theorem isPreAdic.isLocallyAffinoid {X : PreAdicSpace.{u}} (h : isPreAdic X) :
    isLocallyAffinoid X :=
  h.1

theorem isPreAdic.isAdapted {X : PreAdicSpace.{u}} (h : isPreAdic X) :
    X.toPresheafedSpace.presheaf.IsAdapted X.affinoidOpens :=
  h.2

/-- Being pre-adic is invariant under isomorphism in $`\mathcal{V}^{\mathrm{pre}}`: an isomorphism
$`e : X \cong Y` is a homeomorphism identifying the structure presheaves, and it matches the open
affinoid subspaces of $`X` and $`Y`, so adaptedness is transported along it. -/
instance isPreAdic.instIsClosedUnderIsomorphisms : isPreAdic.{u}.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    -- inside `isPreAdic.*`, the bare name `isLocallyAffinoid` is the accessor above
    refine ⟨ObjectProperty.prop_of_iso PreAdicSpace.isLocallyAffinoid e hX.isLocallyAffinoid, ?_⟩
    -- `X.presheaf` is adapted to the open affinoid subspaces of `X`, so its pushforward along the
    -- homeomorphism `e.hom.base` is adapted to the opens of `Y` whose preimages are open affinoid
    -- subspaces of `X`, which are the open affinoid subspaces of `Y`; `e.hom.c` identifies
    -- `Y.presheaf` with that pushforward. The two isomorphism hypotheses are those of `e.hom` as a
    -- morphism of presheafed spaces, which makes `e.hom.c` an isomorphism
    -- (`PresheafedSpace.c_isIso_of_iso`), and as a continuous map; both are the images of `e`
    -- under the forgetful functors, whose `map`s are `Hom.toHom` and `Hom.base` by definition
    have : IsIso (C := AlgebraicGeometry.PresheafedSpace CompleteSeparatedTopCommRingCat.{u})
        e.hom.toHom :=
      inferInstanceAs (IsIso (forgetToPresheafedSpace.map e.hom))
    have : IsIso e.hom.base := inferInstanceAs (IsIso (forgetToTop.map e.hom))
    have h := (hX.isAdapted.pushforward_of_iso (asIso e.hom.base)).of_iso (asIso e.hom.c).symm
    -- `(asIso e.hom.base).hom` is `e.hom.base`, and `U ∈ g ⁻¹' S` is `g U ∈ S`, by definition
    exact h.mono fun U hU ↦ (map_hom_base_mem_propOpens_iff isAffinoid e).mp hU

/-- *The sheaf condition on the open affinoid subspaces suffices for an adapted presheaf.* If the
open affinoid subspaces of {lean}`X` form a basis and the structure presheaf is adapted to them and
is a sheaf on them, for the topology restricted to them, then it is a sheaf. For a pre-adic space
$`h : \operatorname{isPreAdic}(X)`, the adaptedness hypothesis is {name}`isPreAdic.isAdapted`
applied to $`h`; this is the mechanism of Wedhorn's Remark 8.27, which makes a pre-adic space
covered by sheafy affinoids an adic space. -/
theorem isSheafy_of_isAdapted_of_isSheaf_affinoidOpens {X : PreAdicSpace.{u}}
    (hB : Opens.IsBasis X.affinoidOpens)
    (hA : X.toPresheafedSpace.presheaf.IsAdapted X.affinoidOpens)
    (hs : Presheaf.IsSheaf
      ((inducedFunctor (Subtype.val : X.affinoidOpens → Opens X)).restrictedTopology
        (Opens.grothendieckTopology X))
      ((inducedFunctor (Subtype.val : X.affinoidOpens → Opens X)).op ⋙
        X.toPresheafedSpace.presheaf)) :
    isSheafy X :=
  TopCat.Presheaf.isSheaf_of_isAdapted_of_isSheaf_restrictedTopology _ _ hB hA hs

/-- *A sheafy object whose open affinoid subspaces form a basis is pre-adic.* Its structure
presheaf is a sheaf of complete separated topological rings, a category with all small limits, so
it is adapted to the basis of open affinoid subspaces. This is the remark following Wedhorn's
Definition 8.22: an adic space, being a sheafy object covered by affinoid adic spaces, is a
pre-adic space. -/
theorem isPreAdic_of_isSheafy {X : PreAdicSpace.{u}} (hB : Opens.IsBasis X.affinoidOpens)
    (hX : isSheafy X) : isPreAdic X :=
  ⟨isLocallyAffinoid_of_isBasis_affinoidOpens hB, hX.isAdapted hB⟩

/-- *For an object of $`\mathcal{V}^{\mathrm{pre}}` whose open affinoid subspaces form a basis,
being sheafy is being pre-adic with a structure presheaf that is a sheaf on the open affinoid
subspaces*, for the topology restricted to them. Together with
{name}`isSheafy_of_isAdapted_of_isSheaf_affinoidOpens`, this is how the sheaf condition on an adic
space is checked affinoid-locally. -/
theorem isSheafy_iff_isPreAdic_and_isSheaf_affinoidOpens {X : PreAdicSpace.{u}}
    (hB : Opens.IsBasis X.affinoidOpens) :
    isSheafy X ↔ isPreAdic X ∧ Presheaf.IsSheaf
      ((inducedFunctor (Subtype.val : X.affinoidOpens → Opens X)).restrictedTopology
        (Opens.grothendieckTopology X))
      ((inducedFunctor (Subtype.val : X.affinoidOpens → Opens X)).op ⋙
        X.toPresheafedSpace.presheaf) :=
  ⟨fun h ↦ ⟨isPreAdic_of_isSheafy hB h, h.isSheaf_restrictedTopology hB⟩,
    fun h ↦ isSheafy_of_isAdapted_of_isSheaf_affinoidOpens hB h.1.isAdapted h.2⟩

end PreAdicSpace

/-- Wedhorn's category $`(\mathrm{PreAd})` of pre-adic spaces: the full subcategory of
$`\mathcal{V}^{\mathrm{pre}}` whose objects are the locally affinoid objects with structure presheaf
adapted to their open affinoid subspaces ({name}`PreAdicSpace.isPreAdic`). -/
abbrev WedhornPreAdicSpace : Type (u + 1) :=
  PreAdicSpace.isPreAdic.{u}.FullSubcategory

end TauCeti

end
