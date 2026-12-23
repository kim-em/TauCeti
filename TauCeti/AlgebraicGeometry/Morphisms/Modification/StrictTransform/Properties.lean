/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.StrictTransform.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition, closed immersions and flat uniqueness of strict transforms

Let $`f : X \longrightarrow S`, $`\varphi : S' \longrightarrow S` and $`U \subseteq S` open, and let
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`strictTransform f φ U` be the ideal sheaf on
$`X \times_S S'` of the scheme-theoretic closure of the open $`V = X \times_S \varphi^{-1}(U)`
({module}`TauCeti.AlgebraicGeometry.Morphisms.Modification.StrictTransform.Basic`). This file proves
three structural properties of it. None of them assumes $`j : V \longrightarrow X \times_S S'` to be
quasi-compact; the flat uniqueness results assume instead that the inclusion
$`\varphi^{-1}(U) \longrightarrow S'` is quasi-compact.

* *Transitivity.* For a second morphism $`\psi : S'' \longrightarrow S'`, write
  $`Z' \subseteq X \times_S S'` for the strict transform of $`f` along $`\varphi`, viewed as a
  scheme over $`S'`. The strict transform of $`Z' \longrightarrow S'` along $`\psi` with respect to
  $`\varphi^{-1}(U)`, pushed into $`X \times_S S''` along the canonical morphism
  $`Z' \times_{S'} S'' \longrightarrow X \times_S S''`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.strictTransformCompHom)}`strictTransformCompHom`),
  is the strict transform of $`f` along $`\psi \gg \varphi` with respect to $`U`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_comp)}`strictTransform_comp`):
  strict transforms along composites of modifications are computed in stages, the second stage with
  respect to $`\varphi^{-1}(U)`.
* *Closed immersions.* If $`\varphi` is an isomorphism over $`U`, the image of the strict transform
  in $`S'` is the scheme-theoretic closure of $`f^{-1}(U)` mapped to $`S'` through
  $`U \cong \varphi^{-1}(U)`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.map_snd_strictTransform)}`map_snd_strictTransform`).
  For $`f` a closed immersion, so that $`X \times_S S' \longrightarrow S'` is one, the strict
  transform is the inverse image of that closure: it is the closure of $`X \cap U` in $`S'`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_closedImmersion)}`strictTransform_closedImmersion`).
  For the blowup along an ideal sheaf $`I` with $`U` the complement of its centre, the image of the
  strict transform in $`\operatorname{Bl}_I S` is the scheme-theoretic image of the morphism of
  blowups $`\operatorname{Bl}_J X \longrightarrow \operatorname{Bl}_I S`, for $`J` the comap
  ({name}`AlgebraicGeometry.Scheme.IdealSheafData.comap`) of $`I` along $`f`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.map_snd_strictTransform_blowupToBase)}`map_snd_strictTransform_blowupToBase`);
  for $`f` a closed immersion it is the blowup of $`X` along $`X \cap V(I)`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_closedImmersion_blowupToBase)}`strictTransform_closedImmersion_blowupToBase`).
* *Uniqueness of flat closed subschemes.* If $`\varphi^{-1}(U)` is scheme-theoretically dense in
  $`S'` and its inclusion is quasi-compact, a closed subscheme $`Z \subseteq X \times_S S'` which is
  flat over $`S'` and agrees with $`X \times_S S'` over $`\varphi^{-1}(U)` _as closed subschemes_
  (its ideal sheaf pulls back to $`\bot` on $`V`) is the strict transform
  ({forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_unique_of_flat)}`strictTransform_unique_of_flat`).
  The density hypothesis holds when $`S'` is reduced, for instance integral, and $`\varphi^{-1}(U)`
  is topologically dense, as for a modification witness
  ({forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_unique_of_flat_of_dense)}`strictTransform_unique_of_flat_of_dense`);
  the quasi-compactness of the inclusion is still assumed there, also for integral $`S'`. Agreement
  of supports alone does not suffice: for $`X = \operatorname{Spec} k[\varepsilon]/(\varepsilon^2)`
  over $`S = S' = \operatorname{Spec} k` with $`\varphi` the identity, both $`X` and its reduced
  point are flat over $`S'` with the same support, and only $`X` is the strict transform.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.Hom.strictTransformCompHom f φ U ψ`: the canonical closed
  immersion $`Z' \times_{S'} S'' \longrightarrow X \times_S S''`, for $`Z'` the strict transform of
  $`f` along $`\varphi`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.isClosedImmersion_strictTransformCompHom)}`isClosedImmersion_strictTransformCompHom`).

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.strictTransform_comp`: transitivity of strict transforms.
* {forward}`AlgebraicGeometry.Scheme.Hom.map_snd_strictTransform` and
  {forward}`AlgebraicGeometry.Scheme.Hom.strictTransform_closedImmersion`: the strict transform as
  the closure of $`X \cap U` in $`S'`.
* {forward}`AlgebraicGeometry.Scheme.Hom.map_snd_strictTransform_blowupToBase` and
  {forward}`AlgebraicGeometry.Scheme.Hom.strictTransform_closedImmersion_blowupToBase`: along a
  blowup, the strict transform of a closed subscheme is its blowup along the inverse image of the
  centre.
* {forward}`AlgebraicGeometry.Scheme.Hom.strictTransform_unique_of_flat` and
  {forward}`AlgebraicGeometry.Scheme.Hom.strictTransform_unique_of_flat_of_dense`: a flat closed
  subscheme agreeing with $`X \times_S S'` over $`\varphi^{-1}(U)` is the strict transform.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S S' S'' : Scheme.{u}}

variable (f : X ⟶ S) (φ : S' ⟶ S) (U : S.Opens)

section ClosedImmersion

/-- *The image of the strict transform in {lean}`S'`.* If {lean}`φ` is an isomorphism over
{lean}`U`, pushing the strict transform forward along $`X \times_S S' \longrightarrow S'` gives the
scheme-theoretic closure in {lean}`S'` of $`f^{-1}(U)`, mapped to {lean}`S'` through
$`f^{-1}(U) \longrightarrow U \cong \varphi^{-1}(U)`. -/
theorem map_snd_strictTransform (hU : IsIso (φ ∣_ U)) :
    (strictTransform f φ U).map (pullback.snd f φ) =
      (f ∣_ U ≫ inv (φ ∣_ U) ≫ (φ ⁻¹ᵁ U).ι).ker := by
  have := f.isIso_pullbackFst_morphismRestrict φ hU
  have hle : pullback.fst f φ ⁻¹ᵁ f ⁻¹ᵁ U ≤ pullback.snd f φ ⁻¹ᵁ φ ⁻¹ᵁ U := by
    rw [← comp_preimage, ← comp_preimage, pullback.condition]
  have key : (pullback.fst f φ ⁻¹ᵁ f ⁻¹ᵁ U).ι ≫ pullback.snd f φ =
      (pullback.fst f φ ∣_ (f ⁻¹ᵁ U)) ≫ f ∣_ U ≫ inv (φ ∣_ U) ≫ (φ ⁻¹ᵁ U).ι := by
    have key₂ : (pullback.snd f φ).resLE (φ ⁻¹ᵁ U) _ hle =
        (pullback.fst f φ ∣_ (f ⁻¹ᵁ U)) ≫ f ∣_ U ≫ inv (φ ∣_ U) := by
      rw [← Category.assoc, IsIso.eq_comp_inv, ← cancel_mono U.ι]
      simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
        resLE_comp_ι_assoc, pullback.condition]
    rw [← resLE_comp_ι (pullback.snd f φ) hle, key₂]
    simp only [Category.assoc]
  rw [strictTransform_def, IdealSheafData.map_ker, strictTransformOpen_def, comp_preimage, key,
    ker_comp_of_isIso]

/-- *The strict transform of a closed subscheme.* For a closed immersion $`f : X \longrightarrow S`
and {lean}`φ` an isomorphism over {lean}`U`, the strict transform is the inverse image in
$`X \times_S S'` of the scheme-theoretic closure in {lean}`S'` of $`X \cap U`, mapped to {lean}`S'`
through $`U \cong \varphi^{-1}(U)`. Since $`X \times_S S' \longrightarrow S'` is a closed immersion,
the strict transform is this closure as a closed subscheme of {lean}`S'`. -/
theorem strictTransform_closedImmersion [IsClosedImmersion f] (hU : IsIso (φ ∣_ U)) :
    strictTransform f φ U =
      (f ∣_ U ≫ inv (φ ∣_ U) ≫ (φ ⁻¹ᵁ U).ι).ker.comap (pullback.snd f φ) := by
  rw [← map_snd_strictTransform f φ U hU, IdealSheafData.comap_map_of_isClosedImmersion_comp]

/-- *The image of the strict transform along a blowup.* For the blowup
$`b : \operatorname{Bl}_I S \longrightarrow S` and $`U = S \setminus V(I)`, pushing the strict
transform of $`f : X \longrightarrow S` forward along
$`X \times_S \operatorname{Bl}_I S \longrightarrow \operatorname{Bl}_I S` gives the ideal sheaf of
the morphism of blowups $`\operatorname{Bl}_J X \longrightarrow \operatorname{Bl}_I S`, for $`J` the
comap ({name}`AlgebraicGeometry.Scheme.IdealSheafData.comap`) of $`I` along $`f` (Stacks, Lemma
31.34.2 (080E)). For a closed immersion {lean}`f` this morphism is a closed immersion
({name}`IdealSheafData.isClosedImmersion_blowupMap`), so the strict transform is the blowup of
{lean}`X` along $`X \cap V(I)`, as a closed subscheme of $`\operatorname{Bl}_I S`. -/
@[stacks 080E]
theorem map_snd_strictTransform_blowupToBase (I : S.IdealSheafData) :
    (strictTransform f I.blowupToBase I.support.compl).map (pullback.snd f I.blowupToBase) =
      (I.blowupMap f).ker := by
  rw [strictTransform_blowupToBase, IdealSheafData.map_ker, IdealSheafData.blowupBaseChangeHom_snd]

/-- *The strict transform of a closed subscheme along a blowup.* For a closed immersion
$`f : X \longrightarrow S` and the blowup $`b : \operatorname{Bl}_I S \longrightarrow S` with
$`U = S \setminus V(I)`, the strict transform is the inverse image in
$`X \times_S \operatorname{Bl}_I S` of the ideal sheaf of the closed immersion
$`\operatorname{Bl}_J X \longrightarrow \operatorname{Bl}_I S`, for $`J` the comap
({name}`AlgebraicGeometry.Scheme.IdealSheafData.comap`) of $`I` along $`f`: as a closed subscheme of
$`\operatorname{Bl}_I S`, it is the blowup of {lean}`X` along $`X \cap V(I)` (Stacks, Lemma 31.34.2
(080E)). -/
@[stacks 080E]
theorem strictTransform_closedImmersion_blowupToBase [IsClosedImmersion f]
    (I : S.IdealSheafData) :
    strictTransform f I.blowupToBase I.support.compl =
      (I.blowupMap f).ker.comap (pullback.snd f I.blowupToBase) := by
  rw [← map_snd_strictTransform_blowupToBase, IdealSheafData.comap_map_of_isClosedImmersion_comp]

end ClosedImmersion

section Comp

variable (ψ : S'' ⟶ S')

/-- The canonical morphism $`Z' \times_{S'} S'' \longrightarrow X \times_S S''`, where
$`Z' \subseteq X \times_S S'` is the strict transform of {lean}`f` along {lean}`φ` with respect to
{lean}`U`, viewed over {lean}`S'`, and {lean}`S''` maps to {lean}`S` through $`\psi \gg \varphi`. -/
def strictTransformCompHom :
    pullback ((strictTransform f φ U).subschemeι ≫ pullback.snd f φ) ψ ⟶
      pullback f (ψ ≫ φ) :=
  pullback.lift (pullback.fst _ _ ≫ (strictTransform f φ U).subschemeι ≫ pullback.fst f φ)
    (pullback.snd _ _) (by
      simpa [pullback.condition] using pullback.condition_assoc
        (f := (strictTransform f φ U).subschemeι ≫ pullback.snd f φ) (g := ψ) φ)

@[reassoc (attr := simp)]
theorem strictTransformCompHom_fst :
    strictTransformCompHom f φ U ψ ≫ pullback.fst f (ψ ≫ φ) =
      pullback.fst _ _ ≫ (strictTransform f φ U).subschemeι ≫ pullback.fst f φ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem strictTransformCompHom_snd :
    strictTransformCompHom f φ U ψ ≫ pullback.snd f (ψ ≫ φ) = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- {name}`strictTransformCompHom` is the base change of the closed immersion
$`Z' \longrightarrow X \times_S S'` along $`X \times_S S'' \longrightarrow X \times_S S'`, so it is
a closed immersion. -/
instance isClosedImmersion_strictTransformCompHom :
    IsClosedImmersion (strictTransformCompHom f φ U ψ) := by
  have hb := IsPullback.of_hasPullback ((strictTransform f φ U).subschemeι ≫ pullback.snd f φ) ψ
  rw [← strictTransformCompHom_snd f φ U ψ] at hb
  -- `X ×_S S''` is the base change of `X ×_S S'` along `ψ`.
  have hm : IsPullback ((pullbackLeftPullbackSndIso f φ ψ).inv ≫ pullback.fst _ _)
      (pullback.snd f (ψ ≫ φ)) (pullback.snd f φ) ψ :=
    IsPullback.of_iso_pullback ⟨by simp⟩ (pullbackLeftPullbackSndIso f φ ψ).symm rfl (by simp)
  have h : IsPullback (pullback.fst _ _) (strictTransformCompHom f φ U ψ)
      (strictTransform f φ U).subschemeι
      ((pullbackLeftPullbackSndIso f φ ψ).inv ≫ pullback.fst _ _) :=
    IsPullback.of_bot hb (pullback.hom_ext (by simp) (by simp [pullback.condition])) hm
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) h inferInstance

/-- The open of $`X \times_S S''` lying over {lean}`U` maps to $`Z' \times_{S'} S''` over
{name}`strictTransformCompHom`, through the closure $`Z'` of the open of $`X \times_S S'` lying over
{lean}`U`. -/
private theorem exists_comp_strictTransformCompHom_eq :
    ∃ g : (strictTransformOpen f (ψ ≫ φ) U).toScheme ⟶
        pullback ((strictTransform f φ U).subschemeι ≫ pullback.snd f φ) ψ,
      g ≫ strictTransformCompHom f φ U ψ = (strictTransformOpen f (ψ ≫ φ) U).ι := by
  have hm : strictTransformOpen f (ψ ≫ φ) U ≤
      ((pullbackLeftPullbackSndIso f φ ψ).inv ≫ pullback.fst _ _) ⁻¹ᵁ
        strictTransformOpen f φ U := by
    rw [strictTransformOpen_def, strictTransformOpen_def, ← comp_preimage]
    simp
  let t := ((pullbackLeftPullbackSndIso f φ ψ).inv ≫ pullback.fst _ _).resLE _ _ hm
  let a := IsClosedImmersion.lift (strictTransform f φ U).subschemeι
    (strictTransformOpen f φ U).ι
    (by rw [IdealSheafData.ker_subschemeι]; exact (strictTransform_def f φ U).le)
  have ht : t ≫ a ≫ (strictTransform f φ U).subschemeι =
      (strictTransformOpen f (ψ ≫ φ) U).ι ≫ (pullbackLeftPullbackSndIso f φ ψ).inv ≫
        pullback.fst _ _ := by
    simp [t, a, resLE_comp_ι]
  refine ⟨pullback.lift (t ≫ a) ((strictTransformOpen f (ψ ≫ φ) U).ι ≫ pullback.snd _ _) ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% ht]
    simp
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, strictTransformCompHom_fst, pullback.lift_fst_assoc]
      rw [reassoc_of% ht]
      simp
    · simp

/-- *Transitivity of strict transforms.* Let $`Z' \subseteq X \times_S S'` be the strict transform
of {lean}`f` along {lean}`φ` with respect to {lean}`U`, viewed over {lean}`S'`. The strict transform
of $`Z' \longrightarrow S'` along $`\psi : S'' \longrightarrow S'` with respect to
$`\varphi^{-1}(U)`, pushed forward to $`X \times_S S''`, is the strict transform of {lean}`f` along
$`\psi \gg \varphi` with respect to {lean}`U`. No quasi-compactness hypothesis is needed. -/
theorem strictTransform_comp :
    (strictTransform ((strictTransform f φ U).subschemeι ≫ pullback.snd f φ) ψ
        (φ ⁻¹ᵁ U)).map (strictTransformCompHom f φ U ψ) =
      strictTransform f (ψ ≫ φ) U := by
  -- The open over `φ⁻¹(U)` in `Z' ×_{S'} S''` is the preimage of the open over `U`.
  have hpre : strictTransformCompHom f φ U ψ ⁻¹ᵁ strictTransformOpen f (ψ ≫ φ) U =
      strictTransformOpen ((strictTransform f φ U).subschemeι ≫ pullback.snd f φ) ψ
        (φ ⁻¹ᵁ U) := by
    have e : strictTransformCompHom f φ U ψ ≫ pullback.fst f (ψ ≫ φ) ≫ f =
        (pullback.fst _ ψ ≫ (strictTransform f φ U).subschemeι ≫ pullback.snd f φ) ≫ φ := by
      simp [pullback.condition]
    rw [strictTransformOpen_def, strictTransformOpen_def, ← comp_preimage, e, comp_preimage]
  rw [strictTransform_def (_ ≫ pullback.snd f φ) ψ, IdealSheafData.map_ker,
    strictTransform_def f (ψ ≫ φ), ← hpre]
  refine le_antisymm ?_ ((le_ker_comp
    (strictTransformCompHom f φ U ψ ∣_ strictTransformOpen f (ψ ≫ φ) U) _).trans_eq ?_)
  · obtain ⟨g, hg⟩ := exists_comp_strictTransformCompHom_eq f φ U ψ
    refine (le_ker_comp (IsOpenImmersion.lift
      (strictTransformCompHom f φ U ψ ⁻¹ᵁ strictTransformOpen f (ψ ≫ φ) U).ι g ?_) _).trans_eq ?_
    · rw [Scheme.Opens.range_ι, Set.range_subset_iff]
      intro y
      rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hg]
      exact y.property
    · rw [← Category.assoc, IsOpenImmersion.lift_fac, hg]
  · rw [morphismRestrict_ι]

end Comp

section Flat

open TauCeti.AlgebraicGeometry

/-- *Uniqueness of flat closed subschemes agreeing over {lean}`U`.* Let {lean}`I` be an ideal sheaf
on $`X \times_S S'` whose closed subscheme $`Z` is flat over {lean}`S'` and agrees with
$`X \times_S S'` over $`\varphi^{-1}(U)` as closed subschemes, that is, {lean}`I` pulls back to
$`\bot` on the open $`X \times_S \varphi^{-1}(U)`. If $`\varphi^{-1}(U)` is scheme-theoretically
dense in {lean}`S'` with quasi-compact inclusion, then {lean}`I` is the strict transform. -/
theorem strictTransform_unique_of_flat (I : (pullback f φ).IdealSheafData)
    [QuasiCompact (φ ⁻¹ᵁ U).ι] [IsSchemeTheoreticallyDominant (φ ⁻¹ᵁ U).ι]
    [Flat (I.subschemeι ≫ pullback.snd f φ)]
    (hI : I.comap (strictTransformOpen f φ U).ι = ⊥) : I = strictTransform f φ U := by
  set V := strictTransformOpen f φ U with hV
  set ι := I.subschemeι
  have : IsIso (pullback.fst V.ι ι) := by
    have : IsIso (I.comap V.ι).subschemeι := (isIso_subschemeι_iff_eq_bot _).mpr hI
    rw [← I.comapIso_inv_subschemeι V.ι]
    infer_instance
  have : IsIso (ι ∣_ V) := by
    rw [← (isPullback_morphismRestrict ι V).isoPullback_hom_fst]
    infer_instance
  have : IsSchemeTheoreticallyDominant (ι ⁻¹ᵁ V).ι := by
    have hW : ι ⁻¹ᵁ V = (ι ≫ pullback.snd f φ) ⁻¹ᵁ φ ⁻¹ᵁ U := by
      rw [hV, strictTransformOpen_eq_preimage_snd, comp_preimage]
    rw [hW]
    -- By flatness, the part of `Z` over `φ⁻¹(U)` is scheme-theoretically dense in `Z`.
    exact IsSchemeTheoreticallyDominant.of_isPullback
      (isPullback_morphismRestrict (ι ≫ pullback.snd f φ) (φ ⁻¹ᵁ U))
  calc I = ι.ker := I.ker_subschemeι.symm
    _ = ((ι ⁻¹ᵁ V).ι ≫ ι).ker := (ker_comp_of_isSchemeTheoreticallyDominant _ _).symm
    _ = (ι ∣_ V ≫ V.ι).ker := by rw [morphismRestrict_ι]
    _ = V.ι.ker := ker_comp_of_isIso _ _
    _ = strictTransform f φ U := (strictTransform_def f φ U).symm

/-- *Uniqueness of flat closed subschemes, for a dense preimage.* For {lean}`S'` reduced, for
instance integral, and $`\varphi^{-1}(U)` dense in {lean}`S'` (as for a modification witness
{lean}`U` of {lean}`φ`) with quasi-compact inclusion, a closed subscheme of $`X \times_S S'` flat
over {lean}`S'` that agrees with $`X \times_S S'` over $`\varphi^{-1}(U)` as closed subschemes is
the strict transform. The quasi-compactness hypothesis is not dropped for integral {lean}`S'`: it
holds for instance when {lean}`S'` is noetherian. -/
theorem strictTransform_unique_of_flat_of_dense [IsReduced S'] (h : Dense (SetLike.coe (φ ⁻¹ᵁ U)))
    [QuasiCompact (φ ⁻¹ᵁ U).ι] (I : (pullback f φ).IdealSheafData)
    [Flat (I.subschemeι ≫ pullback.snd f φ)]
    (hI : I.comap (strictTransformOpen f φ U).ι = ⊥) : I = strictTransform f φ U := by
  have := AlgebraicGeometry.Opens.isDominant_ι h
  have := IsSchemeTheoreticallyDominant.of_isDominant (φ ⁻¹ᵁ U).ι
  exact strictTransform_unique_of_flat f φ U I hI

end Flat

end AlgebraicGeometry.Scheme.Hom
