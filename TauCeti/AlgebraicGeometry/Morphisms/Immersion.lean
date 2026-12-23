/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import scripts.DocRoles

set_option doc.verso true

/-!
# Factoring through immersions after a schematic cover

A morphism factors through an immersion if it does so after precomposition with a
surjective, scheme-theoretically dominant morphism. Surjectivity detects containment in
the open part of the immersion; schematic dominance detects the equations of its closed
part. No flatness or reducedness is required.

This allows equivariant morphisms to restrict to locally closed scheme-theoretic images,
including images with nonreduced scheme structure.

The file also records that immersions are stable under composition with open immersions
on either side ({forward}`AlgebraicGeometry.IsImmersion.respectsLeft_isOpenImmersion`,
{forward}`AlgebraicGeometry.IsImmersion.respectsRight_isOpenImmersion`). The second one is the
hypothesis of Mathlib's {name}`AlgebraicGeometry.IsZariskiLocalAtTarget.of_range_subset_iSup`, which
checks that a morphism is an immersion over opens covering its range.

The construction uses Mathlib's
{name (full := AlgebraicGeometry.Scheme.Hom.liftCoborder)}`Scheme.Hom.liftCoborder`,
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`IsOpenImmersion.lift`,
{name (full := AlgebraicGeometry.IsClosedImmersion.lift)}`IsClosedImmersion.lift`, and the
ideal-sheaf formula {name (full := AlgebraicGeometry.Scheme.Hom.ker_comp)}`Scheme.Hom.ker_comp`,
through
{name (full := AlgebraicGeometry.Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant)}`Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant`.

For a quasi-compact immersion $`i`, the ideal sheaf of the closed immersion
{name (full := AlgebraicGeometry.Scheme.Hom.liftCoborder)}`Scheme.Hom.liftCoborder` of $`i` into the
open {name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`Scheme.Hom.coborderRange` of $`i`
is the restriction of the ideal sheaf $`\ker i`
({forward (full := AlgebraicGeometry.Scheme.Hom.ker_liftCoborder)}`Scheme.Hom.ker_liftCoborder`).
The underlying set of
{name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`Scheme.Hom.coborderRange` of $`i`
is {name}`coborder` of the range {name}`Set.range` of $`i`
({forward (full := AlgebraicGeometry.Scheme.Hom.coe_coborderRange)}`Scheme.Hom.coe_coborderRange`).
For a closed immersion, this open is all of $`Y`
({forward (full := AlgebraicGeometry.Scheme.Hom.coborderRange_eq_top)}`Scheme.Hom.coborderRange_eq_top`).
For a closed immersion followed by an open immersion, the open contains the image of the open
immersion
({forward (full := AlgebraicGeometry.Scheme.Hom.opensRange_le_coborderRange_comp)}`Scheme.Hom.opensRange_le_coborderRange_comp`).
For a pullback square of an immersion $`i` along $`f`, with base change $`i'`, the preimage under
$`f` of
{name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`Scheme.Hom.coborderRange` of $`i`
lies in {name (full := AlgebraicGeometry.Scheme.Hom.coborderRange)}`Scheme.Hom.coborderRange` of $`i'`
({forward (full := AlgebraicGeometry.Scheme.Hom.preimage_coborderRange_le)}`Scheme.Hom.preimage_coborderRange_le`),
and $`i'` factors through the closed immersion
{forward (full := AlgebraicGeometry.Scheme.Hom.liftPreimageCoborder)}`Scheme.Hom.liftPreimageCoborder`
into that preimage, the base change of
{name (full := AlgebraicGeometry.Scheme.Hom.liftCoborder)}`Scheme.Hom.liftCoborder` of $`i`
({forward (full := AlgebraicGeometry.Scheme.Hom.isPullback_liftPreimageCoborder)}`Scheme.Hom.isPullback_liftPreimageCoborder`).
-/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {W X Y Z : Scheme.{u}}

/-- A factorization through an immersion exists uniquely if it exists after a
surjective, scheme-theoretically dominant morphism. -/
theorem existsUnique_lift_of_surjective_of_isSchemeTheoreticallyDominant
    (i : Z ⟶ Y) [IsImmersion i] (g : X ⟶ Y)
    (p : W ⟶ X) [Surjective p] [IsSchemeTheoreticallyDominant p]
    (a : W ⟶ Z) (h : a ≫ i = p ≫ g) : ∃! l : X ⟶ Z, l ≫ i = g := by
  have hrange : Set.range g ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, rfl⟩ := p.surjective x
    exact ⟨a w, congrArg (fun f : W ⟶ Y ↦ f w) h⟩
  have hopen : Set.range i ⊆ Set.range i.coborderRange.ι := by
    rw [Scheme.Opens.range_ι]
    exact subset_coborder
  let gU := IsOpenImmersion.lift i.coborderRange.ι g (hrange.trans hopen)
  have hgU : gU ≫ i.coborderRange.ι = g := IsOpenImmersion.lift_fac _ _ _
  have hU : a ≫ i.liftCoborder = p ≫ gU := by
    rw [← cancel_mono i.coborderRange.ι]
    simpa only [Category.assoc, i.liftCoborder_ι, hgU] using h
  have hker : i.liftCoborder.ker ≤ gU.ker := by
    calc
      i.liftCoborder.ker ≤ (a ≫ i.liftCoborder).ker := a.le_ker_comp _
      _ = (p ≫ gU).ker := congrArg Scheme.Hom.ker hU
      _ = gU.ker := p.ker_comp_of_isSchemeTheoreticallyDominant gU
  let l := IsClosedImmersion.lift i.liftCoborder gU hker
  have hl : l ≫ i = g := by
    calc
      l ≫ i = l ≫ i.liftCoborder ≫ i.coborderRange.ι := by rw [i.liftCoborder_ι]
      _ = gU ≫ i.coborderRange.ι := by rw [← Category.assoc, IsClosedImmersion.lift_fac]
      _ = g := hgU
  exact ⟨l, hl, fun l' hl' ↦ (cancel_mono i).mp (hl'.trans hl.symm)⟩

/-- For a quasi-compact immersion $`i : Z \longrightarrow Y`, the ideal sheaf of the closed
immersion {lean}`i.liftCoborder` of {lean}`Z` into the open {lean}`i.coborderRange` is the
restriction of {lean}`ker i` to that open. For a closed immersion, {lean}`i.coborderRange` is all of
{lean}`Y`. -/
theorem ker_liftCoborder (i : Z ⟶ Y) [IsImmersion i] [QuasiCompact i] :
    i.liftCoborder.ker = i.ker.comap i.coborderRange.ι := by
  -- `i.liftCoborder` is the base change of the closed immersion `i.imageι` along the open.
  rw [← (IsImmersion.isPullback_toImage_liftCoborder i).flip.isoPullback_hom_fst,
    ker_comp_of_isIso, IdealSheafData.ker_fst_of_isClosedImmersion, imageι,
    IdealSheafData.ker_subschemeι]

/-- The underlying set of the open {lean}`i.coborderRange` is the coborder of the range of
{lean}`i`. -/
@[simp]
theorem coe_coborderRange (i : Z ⟶ Y) [IsImmersion i] :
    (i.coborderRange : Set Y) = coborder (Set.range i) :=
  rfl

/-- The open {lean}`i.coborderRange` of a closed immersion $`i : Z \longrightarrow Y` is all of
{lean}`Y`. -/
theorem coborderRange_eq_top (i : Z ⟶ Y) [IsClosedImmersion i] : i.coborderRange = ⊤ :=
  TopologicalSpace.Opens.ext <| by
    rw [coe_coborderRange, coborder_eq_univ_iff.mpr i.isClosedEmbedding.isClosed_range,
      TopologicalSpace.Opens.coe_top]

/-- The inclusion of the open {lean}`i.coborderRange` of a closed immersion {lean}`i` is an
isomorphism. -/
instance isIso_coborderRange_ι (i : Z ⟶ Y) [IsClosedImmersion i] : IsIso i.coborderRange.ι := by
  rw [coborderRange_eq_top, ← Scheme.topIso_hom]
  infer_instance

/-- For a closed immersion $`j : Z \longrightarrow X` and an open immersion
$`o : X \longrightarrow Y`, the image of {lean}`o` lies in the open {lean}`(j ≫ o).coborderRange` in
which {lean}`Z` is closed. -/
theorem opensRange_le_coborderRange_comp (j : Z ⟶ X) [IsClosedImmersion j] (o : X ⟶ Y)
    [IsOpenImmersion o] : o.opensRange ≤ (j ≫ o).coborderRange := by
  rintro _ ⟨x, rfl⟩
  -- The preimage under `o` of the coborder of the range of `j ≫ o` is the coborder of the closed
  -- range of `j`, which is all of `X`.
  rw [← SetLike.mem_coe, coe_coborderRange, ← Set.mem_preimage,
    ← o.isOpenEmbedding.coborder_preimage]
  simp [Set.range_comp, o.isOpenEmbedding.injective.preimage_image,
    coborder_eq_univ_iff.mpr j.isClosedEmbedding.isClosed_range]

section Pullback

variable {X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsImmersion i]

/-- For a pullback square {lean}`h` of an immersion {lean}`i` along {lean}`f`, the preimage under
{lean}`f` of the open {lean}`i.coborderRange`, in which {lean}`X` is closed, lies in the open
{lean}`i'.coborderRange`, in which {lean}`X'` is closed: the range of {lean}`i'` is the preimage of
that of {lean}`i`, and preimages under continuous maps shrink coborders. -/
theorem preimage_coborderRange_le [IsImmersion i'] (h : IsPullback i' g f i) :
    f ⁻¹ᵁ i.coborderRange ≤ i'.coborderRange := by
  rw [← SetLike.coe_subset_coe, Scheme.Hom.coe_preimage, coe_coborderRange, coe_coborderRange,
    Scheme.Pullback.range_fst_of_isPullback h]
  exact f.continuous.preimage_coborder_subset _

/-- For a pullback square {lean}`h` of an immersion {lean}`i` along {lean}`f`, the morphism
$`X' \longrightarrow f^{-1}(U)` through which {lean}`i'` factors, for $`U` =
{lean}`i.coborderRange`: the base change of the closed immersion {lean}`i.liftCoborder` from $`X` to
$`U` along the restriction {forward_lean}`f ∣_ U` ({forward}`isPullback_liftPreimageCoborder`). -/
noncomputable def liftPreimageCoborder (h : IsPullback i' g f i) : X' ⟶ f ⁻¹ᵁ i.coborderRange :=
  (isPullback_morphismRestrict f i.coborderRange).flip.lift i' (g ≫ i.liftCoborder)
    (by rw [Category.assoc, liftCoborder_ι, h.w])

/-- The morphism {lean}`liftPreimageCoborder h` followed by the inclusion of $`f^{-1}(U)` is
{lean}`i'`. -/
@[reassoc (attr := simp)]
theorem liftPreimageCoborder_ι (h : IsPullback i' g f i) :
    liftPreimageCoborder h ≫ (f ⁻¹ᵁ i.coborderRange).ι = i' :=
  IsPullback.lift_fst _ _ _ _

/-- The morphism {lean}`liftPreimageCoborder h` followed by {forward_lean}`f ∣_ U` is
{lean}`g ≫ i.liftCoborder`. -/
@[reassoc (attr := simp)]
theorem liftPreimageCoborder_morphismRestrict (h : IsPullback i' g f i) :
    liftPreimageCoborder h ≫ f ∣_ i.coborderRange = g ≫ i.liftCoborder :=
  IsPullback.lift_snd _ _ _ _

/-- The square $`X' \longrightarrow f^{-1}(U)`, $`X \longrightarrow U` of
{lean}`liftPreimageCoborder h` and {lean}`i.liftCoborder` over {forward_lean}`f ∣_ U` is a pullback
square: pasted with the pullback square of {forward_lean}`f ∣_ U` it is {lean}`h`. -/
theorem isPullback_liftPreimageCoborder (h : IsPullback i' g f i) :
    IsPullback (liftPreimageCoborder h) g (f ∣_ i.coborderRange) i.liftCoborder :=
  IsPullback.of_right (by rwa [liftPreimageCoborder_ι, liftCoborder_ι])
    (liftPreimageCoborder_morphismRestrict h) (isPullback_morphismRestrict f _).flip

/-- {lean}`liftPreimageCoborder h` is a closed immersion, as a base change of
{lean}`i.liftCoborder`. -/
instance isClosedImmersion_liftPreimageCoborder (h : IsPullback i' g f i) :
    IsClosedImmersion (liftPreimageCoborder h) :=
  MorphismProperty.of_isPullback (isPullback_liftPreimageCoborder h).flip inferInstance

variable [IsImmersion i']

/-- The morphism {lean}`liftPreimageCoborder h` followed by the inclusion
$`f^{-1}(U) \longrightarrow` {lean}`i'.coborderRange` of opens of {lean}`Y'` is
{lean}`i'.liftCoborder`. -/
@[reassoc (attr := simp)]
theorem liftPreimageCoborder_homOfLE (h : IsPullback i' g f i) :
    liftPreimageCoborder h ≫ Y'.homOfLE (preimage_coborderRange_le h) = i'.liftCoborder := by
  rw [← cancel_mono i'.coborderRange.ι, Category.assoc, Scheme.homOfLE_ι, liftPreimageCoborder_ι,
    liftCoborder_ι]

/-- The closed immersion {lean}`i'.liftCoborder` restricts over the open $`f^{-1}(U)` of
{lean}`i'.coborderRange` to {lean}`liftPreimageCoborder h`: the square with the identity of
{lean}`X'` is a pullback square, since the inclusion of opens is a monomorphism. -/
theorem isPullback_liftPreimageCoborder_homOfLE (h : IsPullback i' g f i) :
    IsPullback (liftPreimageCoborder h) (𝟙 X') (Y'.homOfLE (preimage_coborderRange_le h))
      i'.liftCoborder :=
  liftPreimageCoborder_homOfLE h ▸ .of_id_snd_comp_mono _ _

end Pullback

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- Immersions are stable under precomposition with open immersions. -/
instance IsImmersion.respectsLeft_isOpenImmersion :
    MorphismProperty.RespectsLeft @IsImmersion @IsOpenImmersion where
  precomp _ hi _ hf := by have := hi; have := hf; infer_instance

/-- Immersions are stable under postcomposition with open immersions. -/
instance IsImmersion.respectsRight_isOpenImmersion :
    MorphismProperty.RespectsRight @IsImmersion @IsOpenImmersion where
  postcomp _ hi _ hf := by have := hi; have := hf; infer_instance

end AlgebraicGeometry

/-- The inverse image of an affine open along an immersion is affine if that open is contained
in the immersion's coborder. -/
theorem AlgebraicGeometry.IsAffineOpen.preimage_of_isImmersion
    {X Y : AlgebraicGeometry.Scheme} {U : Y.Opens} (hU : AlgebraicGeometry.IsAffineOpen U)
    (f : X ⟶ Y) [AlgebraicGeometry.IsImmersion f] (hU' : U ≤ f.coborderRange) :
    AlgebraicGeometry.IsAffineOpen (f ⁻¹ᵁ U) := by
  have hA := hU.preimage_of_isOpenImmersion f.coborderRange.ι
    (by simpa only [AlgebraicGeometry.Scheme.Opens.opensRange_ι] using hU')
  rw [← f.liftCoborder_ι, AlgebraicGeometry.Scheme.Hom.comp_preimage]
  exact hA.preimage f.liftCoborder

/-- An immersion transfers a finite affine neighbourhood contained in its coborder from the
 target. The source neighbourhood can be chosen inside a prescribed open. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isImmersion
    {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [AlgebraicGeometry.IsImmersion f]
    {s : Set X} {W : X.Opens} (hs : s.Finite) (hsW : s ⊆ W)
    (hY : ∃ V : Y.Opens, AlgebraicGeometry.IsAffineOpen V ∧
      f '' s ⊆ V ∧ V ≤ f.coborderRange) :
    ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  obtain ⟨V, hV, hsV, hVc⟩ := hY
  have hpre := hV.preimage_of_isImmersion f hVc
  have hsPre : s ⊆ f ⁻¹ᵁ V := fun x hx ↦ f.mem_preimage.mpr
    (hsV (Set.mem_image_of_mem f hx))
  obtain ⟨r, hsr, hrW⟩ := hpre.exists_basicOpen_superset_le hs hsPre hsW
  exact ⟨X.basicOpen r, hpre.basicOpen r, hsr, hrW⟩
