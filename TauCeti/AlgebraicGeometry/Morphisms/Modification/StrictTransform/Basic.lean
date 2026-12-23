/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict transforms along modifications

Let $`\varphi : S' \longrightarrow S` be a morphism of schemes and $`U \subseteq S` an open,
typically a *modification witness*
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`IsModification.Witness φ U`, in
{module}`TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre`): $`U` is dense, its preimage
$`\varphi^{-1}(U)` is dense in $`S'`, and $`\varphi` restricts to an isomorphism
$`\varphi^{-1}(U) \cong U`.

For a morphism $`f : X \longrightarrow S`, put $`Y = X \times_S S'` and let $`V \subseteq Y` be the
open lying over $`U`, that is the open $`X \times_S \varphi^{-1}(U)`
({forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`strictTransformOpen f φ U`). The _strict
transform_ of $`f` along $`\varphi` with respect to $`U` is the ideal sheaf on $`Y` of the
scheme-theoretic closure of $`V`, the kernel of the open immersion $`j : V \longrightarrow Y`
({forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`strictTransform f φ U`). The witness is part of
the data: the strict transform can depend on it whenever $`f^{-1}(U)` is not scheme-theoretically
dense in $`f^{-1}(U')`
({forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_eq_of_le_of_isIso)}`strictTransform_eq_of_le_of_isIso`).
For the identity of $`\mathbb{A}^1` and $`X` the origin, the witness $`U = \mathbb{A}^1` gives the
zero ideal sheaf and $`U = \mathbb{G}_m` the unit ideal sheaf; $`X` with embedded components gives
further examples. The definition makes sense for every $`U`; the comparison with the topological
closure needs $`j` quasi-compact, which holds for instance when $`Y` is locally Noetherian, when the
complement of $`U` is cut out by a finite-type ideal sheaf, or in the blowup case.

## Main definitions

* {forward_lean}`AlgebraicGeometry.Scheme.Hom.strictTransformOpen f φ U`: the open
  $`X \times_S \varphi^{-1}(U)` of $`X \times_S S'`.
* {forward_lean}`AlgebraicGeometry.Scheme.Hom.strictTransform f φ U`: the ideal sheaf of its
  scheme-theoretic closure.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.support_strictTransform`: for quasi-compact $`j`, the
  support of the strict transform is the closure of $`V`.
* {forward}`AlgebraicGeometry.Scheme.Hom.strictTransform_eq_of_le_of_isIso`: for $`U \le U'` with
  $`\varphi` an isomorphism over $`U'` and $`f^{-1}(U)` scheme-theoretically dense in $`f^{-1}(U')`,
  the strict transforms agree;
  {forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_eq_of_isSchemeTheoreticallyDominant)}`strictTransform_eq_of_isSchemeTheoreticallyDominant`
  is the same statement with the density asked of the opens of $`X \times_S S'`.
* {forward}`AlgebraicGeometry.Scheme.Hom.strictTransform_top` and
  {forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_bot)}`strictTransform_bot`: the
  open $`U = S` gives the zero ideal sheaf and $`U = \emptyset` the unit ideal sheaf; more generally
  {forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_eq_bot_of_preimage_eq_top)}`strictTransform_eq_bot_of_preimage_eq_top`
  and
  {forward (full := AlgebraicGeometry.Scheme.Hom.strictTransform_eq_top_of_preimage_eq_bot)}`strictTransform_eq_top_of_preimage_eq_bot`
  for $`f^{-1}(U) = X` and $`f^{-1}(U) = \emptyset`.
* {forward}`AlgebraicGeometry.Scheme.Hom.strictTransform_id`: for $`S'` reduced and
  $`\varphi^{-1}(U)` dense, as for a modification witness, the strict transform of the identity of
  $`S` is the zero ideal sheaf on $`S \times_S S' \cong S'`.
* {forward}`AlgebraicGeometry.Scheme.Hom.strictTransform_blowupToBase`: for the blowup
  $`\operatorname{Bl}_I S \longrightarrow S` and $`U = S \setminus V(I)`, the strict transform is
  the ideal sheaf of the blowup of $`X` along the inverse image of the ideal sheaf $`I` under $`f`,
  embedded in $`X \times_S \operatorname{Bl}_I S`.

## References

* [Stacks Project, Definition 29.52.11](https://stacks.math.columbia.edu/tag/0AAZ): modifications.
* [Stacks Project, Definition 31.34.1](https://stacks.math.columbia.edu/tag/080D) and
  [Lemma 31.34.2](https://stacks.math.columbia.edu/tag/080E): strict transforms along blowups.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S S' : Scheme.{u}}

variable (f : X ⟶ S) (φ : S' ⟶ S) (U : S.Opens)

/-- The open $`V = X \times_S \varphi^{-1}(U)` of $`X \times_S S'` lying over $`U \subseteq S`,
written as the preimage of {lean}`U` under $`X \times_S S' \longrightarrow X \longrightarrow S`. -/
def strictTransformOpen : (pullback f φ).Opens :=
  (pullback.fst f φ ≫ f) ⁻¹ᵁ U

/-- The open lying over {lean}`U` is the preimage of {lean}`U` under the projection to {lean}`X`
followed by {lean}`f`. -/
theorem strictTransformOpen_def :
    strictTransformOpen f φ U = (pullback.fst f φ ≫ f) ⁻¹ᵁ U :=
  (rfl)

/-- The open lying over {lean}`U` is also the preimage of $`\varphi^{-1}(U)` under the projection to
{lean}`S'`. -/
theorem strictTransformOpen_eq_preimage_snd :
    strictTransformOpen f φ U = pullback.snd f φ ⁻¹ᵁ φ ⁻¹ᵁ U := by
  rw [strictTransformOpen_def, pullback.condition, Scheme.Hom.comp_preimage]

/-- A point of $`X \times_S S'` lies over {lean}`U` exactly when its image in {lean}`X` maps into
{lean}`U` under {lean}`f`. -/
@[simp]
theorem mem_strictTransformOpen {x : ↥(pullback f φ)} :
    x ∈ strictTransformOpen f φ U ↔ f (pullback.fst f φ x) ∈ U := by
  rw [strictTransformOpen_def, Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply]

/-- Shrinking {lean}`U` shrinks the open lying over it. -/
theorem strictTransformOpen_mono {U U' : S.Opens} (h : U ≤ U') :
    strictTransformOpen f φ U ≤ strictTransformOpen f φ U' :=
  Scheme.Hom.preimage_mono _ h

/-- If $`f^{-1}(U)` is empty, so is the open lying over {lean}`U`. -/
theorem strictTransformOpen_eq_bot_of_preimage_eq_bot (h : f ⁻¹ᵁ U = ⊥) :
    strictTransformOpen f φ U = ⊥ := by
  rw [strictTransformOpen_def, Scheme.Hom.comp_preimage, h, Scheme.Hom.preimage_bot]

/-- If $`f^{-1}(U)` is all of {lean}`X`, the open lying over {lean}`U` is everything. -/
theorem strictTransformOpen_eq_top_of_preimage_eq_top (h : f ⁻¹ᵁ U = ⊤) :
    strictTransformOpen f φ U = ⊤ := by
  rw [strictTransformOpen_def, Scheme.Hom.comp_preimage, h, Scheme.Hom.preimage_top]

/-- The open lying over $`U = S` is everything. -/
@[simp]
theorem strictTransformOpen_top : strictTransformOpen f φ ⊤ = ⊤ :=
  strictTransformOpen_eq_top_of_preimage_eq_top f φ ⊤ (Scheme.Hom.preimage_top f)

/-- The open lying over $`U = \emptyset` is empty. -/
@[simp]
theorem strictTransformOpen_bot : strictTransformOpen f φ ⊥ = ⊥ :=
  strictTransformOpen_eq_bot_of_preimage_eq_bot f φ ⊥ (Scheme.Hom.preimage_bot f)

/-- The _strict transform_ of $`f : X \longrightarrow S` along $`\varphi : S' \longrightarrow S`
with respect to the open $`U \subseteq S`: the ideal sheaf on $`X \times_S S'` of the
scheme-theoretic closure of the open $`X \times_S \varphi^{-1}(U)`, that is, the kernel of its
inclusion. It is meant for a modification witness {lean}`U` of {lean}`φ`
({name (full := TauCeti.AlgebraicGeometry.IsModification.Witness)}`IsModification.Witness`); see
{forward}`support_strictTransform` for its support. -/
def strictTransform : (pullback f φ).IdealSheafData :=
  (strictTransformOpen f φ U).ι.ker

/-- The strict transform is the kernel of the inclusion of the open lying over {lean}`U`. -/
theorem strictTransform_def : strictTransform f φ U = (strictTransformOpen f φ U).ι.ker :=
  (rfl)

/-- *The strict transform is supported on the closure of the open over {lean}`U`.* When the
inclusion $`j : X \times_S \varphi^{-1}(U) \longrightarrow X \times_S S'` is quasi-compact, the
support of the strict transform is the topological closure of $`X \times_S \varphi^{-1}(U)`. -/
theorem support_strictTransform [QuasiCompact (strictTransformOpen f φ U).ι] :
    SetLike.coe (strictTransform f φ U).support =
      closure (SetLike.coe (strictTransformOpen f φ U)) := by
  rw [strictTransform_def, Scheme.Hom.support_ker, Scheme.Opens.range_ι]

/-- The open over {lean}`U` lies in the support of the strict transform, with no quasi-compactness
hypothesis. -/
theorem strictTransformOpen_subset_support :
    SetLike.coe (strictTransformOpen f φ U) ⊆ SetLike.coe (strictTransform f φ U).support := by
  rw [strictTransform_def]
  simpa using (strictTransformOpen f φ U).ι.range_subset_ker_support

/-- *Shrinking the witness.* If $`U \le U'` and the open over {lean}`U` is scheme-theoretically
dense in the open over {lean}`U'`, the strict transforms with respect to {lean}`U` and {lean}`U'`
agree. -/
theorem strictTransform_eq_of_isSchemeTheoreticallyDominant {U U' : S.Opens} (h : U ≤ U')
    [IsSchemeTheoreticallyDominant
      ((pullback f φ).homOfLE (strictTransformOpen_mono f φ h))] :
    strictTransform f φ U = strictTransform f φ U' :=
  Scheme.Opens.ker_ι_eq_of_isSchemeTheoreticallyDominant (strictTransformOpen_mono f φ h)

/-- *Independence of the witness.* Let $`U \le U'` be opens of {lean}`S` with {lean}`φ` an
isomorphism over {lean}`U'`. If $`f^{-1}(U)` is scheme-theoretically dense in $`f^{-1}(U')`, then
the strict transforms of {lean}`f` with respect to {lean}`U` and {lean}`U'` agree. Over {lean}`U'`
the open $`X \times_S \varphi^{-1}(U')` is $`f^{-1}(U')`, so the density transfers to the opens of
$`X \times_S S'`. For {lean}`X` reduced and $`f^{-1}(U)` dense in $`f^{-1}(U')` the density
condition holds. It fails when $`f^{-1}(U)` is not dense in $`f^{-1}(U')`, as for the identity of
$`\mathbb{A}^1` with {lean}`X` the origin, $`U = \mathbb{G}_m` and $`U' = \mathbb{A}^1`, and it can
fail for {lean}`X` with embedded components. -/
theorem strictTransform_eq_of_le_of_isIso {U U' : S.Opens} (h : U ≤ U') (hU' : IsIso (φ ∣_ U'))
    [IsSchemeTheoreticallyDominant (X.homOfLE (f.preimage_mono h))] :
    strictTransform f φ U = strictTransform f φ U' := by
  have hU : IsIso (φ ∣_ U) := φ.le_isoLocus_iff.mp (h.trans (φ.le_isoLocus_iff.mpr hU'))
  have := f.isIso_pullbackFst_morphismRestrict φ hU
  have := f.isIso_pullbackFst_morphismRestrict φ hU'
  have hle : pullback.fst f φ ⁻¹ᵁ f ⁻¹ᵁ U ≤ pullback.fst f φ ⁻¹ᵁ f ⁻¹ᵁ U' :=
    Scheme.Hom.preimage_mono _ (f.preimage_mono h)
  have key : (pullback f φ).homOfLE hle =
      pullback.fst f φ ∣_ (f ⁻¹ᵁ U) ≫ X.homOfLE (f.preimage_mono h) ≫
        inv (pullback.fst f φ ∣_ (f ⁻¹ᵁ U')) := by
    rw [← Category.assoc, IsIso.eq_comp_inv, ← cancel_mono (f ⁻¹ᵁ U').ι]
    simp
  have : IsSchemeTheoreticallyDominant ((pullback f φ).homOfLE hle) := by
    rw [key]
    infer_instance
  rw [strictTransform_def, strictTransform_def, strictTransformOpen_def, strictTransformOpen_def,
    Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  exact Scheme.Opens.ker_ι_eq_of_isSchemeTheoreticallyDominant hle

/-- *{lean}`X` away from {lean}`U`.* If $`f^{-1}(U)` is empty, the strict transform is the unit
ideal sheaf. For {lean}`X` the origin of $`\mathbb{A}^1`, {lean}`f` its inclusion, {lean}`φ` the
identity and $`U = \mathbb{G}_m`, the strict transform is empty. -/
theorem strictTransform_eq_top_of_preimage_eq_bot (h : f ⁻¹ᵁ U = ⊥) :
    strictTransform f φ U = ⊤ := by
  rw [strictTransform_def, Scheme.Hom.ker_eq_top_iff_isEmpty,
    strictTransformOpen_eq_bot_of_preimage_eq_bot f φ U h]
  exact ⟨fun x ↦ by simpa using x.property⟩

/-- *{lean}`X` inside {lean}`U`.* If $`f^{-1}(U)` is all of {lean}`X`, the strict transform is the
zero ideal sheaf. For instance the strict transform of {lean}`X` along a blowup with centre disjoint
from {lean}`X` is $`X \times_S \operatorname{Bl}_I S` itself. -/
theorem strictTransform_eq_bot_of_preimage_eq_top (h : f ⁻¹ᵁ U = ⊤) :
    strictTransform f φ U = ⊥ := by
  rw [strictTransform_def, strictTransformOpen_eq_top_of_preimage_eq_top f φ U h,
    ← Scheme.topIso_hom]
  exact Scheme.Hom.ker_eq_bot_of_isIso _

/-- For $`U = S` the strict transform is the zero ideal sheaf: nothing is removed. -/
@[simp]
theorem strictTransform_top : strictTransform f φ ⊤ = ⊥ :=
  strictTransform_eq_bot_of_preimage_eq_top f φ ⊤ (Scheme.Hom.preimage_top f)

/-- For $`U = \emptyset` the strict transform is the unit ideal sheaf: it cuts out the empty
subscheme. -/
@[simp]
theorem strictTransform_bot : strictTransform f φ ⊥ = ⊤ :=
  strictTransform_eq_top_of_preimage_eq_bot f φ ⊥ (Scheme.Hom.preimage_bot f)

/-- *The strict transform of the identity.* For {lean}`S'` reduced, for instance integral, and
$`\varphi^{-1}(U)` dense in {lean}`S'`, as for a modification witness
({name (full := TauCeti.AlgebraicGeometry.IsModification.Witness.dense_preimage)}`IsModification.Witness.dense_preimage`),
the strict transform of {lean}`𝟙 S` is the zero ideal sheaf on $`S \times_S S' \cong S'`: the dense
open $`\varphi^{-1}(U)` of the reduced scheme {lean}`S'` is scheme-theoretically dense. -/
theorem strictTransform_id [IsReduced S'] (h : Dense (SetLike.coe (φ ⁻¹ᵁ U))) :
    strictTransform (𝟙 S) φ U = ⊥ := by
  have : IsReduced (pullback (𝟙 S) φ) := isReduced_of_isOpenImmersion (pullback.snd (𝟙 S) φ)
  have hd : Dense (SetLike.coe (strictTransformOpen (𝟙 S) φ U)) := by
    rw [strictTransformOpen_eq_preimage_snd]
    exact h.preimage (pullback.snd (𝟙 S) φ).isOpenEmbedding.isOpenMap
  have : IsDominant (strictTransformOpen (𝟙 S) φ U).ι := AlgebraicGeometry.Opens.isDominant_ι hd
  have := IsSchemeTheoreticallyDominant.of_isDominant (strictTransformOpen (𝟙 S) φ U).ι
  exact (strictTransformOpen (𝟙 S) φ U).ι.ker_eq_bot

/-- *The strict transform along a blowup is the blowup of the inverse image of the centre.* For the
blowup $`b : \operatorname{Bl}_I S \longrightarrow S` of an ideal sheaf {lean}`I` and the open
$`U = S \setminus V(I)`, the strict transform of $`f : X \longrightarrow S` is the ideal sheaf of
the closed immersion $`\operatorname{Bl} X \longrightarrow X \times_S \operatorname{Bl}_I S`, with
$`X` blown up along {lean}`I.comap f` (Stacks, Lemma 31.34.2 (080E)). -/
@[stacks 080E]
theorem strictTransform_blowupToBase (I : S.IdealSheafData) :
    strictTransform f I.blowupToBase I.support.compl = (I.blowupBaseChangeHom f).ker :=
  (I.ker_blowupBaseChangeHom f).symm

end AlgebraicGeometry.Scheme.Hom
