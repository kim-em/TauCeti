/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Atlas
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Orientation.Sign
public import TauCeti.Geometry.Manifold.Orientation.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting an orientation to an open subset

An open subset $`U` of a manifold $`M`, charted by the restrictions of the charts of $`M`, includes
into $`M` by a local diffeomorphism ({name}`TauCeti.isLocalDiffeomorph_subtype_val`). So every
orientation of $`M` pulls back to an orientation of $`U`
({forward}`TauCeti.Manifold.Orientation.restrict`), the unique one for which the inclusion preserves
orientation. Its tangent orientation at a point is that of $`M`, read through the canonical
identification {name}`TauCeti.Manifold.tangentSpaceOpenEquiv` of the tangent spaces
({forward}`TauCeti.Manifold.Orientation.map_orientationAt_restrict`).

Restriction is compatible with the usual sources of orientations and with maps.

* *Successive restrictions.* For open subsets $`U \le W`, the inclusion of $`U` into $`W` preserves
  the orientations restricted from $`M`.
* *Restricted maps.* Let $`f : U \to V` be the restriction of a map $`A : M \to M'` to open subsets,
  that is {forward_lean}`Subtype.val ∘ f = A ∘ Subtype.val`. Then $`f` preserves (reverses) the
  restricted orientations at $`x` exactly when $`A` preserves (reverses) orientation at $`x`
  ({forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_iff_of_comp_eq`), so it
  has the orientation sign of $`A`
  ({forward}`TauCeti.Manifold.Orientation.orientationSign_restrict_of_comp_eq`). No open subset
  needs to be a product or a preimage: any $`U` with $`A(U) \subseteq V` gives such an $`f`.
* *Products.* The inclusion of $`U \times V` into an open subset of $`M \times M'` preserves
  orientation from the product of the restricted orientations to the restriction of the product
  orientation
  ({forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_prod_restrict_of_comp_eq`).
* *Top forms.* The restriction of the orientation of a nowhere-vanishing top form is the
  orientation of its restriction ({forward}`TauCeti.Manifold.Orientation.restrict_ofTopForm`).
* *Oriented atlases.* When the coordinate changes of $`M` preserve orientation, so do those of
  the open submanifold $`U`, whose charts are the restrictions of the charts of $`M`; the
  restriction of the orientation of the atlas of $`M` is the orientation of the atlas of $`U`
  ({forward}`TauCeti.Manifold.Orientation.restrict_isOrientedAtlas_orientation`).

## Main definitions

* {forward}`TauCeti.Manifold.Orientation.restrict`: the restriction of an orientation to an open
  subset.

## Main results

* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict`: the inclusion of the
  open subset preserves orientation from the restriction.
* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_inclusion`: for open
  subsets $`U \le W`, the inclusion of $`U` into $`W` preserves the restricted orientations.
* {forward}`TauCeti.Manifold.Orientation.eq_restrict_iff`: this property characterizes the
  restriction.
* {forward}`TauCeti.Manifold.Orientation.restrict_neg`: restriction commutes with taking the
  opposite orientation.
* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_comp_subtype_val_iff`,
  {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_iff_subtype_val_comp`: a
  map preserves orientation on an open source, or into an open target, exactly as it does on the
  ambient manifolds.
* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_iff_of_comp_eq`,
  {forward}`TauCeti.Manifold.Orientation.isOrientationReversingAt_restrict_iff_of_comp_eq`,
  {forward}`TauCeti.Manifold.Orientation.orientationSign_restrict_of_comp_eq`: restricted maps.
* {forward}`TauCeti.Manifold.Orientation.isOrientationPreservingAt_prod_restrict_of_comp_eq`:
  restriction commutes with products.
* {forward}`TauCeti.Manifold.Orientation.restrict_ofTopForm`: restriction of the orientation of a
  top form.
* {forward}`TauCeti.Manifold.Orientation.restrict_isOrientedAtlas_orientation`: restriction of the
  orientation of an oriented atlas.
* {forward}`TauCeti.Manifold.Orientation.map_orientationAt_restrict`,
  {forward}`TauCeti.Manifold.Orientation.orientationAt_restrict`: the tangent orientations of the
  restriction.
-/

public section

noncomputable section

open TopologicalSpace TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} [Fintype ι]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The restriction of an orientation of {lean}`M` to the open subset {lean}`U`: its pullback along
the inclusion $`U \to M`. -/
def restrict (o : Orientation I M ι) (U : Opens M) : Orientation I U ι :=
  o.pullback contMDiff_subtypeVal
    (fun x ↦ (isLocalDiffeomorph_subtype_val (n := 1) x).isInvertible_mfderiv one_ne_zero)
    o.card_eq

/-- The inclusion of an open subset preserves orientation from the restricted orientation. -/
@[simp]
theorem isOrientationPreservingAt_restrict (o : Orientation I M ι) (U : Opens M) (x : U) :
    IsOrientationPreservingAt (o.restrict U) o Subtype.val x :=
  isOrientationPreservingAt_pullback _ _ _ _ x

/-- The tangent orientation of the restriction of {lean}`o` to {lean}`U` at {lean}`x` is the tangent
orientation of {lean}`o` at {lean}`x`, through the canonical identification of the tangent spaces of
{lean}`U` and {lean}`M`. -/
theorem map_orientationAt_restrict (o : Orientation I M ι) (U : Opens M) (x : U) :
    _root_.Orientation.map ι (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv
      ((o.restrict U).orientationAt x) = o.orientationAt x :=
  map_orientationAt_pullback _ _ _ _ x _ (mfderiv_subtype_val x).symm

/-- The tangent orientation of the restriction of {lean}`o` to {lean}`U` at {lean}`x` is the tangent
orientation of {lean}`o` at {lean}`x`, both tangent spaces being read as {lean}`E`. -/
@[simp]
theorem orientationAt_restrict (o : Orientation I M ι) (U : Opens M) (x : U) :
    (o.restrict U).orientationAt x = o.orientationAt x := by
  rw [← map_orientationAt_restrict o U x]
  -- The canonical identification of the tangent spaces of `U` and `M` is the identity of `E`.
  have hrefl : (tangentSpaceOpenEquiv (I := I) x).toLinearEquiv = LinearEquiv.refl ℝ E :=
    LinearEquiv.ext (tangentSpaceOpenEquiv_apply x)
  rw [hrefl]
  exact (Equiv.ext_iff.mp (_root_.Orientation.map_refl (R := ℝ) (M := E) ι) _).symm

/-- For open subsets $`U \le W`, the inclusion of {lean}`U` into {lean}`W` preserves the
orientations restricted from {lean}`M`. -/
@[simp]
theorem isOrientationPreservingAt_restrict_inclusion (o : Orientation I M ι) {U W : Opens M}
    (h : U ≤ W) (x : U) :
    IsOrientationPreservingAt (o.restrict U) (o.restrict W) (Opens.inclusion h) x :=
  -- The inclusion of `W` into `M` after the inclusion of `U` into `W` is the inclusion of `U`.
  .of_comp (o.isOrientationPreservingAt_restrict W _) (o.isOrientationPreservingAt_restrict U x)
    ((contMDiff_inclusion h).mdifferentiableAt one_ne_zero)

/-- Restricting the opposite orientation gives the opposite of the restriction. -/
@[simp]
theorem restrict_neg (o : Orientation I M ι) (U : Opens M) : (-o).restrict U = -o.restrict U :=
  pullback_neg ..

/-- The restriction is the only orientation of {lean}`U` from which the inclusion into {lean}`M`
preserves orientation at every point. -/
theorem eq_restrict_iff {o : Orientation I M ι} {U : Opens M} {o' : Orientation I U ι} :
    o' = o.restrict U ↔ ∀ x, IsOrientationPreservingAt o' o Subtype.val x :=
  eq_pullback_iff _ _ _ _

/-! ### Maps on open subsets -/

/-- A map preserves orientation at a point of an open subset {lean}`U` of its source, from the
restricted orientation, exactly when it preserves orientation there on all of its source. -/
@[simp]
theorem isOrientationPreservingAt_restrict_comp_subtype_val_iff (o : Orientation I M ι)
    {U : Opens M} (o' : Orientation I' M' ι) (f : M → M') (x : U) :
    IsOrientationPreservingAt (o.restrict U) o' (f ∘ Subtype.val) x ↔
      IsOrientationPreservingAt o o' f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (o.isOrientationPreservingAt_restrict U x)⟩
  obtain ⟨e, he, hmap⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp h
  -- Precompose the derivative of `f ∘ Subtype.val` with the identification of tangent spaces.
  refine (isOrientationPreservingAt_iff _ _ _ _).mpr
    ⟨(tangentSpaceOpenEquiv (I := I) x).symm.trans e, ?_, ?_⟩
  · ext v
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      tangentSpaceOpenEquiv_symm_apply]
    exact (congrArg (· v) he).trans (mfderiv_comp_subtype_val_apply (x := x) v)
  · simpa [_root_.Orientation.map_trans, ← map_orientationAt_restrict o U x,
      -orientationAt_restrict] using hmap

/-- A map into an open subset {lean}`V` of a manifold preserves orientation at a point, for the
restricted orientation of {lean}`V`, exactly when its composition with the inclusion of {lean}`V`
does. -/
theorem isOrientationPreservingAt_restrict_iff_subtype_val_comp (o : Orientation I M ι)
    {V : Opens M'} (o' : Orientation I' M' ι) (f : M → V) (x : M) :
    IsOrientationPreservingAt o (o'.restrict V) f x ↔
      IsOrientationPreservingAt o o' (Subtype.val ∘ f) x :=
  ⟨fun h ↦ (o'.isOrientationPreservingAt_restrict V (f x)).comp h, fun h ↦
    (o'.isOrientationPreservingAt_restrict V (f x)).of_comp h
      (mdifferentiableAt_subtype_val_comp_iff.mp
        (mdifferentiableAt_of_isInvertible_mfderiv h.isInvertible_mfderiv))⟩

/-- *Restricted maps preserve the restricted orientations.* Let $`f : U \to V` be the restriction of
a map $`A : M \to M'` to open subsets {lean}`U` and {lean}`V`, that is
{lean}`Subtype.val ∘ f = A ∘ Subtype.val`. Then {lean}`f` preserves the restricted orientations at
{lean}`x` exactly when {lean}`A` preserves orientation at {lean}`x`. -/
theorem isOrientationPreservingAt_restrict_iff_of_comp_eq {U : Opens M} {V : Opens M'}
    {f : U → V} {A : M → M'} (hcomp : Subtype.val ∘ f = A ∘ Subtype.val)
    (o : Orientation I M ι) (o' : Orientation I' M' ι) (x : U) :
    IsOrientationPreservingAt (o.restrict U) (o'.restrict V) f x ↔
      IsOrientationPreservingAt o o' A x := by
  rw [isOrientationPreservingAt_restrict_iff_subtype_val_comp, hcomp,
    isOrientationPreservingAt_restrict_comp_subtype_val_iff]

/-- *Restricted maps reverse the restricted orientations.* Let $`f : U \to V` be the restriction of
a map $`A : M \to M'` to open subsets {lean}`U` and {lean}`V`. Then {lean}`f` reverses the
restricted orientations at {lean}`x` exactly when {lean}`A` reverses orientation at {lean}`x`. -/
theorem isOrientationReversingAt_restrict_iff_of_comp_eq {U : Opens M} {V : Opens M'}
    {f : U → V} {A : M → M'} (hcomp : Subtype.val ∘ f = A ∘ Subtype.val)
    (o : Orientation I M ι) (o' : Orientation I' M' ι) (x : U) :
    IsOrientationReversingAt (o.restrict U) (o'.restrict V) f x ↔
      IsOrientationReversingAt o o' A x := by
  rw [← isOrientationPreservingAt_neg_right, ← restrict_neg,
    isOrientationPreservingAt_restrict_iff_of_comp_eq hcomp, isOrientationPreservingAt_neg_right]

/-- A restriction $`f : U \to V` of a map $`A : M \to M'` to open subsets has, for the restricted
orientations, the orientation sign of {lean}`A` at every point. -/
theorem orientationSign_restrict_of_comp_eq {U : Opens M} {V : Opens M'} {f : U → V}
    {A : M → M'} (hcomp : Subtype.val ∘ f = A ∘ Subtype.val) (o : Orientation I M ι)
    (o' : Orientation I' M' ι) (x : U) :
    orientationSign (o.restrict U) (o'.restrict V) f x = orientationSign o o' A x := by
  have hp := isOrientationPreservingAt_restrict_iff_of_comp_eq hcomp o o' x
  have hr := isOrientationReversingAt_restrict_iff_of_comp_eq hcomp o o' x
  classical
  rw [orientationSign_def, orientationSign_def]
  exact if_congr hp rfl (if_congr hr rfl rfl)

/-- *Restriction commutes with products.* Let {lean}`U` and {lean}`V` be open subsets of {lean}`M`
and {lean}`M'`, and let $`g : U \times V \to W` be the inclusion of $`U \times V` into an open
subset {lean}`W` of $`M \times M'`, that is
{lean}`Subtype.val ∘ g = Prod.map Subtype.val Subtype.val`. Then {lean}`g` preserves orientation
from the product of the restricted orientations to the restriction of the product orientation. -/
theorem isOrientationPreservingAt_prod_restrict_of_comp_eq {m n : ℕ} {U : Opens M}
    {V : Opens M'} {W : Opens (M × M')} {g : U × V → W}
    (hg : Subtype.val ∘ g = Prod.map Subtype.val Subtype.val) (o : Orientation I M (Fin m))
    (o' : Orientation I' M' (Fin n)) (z : U × V) :
    IsOrientationPreservingAt ((o.restrict U).prod (o'.restrict V)) ((o.prod o').restrict W) g
      z := by
  rw [isOrientationPreservingAt_restrict_iff_subtype_val_comp, hg]
  exact (o.isOrientationPreservingAt_restrict U z.1).prodMap
    (o'.isOrientationPreservingAt_restrict V z.2)

/-! ### Orientations of top forms and of oriented atlases -/

/-- The restriction to an open subset {lean}`U` of the orientation of a nowhere-vanishing top form
{lean}`φ` is the orientation of the restriction of {lean}`φ` to {lean}`U`. -/
@[simp]
theorem restrict_ofTopForm {k : ℕ} (hk : Module.finrank ℝ E = k) (φ : RoughForm I M ℝ k)
    (hφ : IsSmoothForm I 0 φ) (h0 : ∀ x, φ x ≠ 0) (U : Opens M) :
    (ofTopForm hk φ hφ h0).restrict U =
      ofTopForm hk (mpullback I I (Subtype.val : U → M) φ) (hφ.mpullback contMDiff_subtypeVal)
        (fun x ↦ by rw [mpullback_subtype_val_apply]; exact h0 x) :=
  (eq_restrict_iff.mpr fun _ ↦
    isOrientationPreservingAt_ofTopForm_of_mpullback_eq_smul hk hk _ _ _ _ one_pos
      (one_smul ℝ _).symm).symm

/-- *Oriented atlases of open subsets.* If the coordinate changes of {lean}`M` preserve orientation,
so do those of an open subset {lean}`U`, whose charts are the restrictions of the charts of
{lean}`M`. For every model orientation, the restriction to {lean}`U` of the orientation of the atlas
of {lean}`M` is then the orientation of the atlas of {lean}`U`. -/
@[simp]
theorem restrict_isOrientedAtlas_orientation {n : ℕ∞ω} [NeZero n] [IsManifold I n M]
    [HasGroupoid M (orientationPreservingGroupoid I)] (U : Opens M)
    (model : _root_.Orientation ℝ E ι) (hι : Fintype.card ι = Module.finrank ℝ E) :
    ((isOrientedAtlas_atlas I n M).orientation model hι).restrict U =
      (isOrientedAtlas_atlas I n U).orientation model hι := by
  -- In the preferred charts both orientations read as the model orientation.
  ext x
  rw [orientationAt_restrict,
    IsOrientedAtlas.orientationAt_orientation _ _ _ (chart_mem_atlas H (x : M)),
    IsOrientedAtlas.orientationAt_orientation _ _ _ (chart_mem_atlas H x)]

end TauCeti.Manifold.Orientation
