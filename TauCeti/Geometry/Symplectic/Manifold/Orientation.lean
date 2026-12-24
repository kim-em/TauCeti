/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Topology.VectorBundle.Complex.Orientation

import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Normed.Module.Alternating.Tame
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Symplectic.ExistsCompatible
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic orientation of a symplectic manifold and the complex orientation of an almost
complex manifold

A fiberwise nondegenerate smooth two-form $`\sigma` on a manifold $`M` makes each tangent space a
symplectic vector space, which carries its symplectic orientation
({name}`TauCeti.SymplecticForm.orientation`, the orientation of its Darboux bases). These tangent
orientations form an orientation of $`M`, the *symplectic orientation*
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`. Classically it is the orientation in
which the volume form $`\sigma^n` is positive. Closedness of $`\sigma` plays no role, so the
construction applies to any almost symplectic manifold, and in particular to every symplectic
manifold.

The tangent orientations are locally constant because the linear symplectic orientation is locally
constant in the form. Read in a trivialization of the tangent bundle near $`b`, the forms
$`\sigma_x` are symplectic forms on the model space depending continuously on $`x`. An almost
complex structure $`J` tamed by $`\sigma_b` is still tamed by $`\sigma_x` for $`x` near $`b`,
because taming a fixed $`J` is an open condition on alternating two-forms
({name}`ContinuousAlternatingMap.isOpen_setOf_forall_ne_zero_pos`). Symplectic forms taming a common
almost complex structure have the same orientation
({name}`TauCeti.SymplecticForm.Tames.orientation_eq`).

A smooth map between manifolds of the same dimension pulling one nondegenerate form back to another
preserves their symplectic orientations
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation`): its
differential is injective, because the pulled back form is nondegenerate, and hence invertible. In
particular symplectomorphisms, and local diffeomorphisms pulling one form back to the other,
preserve the symplectic orientation.

An almost complex structure $`J` on $`M` orients each tangent space by its complex orientation
({name}`TauCeti.AlmostComplexStructure.orientation`), in which the $`J`-adapted bases
$`(v_1, J v_1, \ldots, v_n, J v_n)` are positive. These form the *complex orientation*
{forward}`TauCeti.SmoothAlmostComplexStructure.orientation` of $`M`: it is the complex orientation
{name}`TauCeti.Bundle.ContinuousComplexStructure.orientation` of the tangent bundle, whose local
constancy uses only the continuity of $`J`. The symplectic orientation of any two-form taming $`J`
is the complex orientation ({forward}`TauCeti.SmoothTwoForm.Tames.orientation_eq`), and on a complex
manifold the complex orientation is the canonical orientation
({forward}`TauCeti.SmoothAlmostComplexStructure.orientation_ofComplexManifold`). A map between
almost complex manifolds of the same dimension whose differential is injective and complex linear
preserves the complex orientations
({forward}`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_orientation`), since
complex linear equivalences carry complex orientations to complex orientations
({name}`TauCeti.AlmostComplexStructure.map_orientation`).

Rescaling $`\sigma` by $`c > 0` keeps its symplectic orientation, and so does rescaling by $`c < 0`
in dimension $`4m`, while in dimension $`4m + 2` a negative factor reverses it
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg_of_odd`), as for the linear
rescaling {name}`TauCeti.SymplecticForm.orientation_rescale`.

The symplectic orientation of a product form $`\sigma \oplus \tau` on $`M \times N` is the product
orientation of the symplectic orientations of $`\sigma` and $`\tau`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_prod`), and the symplectic orientation
of a constant symplectic form on a vector space is its constant linear symplectic orientation
({forward}`TauCeti.SymplecticForm.orientation_constSmooth`).

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation`: the symplectic orientation of a
  manifold with a fiberwise nondegenerate two-form.
* {forward}`TauCeti.SmoothAlmostComplexStructure.orientation`: the complex orientation of an almost
  complex manifold.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation`: its tangent
  orientation at $`x` is the symplectic orientation of the tangent space at $`x`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.orientation_reindex_eq_orientationAt`: the
  $`J`-adapted bases are positive for the complex orientation.
* {forward}`TauCeti.SmoothAlmostComplexStructure.toVectorBundleOrientation_orientation`: the
  underlying tangent bundle orientation is the complex orientation of the complex vector bundle
  $`(TM, J)`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.isOrientationPreservingAt_orientation`: maps with
  injective complex-linear differentials between almost complex manifolds of the same dimension
  preserve the complex orientations.
* {forward}`TauCeti.SmoothTwoForm.Tames.orientation_eq`: the symplectic orientation of a form taming
  $`J` is the complex orientation of $`J`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.orientation_ofComplexManifold`: on a complex
  manifold, the complex orientation is the canonical orientation
  {name}`TauCeti.complexManifoldOrientation`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isOrientationPreservingAt_orientation`: smooth
  maps between manifolds of the same dimension pulling one nondegenerate form back to another
  preserve the symplectic orientations.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_pos`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg_of_even`,
  {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_smul_of_neg_of_odd`: rescaling by
  $`c \ne 0` keeps the symplectic orientation, except for $`c < 0` when half the dimension is odd,
  which reverses it.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_prod`: the symplectic orientation of a
  product form is the product of the symplectic orientations.
* {forward}`TauCeti.SymplecticForm.orientation_constSmooth`: the symplectic orientation of a
  constant symplectic form is constant.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Sections 2.1 and 3.1 (the symplectic volume form and the orientation of a symplectic manifold),
  and Chapter 4 (almost complex structures).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 1.1 and Homework 1.
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold Topology ContDiff

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M) {k : ℕ} (hk : finrank ℝ E = k)

/-- The *complex orientation* of an almost complex manifold $`(M, J)`: at each point it is the
complex orientation of the tangent space, in which the {lean}`J`-adapted bases
$`(v_1, J v_1, \ldots, v_n, J v_n)` are positive. -/
def orientation : Manifold.Orientation I M (Fin k) :=
  Manifold.Orientation.ofVectorBundleOrientation (Module.finBasisOfFinrankEq ℝ E hk).orientation
    ((Fintype.card_fin k).trans hk.symm)
    ((J.toContMDiff 0).toContinuousComplexStructure.orientation hk)

/-- The tangent orientation of the complex orientation at {lean}`x` is the complex orientation of
the tangent space at {lean}`x`. -/
@[simp]
theorem orientationAt_orientation (x : M) :
    (J.orientation hk).orientationAt x = (J.almostComplexStructureAt x).orientation hk := by
  rw [orientation, Manifold.Orientation.orientationAt_ofVectorBundleOrientation,
    Bundle.ContinuousComplexStructure.orientation_apply,
    ContMDiffAlmostComplexStructure.toContinuousComplexStructure_almostComplexStructureAt]
  -- Changing the regularity of `J` leaves its pointwise structures unchanged.
  congr 1
  ext v
  rw [ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply, toContMDiff_apply,
    almostComplexStructureAt_apply]

/-- The orientation of the tangent bundle underlying the complex orientation is the complex
orientation of the complex vector bundle $`(TM, J)`, with {lean}`J` read at any regularity
{lean}`n`.
-/
theorem toVectorBundleOrientation_orientation (n : ℕ∞) :
    (J.orientation hk).toVectorBundleOrientation =
      (J.toContMDiff n).toContinuousComplexStructure.orientation hk := by
  ext x
  rw [Manifold.Orientation.toVectorBundleOrientation_apply, orientationAt_orientation,
    Bundle.ContinuousComplexStructure.orientation_apply,
    ContMDiffAlmostComplexStructure.toContinuousComplexStructure_almostComplexStructureAt,
    toContMDiff_almostComplexStructureAt]

/-- *{lean}`J`-adapted bases are positive for the complex orientation.* Every {lean}`J`-adapted
basis $`(v_1, J v_1, \ldots, v_n, J v_n)` of the tangent space at {lean}`x`, listed in this
interleaved order, is positive. -/
theorem orientation_reindex_eq_orientationAt {x : M} {n : ℕ}
    {b : Basis (Fin n × Fin 2) ℝ (TangentSpace I x)} (hb : ∀ i, b (i, 1) = J x (b (i, 0)))
    (h : n * 2 = k) :
    (b.reindex (finProdFinEquiv.trans (finCongr h))).orientation =
      (J.orientation hk).orientationAt x := by
  rw [orientationAt_orientation]
  exact (J.almostComplexStructureAt x).orientation_reindex
    (fun i ↦ (hb i).trans (J.almostComplexStructureAt_apply x _).symm) hk h

/-- The complex orientation does not depend on the proof of the dimension that indexes it: for
$`e : k_1 = k_2`, reindexing the complex orientation along {lean}`Fin k₁ ≃ Fin k₂` gives the complex
orientation indexed by {lean}`k₂`. -/
theorem orientation_reindex_finCongr {k₁ k₂ : ℕ} (h₁ : finrank ℝ E = k₁)
    (h₂ : finrank ℝ E = k₂) (e : k₁ = k₂) :
    (J.orientation h₁).reindex (finCongr e) = J.orientation h₂ := by
  subst e
  ext x
  simp

/-- *{lean}`J`-adapted frames of a surface are positive for the complex orientation.* On a surface,
every basis $`(v, J(v))` of the tangent space at {lean}`x` is positive. -/
theorem orientation_eq_orientationAt_of_apply_one_eq (h2 : finrank ℝ E = 2) {x : M}
    {b : Basis (Fin 2) ℝ (TangentSpace I x)} (hb : b 1 = J x (b 0)) :
    b.orientation = (J.orientation h2).orientationAt x := by
  have h : 1 * 2 = 2 := rfl
  have hb' : ∀ i, b.reindex (finProdFinEquiv.trans (finCongr h)).symm (i, 1) =
      J x (b.reindex (finProdFinEquiv.trans (finCongr h)).symm (i, 0)) := fun i ↦ by
    rw [Subsingleton.elim i 0, Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_symm]
    exact hb
  rw [← J.orientation_reindex_eq_orientationAt h2 hb' h]
  congr 1
  exact Basis.eq_of_apply_eq fun i ↦ by simp

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {J₂ : SmoothAlmostComplexStructure I₂ M₂}

/-- *Complex-linear differentials preserve the complex orientations.* A map {lean}`f` between almost
complex manifolds of the same dimension whose differential at {lean}`x` is injective and intertwines
{lean}`J` and {lean}`J₂` preserves the complex orientations at {lean}`x`. -/
theorem isOrientationPreservingAt_orientation (hk₂ : finrank ℝ E₂ = k) {f : M → M₂} {x : M}
    (hD : ∀ v, mfderiv I I₂ f x (J x v) = J₂ (f x) (mfderiv I I₂ f x v))
    (hinj : Function.Injective (mfderiv I I₂ f x)) :
    Manifold.Orientation.IsOrientationPreservingAt (J.orientation hk) (J₂.orientation hk₂) f x := by
  -- The differential is invertible, since the two tangent spaces have the same dimension.
  let e := (LinearEquiv.ofInjectiveOfFinrankEq (mfderiv I I₂ f x).toLinearMap hinj
    (hk.trans hk₂.symm)).toContinuousLinearEquiv
  have he : (e : TangentSpace I x →L[ℝ] TangentSpace I₂ (f x)) = mfderiv I I₂ f x :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv']
      exact LinearMap.congr_fun
        (LinearEquiv.coe_ofInjectiveOfFinrankEq _ hinj (hk.trans hk₂.symm)) v
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ f x e he,
    orientationAt_orientation, orientationAt_orientation]
  -- The differential intertwines the two almost complex structures.
  refine AlmostComplexStructure.map_orientation
    ((isComplexLinearMap_iff_apply _ _ _).2 fun v ↦ ?_) hk
  have he' (w : TangentSpace I x) : e w = mfderiv I I₂ f x w := DFunLike.congr_fun he w
  simp only [almostComplexStructureAt_toLinearMap, ContinuousLinearMap.coe_coe]
  exact (he' _).trans ((hD v).trans (congrArg _ (he' v).symm))

end Transport

section ComplexManifold

open scoped ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- *The complex orientation of a complex manifold.* The complex orientation of the almost
complex structure of a complex manifold is its canonical orientation
{name}`TauCeti.complexManifoldOrientation`. -/
theorem orientation_ofComplexManifold :
    (ofComplexManifold E M).orientation (finrank_real_of_complex E) =
      complexManifoldOrientation E M :=
  Manifold.Orientation.ext fun x ↦ by
    -- On every tangent space, which is `E`, the structure is multiplication by `i`.
    have h : (ofComplexManifold E M).almostComplexStructureAt x =
        AlmostComplexStructure.ofComplexModule E :=
      AlmostComplexStructure.ext fun v ↦ (almostComplexStructureAt_apply _ x v).trans
        ((ofComplexManifold_apply (E := E) (M := M) x v).trans
          (AlmostComplexStructure.ofComplexModule_apply (V := E) v).symm)
    rw [orientationAt_orientation, orientationAt_complexManifoldOrientation_eq_complexOrientation,
      h]
    exact (AlmostComplexStructure.orientation_ofComplexModule E _).trans (by simp)

end ComplexManifold

end SmoothAlmostComplexStructure

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {k : ℕ}

namespace IsNondegenerate

variable (hσ : σ.IsNondegenerate) (hk : finrank ℝ E = k)

omit [FiniteDimensional ℝ E] in
/-- Read in the preferred trivialization of the tangent bundle at {lean}`b`, the tangent symplectic
form at {lean}`x` is the coordinate expression of {lean}`σ` in the chart at {lean}`b`. -/
private theorem transport_symplecticFormAt_apply {b x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) b).baseSet) (u v : E) :
    (hσ.symplecticFormAt x).transport
        ((trivializationAt E (TangentSpace I) b).linearEquivAt ℝ x hx) u v =
      RoughForm.inChartAt (I := I) σ.val b (extChartAt I b x) ![u, v] := by
  have hx' : x ∈ (chartAt H b).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  rw [SymplecticForm.transport_apply, symplecticFormAt_apply, SmoothBundleForm.eval₂_apply,
    RoughForm.inChartAt_apply,
    (extChartAt I b).left_inv (by simpa only [extChartAt_source] using hx'),
    ← TangentBundle.symmL_trivializationAt hx']
  congr 1
  ext i
  fin_cases i <;> simp only [Trivialization.linearEquivAt_symm_apply] <;>
    exact (Trivialization.symmL_apply (R := ℝ) _ hx _).symm

/-- The tangent symplectic orientations are locally constant in the preferred trivializations of
the tangent bundle. -/
private theorem eventually_mapOrientation_orientation_eq (b : M) :
    ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ (trivializationAt E (TangentSpace I) b).baseSet,
      (trivializationAt E (TangentSpace I) b).mapOrientation (Fin k) hx
          ((hσ.symplecticFormAt x).orientation hk) =
        (trivializationAt E (TangentSpace I) b).mapOrientation (Fin k)
          (FiberBundle.mem_baseSet_trivializationAt' b)
          ((hσ.symplecticFormAt b).orientation hk) := by
  set e := trivializationAt E (TangentSpace I) b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  -- The tangent symplectic forms, transported to the model space `E`.
  set ωE : ∀ x, x ∈ e.baseSet → SymplecticForm E := fun x hx ↦
    (hσ.symplecticFormAt x).transport (e.linearEquivAt ℝ x hx)
  have hmap (x : M) (hx : x ∈ e.baseSet) :
      e.mapOrientation (Fin k) hx ((hσ.symplecticFormAt x).orientation hk) =
        (ωE x hx).orientation hk := by
    rw [Trivialization.mapOrientation_apply]
    exact (SymplecticForm.isSymplectomorphism_iff_transport_eq.2 rfl).map_orientation hk
  -- An almost complex structure on `E` tamed by the form at `b` is tamed nearby.
  obtain ⟨J, hJ⟩ := (ωE b hb).exists_tames
  set g : M → E [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ RoughForm.inChartAt (I := I) σ.val b (extChartAt I b x)
  have hgc : ContinuousAt g b :=
    (((SmoothForm.isSmoothForm σ).continuousOn_inChartAt b).comp (continuousOn_extChartAt b)
      (extChartAt I b).mapsTo).continuousAt (extChartAt_source_mem_nhds b)
  have hpos := hgc.eventually_mem <| (ContinuousAlternatingMap.isOpen_setOf_forall_ne_zero_pos
    (LinearMap.toContinuousLinearMap J.toLinearMap)).mem_nhds fun u hu ↦ by
      rw [LinearMap.coe_toContinuousLinearMap', ← transport_symplecticFormAt_apply hσ hb]
      exact hJ u hu
  filter_upwards [hpos, e.open_baseSet.mem_nhds hb] with x hx _ hxe'
  rw [hmap, hmap]
  refine SymplecticForm.Tames.orientation_eq (fun u hu ↦ ?_) hJ hk
  have := hx u hu
  rwa [LinearMap.coe_toContinuousLinearMap', ← transport_symplecticFormAt_apply hσ hxe'] at this

/-- The *symplectic orientation* of a manifold {lean}`M` carrying a fiberwise nondegenerate smooth
two-form {lean}`σ`, for instance a symplectic form: at each point it is the symplectic orientation
of the tangent space, in which the Darboux bases $`(q_1, p_1, \ldots, q_n, p_n)` of $`\sigma_x` are
positive. -/
def orientation : Manifold.Orientation I M (Fin k) :=
  Manifold.Orientation.ofVectorBundleOrientation (Module.finBasisOfFinrankEq ℝ E hk).orientation
    ((Fintype.card_fin k).trans hk.symm)
    ⟨fun x ↦ (hσ.symplecticFormAt x).orientation hk,
      hσ.eventually_mapOrientation_orientation_eq hk⟩

/-- The tangent orientation of the symplectic orientation at {lean}`x` is the symplectic orientation
of the tangent space at {lean}`x`. -/
@[simp]
theorem orientationAt_orientation (x : M) :
    (hσ.orientation hk).orientationAt x = (hσ.symplecticFormAt x).orientation hk := by
  rw [orientation, Manifold.Orientation.orientationAt_ofVectorBundleOrientation,
    VectorBundleOrientation.coe_mk]

section Rescale

variable {c : ℝ}

/-- *Positive rescaling preserves the symplectic orientation.* For $`c > 0` the symplectic
orientation of $`c \cdot \sigma` is that of {lean}`σ`. -/
theorem orientation_smul_of_pos (hc : 0 < c) :
    (hσ.smul c hc.ne').orientation hk = hσ.orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    rw [orientationAt_orientation, orientationAt_orientation, hσ.symplecticFormAt_smul c _ x]
    exact (hσ.symplecticFormAt x).orientation_rescale_of_pos hc hk

/-- *Negative rescaling in dimension $`4m`.* For $`c < 0`, the symplectic orientation of
$`c \cdot \sigma` is that of {lean}`σ` when half the dimension, $`k / 2`, is even: the volume form
$`(c \cdot \sigma)^{k / 2}` is $`c^{k / 2} \sigma^{k / 2}`, a positive multiple of
$`\sigma^{k / 2}`. -/
theorem orientation_smul_of_neg_of_even (hc : c < 0) (he : Even (k / 2)) :
    (hσ.smul c hc.ne).orientation hk = hσ.orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    rw [orientationAt_orientation, orientationAt_orientation, hσ.symplecticFormAt_smul c _ x]
    exact (hσ.symplecticFormAt x).orientation_rescale_of_neg_of_even hc he hk

/-- *Negative rescaling in dimension $`4m + 2`.* For $`c < 0`, the symplectic orientation of
$`c \cdot \sigma` is the opposite of that of {lean}`σ` when half the dimension, $`k / 2`, is odd:
the volume form $`(c \cdot \sigma)^{k / 2}` is $`c^{k / 2} \sigma^{k / 2}`, a negative multiple of
$`\sigma^{k / 2}`. -/
theorem orientation_smul_of_neg_of_odd (hc : c < 0) (ho : Odd (k / 2)) :
    (hσ.smul c hc.ne).orientation hk = -hσ.orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    rw [orientationAt_orientation, Manifold.Orientation.orientationAt_neg,
      orientationAt_orientation, hσ.symplecticFormAt_smul c _ x]
    exact (hσ.symplecticFormAt x).orientation_rescale_of_neg_of_odd hc ho hk

end Rescale

section Transport

variable {E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {σ₂ : SmoothTwoForm I₂ M₂}

/-- *Symplectic maps preserve the symplectic orientation.* A smooth map {lean}`f` between manifolds
of the same dimension which pulls a nondegenerate two-form {lean}`σ₂` back to {lean}`σ` preserves
the symplectic orientations at every point. This applies to symplectomorphisms and to local
diffeomorphisms such as covering maps; no global injectivity of {lean}`f` is needed. -/
theorem isOrientationPreservingAt_orientation (hσ₂ : σ₂.IsNondegenerate)
    (hk₂ : finrank ℝ E₂ = k) {f : M → M₂} (hf : ContMDiff I I₂ ∞ f)
    (hfσ : SmoothForm.mpullback f hf σ₂ = σ) (x : M) :
    Manifold.Orientation.IsOrientationPreservingAt (hσ.orientation hk) (hσ₂.orientation hk₂) f
      x := by
  have hD (v w : TangentSpace I x) : hσ₂.symplecticFormAt (f x) (mfderiv I I₂ f x v)
      (mfderiv I I₂ f x w) = hσ.symplecticFormAt x v w := by
    rw [symplecticFormAt_apply, symplecticFormAt_apply, ← hfσ, SmoothForm.eval₂_mpullback]
  -- The differential is injective since it pulls the nondegenerate `σ₂` back to `σ`, and the two
  -- tangent spaces have the same dimension, so it is invertible.
  have hinj : Function.Injective (mfderiv I I₂ f x) :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ (hσ.symplecticFormAt x).separatingLeft v
      fun w ↦ (hD v w).symm.trans (by simp [hv])
  let e := (LinearEquiv.ofInjectiveOfFinrankEq (mfderiv I I₂ f x).toLinearMap hinj
    (hk.trans hk₂.symm)).toContinuousLinearEquiv
  rw [Manifold.Orientation.isOrientationPreservingAt_iff]
  refine ⟨e, rfl, ?_⟩
  rw [orientationAt_orientation, orientationAt_orientation]
  exact ((SymplecticForm.isSymplectomorphism_iff (e := e.toLinearEquiv)).2 hD).map_orientation hk

end Transport

section Prod

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {τ : SmoothTwoForm J N} {m n : ℕ}

/-- *The symplectic orientation of a product.* The symplectic orientation of the product form
$`\sigma \oplus \tau` on $`M \times N` is the product of the symplectic orientations of {lean}`σ`
and {lean}`τ`, with the tangent directions of {lean}`M` first. -/
theorem orientation_prod (hτ : τ.IsNondegenerate) (hm : finrank ℝ E = m) (hn : finrank ℝ F = n) :
    (hσ.prod hτ).orientation (by rw [Module.finrank_prod, hm, hn]) =
      (hσ.orientation hm).prod (hτ.orientation hn) := by
  ext x
  rw [Manifold.Orientation.orientationAt_prod, orientationAt_orientation,
    orientationAt_orientation, orientationAt_orientation]
  -- The identification `T_x (M × N) = T_x₁ M × T_x₂ N` is the identity of `E × F`, and it
  -- carries the tangent form of the product to the linear direct sum of the tangent forms.
  have hid : (Manifold.tangentSpaceProdEquiv (I := I) (J := J) x).toLinearEquiv =
      LinearEquiv.refl ℝ (E × F) :=
    LinearEquiv.ext (Manifold.tangentSpaceProdEquiv_apply x)
  have h := (SymplecticForm.isSymplectomorphism_iff_transport_eq.2
    (hσ.symplecticFormAt_prod hτ x)).map_orientation
      (by rw [Module.finrank_prod, hm, hn] : finrank ℝ (E × F) = m + n)
  rw [hid, SymplecticForm.orientation_prod (hσ.symplecticFormAt x.1) (hτ.symplecticFormAt x.2) hm
    hn] at h
  -- Both tangent spaces are the model space `E × F`, so mapping by its identity changes nothing.
  exact (DFunLike.congr_fun (Orientation.map_refl (R := ℝ) (M := E × F) (Fin (m + n))) _).symm.trans
    h

end Prod

end IsNondegenerate

/-- *Forms taming {lean}`J` induce its complex orientation.* The symplectic orientation of a
two-form {lean}`σ` taming an almost complex structure {lean}`J`, which is nondegenerate, is the
complex orientation of {lean}`J`. -/
theorem Tames.orientation_eq {J : SmoothAlmostComplexStructure I M} (hJ : σ.Tames J)
    (hk : finrank ℝ E = k) : hJ.isNondegenerate.orientation hk = J.orientation hk :=
  Manifold.Orientation.ext fun x ↦ by
    rw [IsNondegenerate.orientationAt_orientation,
      SmoothAlmostComplexStructure.orientationAt_orientation]
    exact (AlmostComplexStructure.orientation_eq_of_tames
      ((hJ.isNondegenerate.tames_iff).1 hJ x) hk).symm

end SmoothTwoForm

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}

/-- The symplectic orientation of a constant symplectic form on a vector space {lean}`V` is the
constant orientation given at every point by the linear symplectic orientation of the form. -/
@[simp]
theorem orientation_constSmooth (omegaForm : SymplecticForm V) (hk : finrank ℝ V = k) :
    (isNondegenerate_constSmooth omegaForm).orientation hk =
      Manifold.Orientation.model (omegaForm.orientation hk) (by rw [Fintype.card_fin, hk]) := by
  ext x
  rw [SmoothTwoForm.IsNondegenerate.orientationAt_orientation,
    isNondegenerate_constSmooth_symplecticFormAt, Manifold.Orientation.orientationAt_model]
  -- The two sides differ only in reading `V` as its own tangent space at `x`.
  rfl

end SymplecticForm

end TauCeti
