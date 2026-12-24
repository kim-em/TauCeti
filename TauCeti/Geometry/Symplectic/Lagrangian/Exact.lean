/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
public import TauCeti.Geometry.Symplectic.Liouville.Radial.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Exact Lagrangian maps

Let $`\sigma` be a nondegenerate two-form on $`M` with a chosen primitive one-form $`\theta`,
$`\sigma = -d\theta`, so that $`(M, \sigma, \theta)` is an exact symplectic manifold. A Lagrangian
map $`f : N \to M` is *exact*, with primitive $`h : N \to \mathbb{R}`, when $`h` is smooth and
$`f^*\theta = dh` ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap`). The
primitive is part of the data: in Floer theory it is the function from which actions of intersection
points are computed. The predicate applies to embedded and immersed Lagrangians alike, through any
parametrization.

The main facts are:

* *Exactness forces isotropy.* If $`\sigma = -d\theta` and $`f^*\theta = dh` for a smooth $`f`, then
  $`f^*\sigma = -d(dh) = 0`, so $`f` is isotropic. Hence a smooth map with injective differentials
  from a manifold of half the dimension is an exact Lagrangian map exactly when $`f^*\theta` is the
  differential of a smooth function
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_iff_of_finrank`).
* *Uniqueness of primitives.* Two primitives of the same exact Lagrangian map differ by a locally
  constant function, and every such modification is again a primitive
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.isExactLagrangianMap_iff_isLocallyConstant_sub)}`IsExactLagrangianMap.isExactLagrangianMap_iff_isLocallyConstant_sub`).
  On a preconnected source they differ by a constant.
* *Change of primitive.* Replacing $`\theta` by $`\theta + dg` keeps $`f` exact, with primitive
  $`h + g \circ f`.
* *Transport by exact symplectomorphisms.* A diffeomorphism $`\psi : M \to M_2` with
  $`\psi^*\sigma_2 = \sigma` and $`\psi^*\theta_2 = \theta + dg` carries exact Lagrangian maps $`f`
  with primitive $`h` to exact Lagrangian maps $`\psi \circ f` with primitive $`h + g \circ f`, and
  conversely.
* *Isotropic maps into a symplectic vector space.* The radial primitive $`\lambda` of a linear
  symplectic form $`\sigma` on $`V` satisfies $`d\lambda = \sigma`, so the pullback of $`\lambda`
  along a smooth map $`f : M \to V` has exterior derivative the pullback of $`\sigma`. Hence
  $`\lambda` pulls back to a closed one-form along every isotropic map, for instance along a
  Lagrangian immersion. Its periods along closed curves in $`M` are then the symplectic areas of the
  discs these curves bound in $`V`, which is how they measure the area of holomorphic discs with
  Lagrangian boundary.

The cotangent examples, the zero section and the graphs of exact one-forms, are in
{module -checked}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph`.

## Main declarations

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap`: exact Lagrangian maps with
  a specified primitive.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isIsotropicMap_of_mpullback_eq_mextDeriv`:
  exactness forces isotropy.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.isExactLagrangianMap_iff_isLocallyConstant_sub)}`IsExactLagrangianMap.isExactLagrangianMap_iff_isLocallyConstant_sub`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.IsExactLagrangianMap.exists_eq_add_const)}`IsExactLagrangianMap.exists_eq_add_const`:
  uniqueness of primitives, in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_add_mextDeriv_iff`: change of
  primitive one-form.
* {forward}`Diffeomorph.isExactLagrangianMap_comp_iff`: transport by exact symplectomorphisms.
* {forward}`TauCeti.SymplecticForm.isClosed_mpullback_radialPrimitive`: an isotropic map pulls the
  radial primitive back to a closed form.
* {forward}`TauCeti.SymplecticForm.isSmoothForm_mpullback_radialPrimitive_and_mextDeriv_eq_zero`:
  the same for the underlying form, as a smooth one-form with zero exterior derivative.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Sections 3.4 and 9.2.
* P. Seidel, _Fukaya categories and Picard–Lefschetz theory_, Zurich Lectures in Advanced
  Mathematics, EMS, 2008, Section 7a.
-/

public section

noncomputable section

open Manifold Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsNondegenerate

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {θ θ' : SmoothForm I M ℝ 1} {f : N → M}
  {h h' : N → ℝ}

variable (J hσ) in
/-- A map $`f : N \to M` is an *exact Lagrangian map* for the nondegenerate two-form {lean}`σ` and
the one-form {lean}`θ`, with *primitive* $`h : N \to \mathbb{R}`, when it is a Lagrangian map,
{lean}`h` is smooth, and {lean}`f` pulls {lean}`θ` back to $`dh`. It is meant for a primitive
{lean}`θ` of {lean}`σ`, $`\sigma = -d\theta`; for such a {lean}`θ` the isotropy of {lean}`f` follows
from $`f^*\theta = dh`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isIsotropicMap_of_mpullback_eq_mextDeriv`). -/
structure IsExactLagrangianMap (θ : SmoothForm I M ℝ 1) (f : N → M) (h : N → ℝ) : Prop where
  /-- An exact Lagrangian map is a Lagrangian map. -/
  isLagrangianMap : hσ.IsLagrangianMap J f
  /-- The primitive of an exact Lagrangian map is smooth. -/
  contMDiff_primitive : ContMDiff J 𝓘(ℝ) ∞ h
  /-- An exact Lagrangian map pulls the one-form back to the differential of its primitive. -/
  mpullback_eq : mpullback J I f θ.val = mextDeriv (RoughForm.ofFunction J h)

/-- An exact Lagrangian map is a Lagrangian map with a smooth primitive {lean}`h` of the pulled-back
one-form, $`f^*\theta = dh`. -/
theorem isExactLagrangianMap_iff :
    hσ.IsExactLagrangianMap J θ f h ↔ hσ.IsLagrangianMap J f ∧ ContMDiff J 𝓘(ℝ) ∞ h ∧
      mpullback J I f θ.val = mextDeriv (RoughForm.ofFunction J h) :=
  ⟨fun hL ↦ ⟨hL.isLagrangianMap, hL.contMDiff_primitive, hL.mpullback_eq⟩, fun hL ↦ ⟨hL.1, hL.2.1,
      hL.2.2⟩⟩

/-! ### Exactness forces isotropy -/

section Isotropy

variable [IsManifold J ∞ N]

/-- *Exact maps are isotropic.* If $`\sigma = -d\theta` and a smooth map {lean}`f` pulls {lean}`θ`
back to the differential of a $`C^2` function {lean}`h`, then $`f^*\sigma = -d(dh) = 0`, so
{lean}`f` is isotropic for {lean}`σ`. -/
theorem isIsotropicMap_of_mpullback_eq_mextDeriv (hθ : σ = -mextDerivₗ I 1 θ)
    (hf : ContMDiff J I ∞ f) (hh : ContMDiff J 𝓘(ℝ) 2 h)
    (hfh : mpullback J I f θ.val = mextDeriv (RoughForm.ofFunction J h)) :
    hσ.IsIsotropicMap J f := by
  rw [isIsotropicMap_iff_mpullback_eq_zero hf, hθ, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    neg_eq_zero]
  apply Subtype.ext
  rw [mextDerivₗ_apply, SmoothForm.coe_mpullback, hfh, mextDeriv_mextDeriv_ofFunction hh,
    ZeroMemClass.coe_zero]

variable [FiniteDimensional ℝ E]

/-- *Exact Lagrangian maps from half-dimensional manifolds.* For a primitive {lean}`θ` of {lean}`σ`,
a smooth map with injective differentials from a manifold of half the dimension is an exact
Lagrangian map with primitive {lean}`h` exactly when {lean}`h` is smooth and $`f^*\theta = dh`. -/
theorem isExactLagrangianMap_iff_of_finrank (hθ : σ = -mextDerivₗ I 1 θ)
    (hf : ContMDiff J I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv J I f x))
    (hdim : 2 * finrank ℝ E' = finrank ℝ E) :
    hσ.IsExactLagrangianMap J θ f h ↔
      ContMDiff J 𝓘(ℝ) ∞ h ∧ mpullback J I f θ.val = mextDeriv (RoughForm.ofFunction J h) :=
  isExactLagrangianMap_iff.trans ⟨fun hL ↦ hL.2, fun ⟨hh, hfh⟩ ↦
    ⟨(isIsotropicMap_of_mpullback_eq_mextDeriv hθ hf (hh.of_le (by simp)) hfh
      |>.isLagrangianMap_of_finrank hinj hdim), hh, hfh⟩⟩

end Isotropy

/-! ### Uniqueness of primitives -/

namespace IsExactLagrangianMap

variable [IsManifold J 1 N]

/-- *Primitives are unique up to locally constant functions.* Given an exact Lagrangian map with
primitive {lean}`h`, a function {lean}`h'` is another primitive exactly when $`h' - h` is locally
constant. -/
theorem isExactLagrangianMap_iff_isLocallyConstant_sub (hL : hσ.IsExactLagrangianMap J θ f h) :
    hσ.IsExactLagrangianMap J θ f h' ↔ IsLocallyConstant (h' - h) := by
  have hhd : MDifferentiable J 𝓘(ℝ) h := hL.contMDiff_primitive.mdifferentiable (by simp)
  refine ⟨fun hL' ↦ ?_, fun hc ↦ ?_⟩
  · have hh'd : MDifferentiable J 𝓘(ℝ) h' := hL'.contMDiff_primitive.mdifferentiable (by simp)
    rw [← mextDeriv_ofFunction_eq_zero_iff (hh'd.sub hhd)]
    -- `dh' = d(h' - h) + dh`, and `dh' = f^*θ = dh`.
    have hsum := mextDeriv_ofFunction_add (I := J) (hh'd.sub hhd) hhd
    rw [sub_add_cancel, ← hL.mpullback_eq, ← hL'.mpullback_eq] at hsum
    exact add_eq_right.mp hsum.symm
  · -- A locally constant function is smooth, and its differential vanishes.
    have hcs : ContMDiff J 𝓘(ℝ) ∞ (h' - h) := hc.contMDiff
    have hcd : MDifferentiable J 𝓘(ℝ) (h' - h) := hcs.mdifferentiable (by simp)
    have hh' : h' = h + (h' - h) := by abel
    refine ⟨hL.isLagrangianMap, hh' ▸ hL.contMDiff_primitive.add hcs, ?_⟩
    rw [hh', mextDeriv_ofFunction_add hhd hcd, (mextDeriv_ofFunction_eq_zero_iff hcd).mpr hc,
      add_zero, hL.mpullback_eq]

omit [IsManifold J 1 N] in
/-- Adding a constant to the primitive of an exact Lagrangian map gives another primitive. -/
theorem add_const (hL : hσ.IsExactLagrangianMap J θ f h) (c : ℝ) :
    hσ.IsExactLagrangianMap J θ f (fun x ↦ h x + c) :=
  ⟨hL.isLagrangianMap, hL.contMDiff_primitive.add contMDiff_const, by
    rw [hL.mpullback_eq]
    exact funext fun x ↦ (mextDeriv_ofFunction_eq_of_eventuallyEq_add_const
      (Filter.Eventually.of_forall fun _ ↦ rfl)).symm⟩

/-- *Primitives differ by a constant on a connected source.* Two primitives of the same exact
Lagrangian map from a preconnected manifold differ by a constant. -/
theorem exists_eq_add_const [PreconnectedSpace N] (hL : hσ.IsExactLagrangianMap J θ f h)
    (hL' : hσ.IsExactLagrangianMap J θ f h') : ∃ c : ℝ, h' = fun x ↦ h x + c := by
  obtain ⟨c, hc⟩ := (hL.isExactLagrangianMap_iff_isLocallyConstant_sub.mp hL').exists_eq_const
  refine ⟨c, funext fun x ↦ ?_⟩
  have := congrFun hc x
  simp only [Pi.sub_apply, Function.const_apply] at this
  linarith

end IsExactLagrangianMap

/-! ### Change of primitive one-form -/

/-- *Changing the primitive one-form by an exact form.* If $`\theta' = \theta + dg` for a smooth
function {lean}`g` on {lean}`M`, then a smooth map {lean}`f` is an exact Lagrangian map for
{lean}`θ'` with primitive $`h + g \circ f` exactly when it is one for {lean}`θ` with primitive
{lean}`h`. -/
theorem isExactLagrangianMap_add_mextDeriv_iff (hf : ContMDiff J I ∞ f)
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hθ' : θ'.val = θ.val + mextDeriv (RoughForm.ofFunction I g)) :
    hσ.IsExactLagrangianMap J θ' f (h + g ∘ f) ↔ hσ.IsExactLagrangianMap J θ f h := by
  have hgf : ContMDiff J 𝓘(ℝ) ∞ (g ∘ f) := hg.comp hf
  have hgfd : MDifferentiable J 𝓘(ℝ) (g ∘ f) := hgf.mdifferentiable (by simp)
  -- `f^*θ' = f^*θ + d(g ∘ f)`.
  have hpull : mpullback J I f θ'.val =
      mpullback J I f θ.val + mextDeriv (RoughForm.ofFunction J (g ∘ f)) := by
    rw [hθ', map_add, mpullback_mextDeriv_ofFunction (hf.mdifferentiable (by simp))
      (hg.mdifferentiable (by simp))]
  -- The primitive `h + g ∘ f` is smooth exactly when `h` is.
  have hsmooth : ContMDiff J 𝓘(ℝ) ∞ (h + g ∘ f) ↔ ContMDiff J 𝓘(ℝ) ∞ h :=
    ⟨fun hs ↦ by simpa using hs.sub hgf, fun hs ↦ hs.add hgf⟩
  simp only [isExactLagrangianMap_iff, hsmooth, hpull, and_congr_right_iff]
  intro _ hh
  rw [mextDeriv_ofFunction_add (hh.mdifferentiable (by simp)) hgfd, add_left_inj]

/-! ### Transport by exact symplectomorphisms -/

section Transport

variable {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {σ₂ : SmoothTwoForm I₂ M₂} {hσ₂ : σ₂.IsNondegenerate}
  {θ₂ : SmoothForm I₂ M₂ ℝ 1}

/-- A symplectomorphism {lean}`ψ` with $`\psi^*\sigma_2 = \sigma` carries exact Lagrangian maps for
{lean}`θ` to exact Lagrangian maps for {lean}`θ₂`, with the same primitive, when it pulls {lean}`θ₂`
back to {lean}`θ`. -/
theorem _root_.Diffeomorph.isExactLagrangianMap_comp_iff_of_mpullback_eq (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ)
    (hψθ : SmoothForm.mpullback ψ ψ.contMDiff θ₂ = θ) :
    hσ₂.IsExactLagrangianMap J θ₂ (ψ ∘ f) h ↔ hσ.IsExactLagrangianMap J θ f h := by
  have hpull : mpullback J I₂ (ψ ∘ f) θ₂.val = mpullback J I f θ.val := by
    rw [mpullback_comp_of_mdifferentiableAt_comp_iff (ψ.mdifferentiable (by simp))
      fun _ ↦ ψ.mdifferentiableAt_diffeomorph_comp_iff (by simp),
      ← SmoothForm.coe_mpullback ψ ψ.contMDiff, hψθ]
  rw [isExactLagrangianMap_iff, isExactLagrangianMap_iff,
    isLagrangianMap_diffeomorph_comp_iff (hσ := hσ) ψ hψ, hpull]

/-- *Transport by exact symplectomorphisms.* Let $`\psi : M \to M_2` be a diffeomorphism with
$`\psi^*\sigma_2 = \sigma` and $`\psi^*\theta_2 = \theta + dg` for a smooth function {lean}`g` on
{lean}`M`. Then $`\psi \circ f` is an exact Lagrangian map for {lean}`θ₂` with primitive
$`h + g \circ f` exactly when {lean}`f` is an exact Lagrangian map for {lean}`θ` with primitive
{lean}`h`. -/
theorem _root_.Diffeomorph.isExactLagrangianMap_comp_iff (ψ : M ≃ₘ⟮I, I₂⟯ M₂)
    (hψ : SmoothForm.mpullback ψ ψ.contMDiff σ₂ = σ) {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hψθ : mpullback I I₂ ψ θ₂.val = θ.val + mextDeriv (RoughForm.ofFunction I g))
    (hf : ContMDiff J I ∞ f) :
    hσ₂.IsExactLagrangianMap J θ₂ (ψ ∘ f) (h + g ∘ f) ↔ hσ.IsExactLagrangianMap J θ f h := by
  rw [ψ.isExactLagrangianMap_comp_iff_of_mpullback_eq hψ rfl,
    isExactLagrangianMap_add_mextDeriv_iff (θ' := SmoothForm.mpullback ψ ψ.contMDiff θ₂) hf hg
      ((SmoothForm.coe_mpullback ..).trans hψθ)]

end Transport

end IsNondegenerate

end SmoothTwoForm

/-! ### The radial primitive along isotropic maps -/

section Isotropic

/- The scoped `ContDiff` notation makes `ω` a notation, so the symplectic form is called `σ` in
this section. -/
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- *Isotropic maps pull the radial primitive back to closed forms.* Along a smooth map {lean}`f`
whose tangent images are isotropic for {lean}`σ`, $`d(f^* \lambda) = f^* \sigma = 0`. -/
theorem SymplecticForm.isClosed_mpullback_radialPrimitive (σ : SymplecticForm V) {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (h : (isNondegenerate_constSmooth σ).IsIsotropicMap I f) :
    (SmoothForm.mpullback f hf σ.radialPrimitive).IsClosed := by
  have hprim : IsSmoothBundleForm (I := 𝓘(ℝ, V)) (F := ℝ) (V := Bundle.Trivial V ℝ) 1
      σ.radialPrimitive.val :=
    (isSmoothBundleForm_def 1 _).mpr (σ.radialPrimitive.contMDiff.of_le (by simp))
  rw [SmoothForm.isClosed_def, SmoothForm.coe_mpullback,
    ← mpullback_mextDeriv (hf.of_le (by simp)) hprim, mextDeriv_radialPrimitive,
    ← SmoothForm.coe_mpullback f hf,
    (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hf).1 h]
  exact ZeroMemClass.coe_zero _

/-- *Isotropic maps pull the radial primitive back to smooth closed forms.* Along a smooth map
{lean}`f` whose tangent images are isotropic for {lean}`σ`, the underlying form of $`f^* \lambda` is
a smooth one-form with $`d(f^* \lambda) = 0`, as the period lemmas take it. -/
theorem SymplecticForm.isSmoothForm_mpullback_radialPrimitive_and_mextDeriv_eq_zero
    (σ : SymplecticForm V) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (h : (isNondegenerate_constSmooth σ).IsIsotropicMap I f) :
    IsSmoothForm I 1 (mpullback I 𝓘(ℝ, V) f σ.radialPrimitive.val) ∧
      mextDeriv (mpullback I 𝓘(ℝ, V) f σ.radialPrimitive.val) = 0 := by
  rw [← SmoothForm.coe_mpullback f hf, ← SmoothForm.isClosed_def]
  exact ⟨(SmoothForm.mpullback f hf σ.radialPrimitive).isSmoothForm.of_le (by simp),
    σ.isClosed_mpullback_radialPrimitive hf h⟩

end Isotropic

end TauCeti
