/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Lagrangian.Exact
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import scripts.DocRoles

set_option doc.verso true

/-!
# Graphs of one-forms in a cotangent bundle

A smooth one-form $`\alpha` on a manifold $`M` is a smooth section
$`s_{\alpha} : x \mapsto \alpha_x` of the cotangent bundle $`T^*M`, that is
{name}`TauCeti.CotangentBundle` applied to $`I` and $`M`; its image is the graph of $`\alpha`. Since
the Liouville form $`\lambda` is tautological, $`s_{\alpha}^*\lambda = \alpha`
({name}`TauCeti.CotangentBundle.mpullback_liouvilleForm`), and so the canonical symplectic form
$`\omega = -d\lambda` pulls back to $`s_{\alpha}^*\omega = -d\alpha`
({forward}`TauCeti.CotangentBundle.mpullback_symplecticForm`).

The section $`s_{\alpha}` has injective differential, because the projection $`\pi : T\cdot M \to M`
is a left inverse of it ({name}`Bundle.mfderiv_injective_of_proj_comp_eq_id`). Combining these facts
with the tangent-image predicates of {module}`TauCeti.Geometry.Symplectic.Lagrangian.Manifold`:

* $`s_{\alpha}` is an isotropic map exactly when $`\alpha` is closed
  ({forward}`TauCeti.CotangentBundle.isIsotropicMap_section_iff`);
* when $`M` is finite-dimensional, $`T\cdot M` has twice the dimension of $`M`, so for any
  nondegenerate two-form on $`T\cdot M` the section $`s_{\alpha}` is a Lagrangian map exactly when
  it is an isotropic map
  ({forward}`TauCeti.CotangentBundle.isLagrangianMap_section_iff_isIsotropicMap`); for $`\omega`
  this happens exactly when $`\alpha` is closed
  ({forward}`TauCeti.CotangentBundle.isLagrangianMap_section_iff`).

In particular the zero section of $`T\cdot M` is a Lagrangian map
({forward}`TauCeti.CotangentBundle.isLagrangianMap_zeroSection`), and so is the graph of the
differential $`df` of a smooth function
({forward}`TauCeti.CotangentBundle.isLagrangianMap_section_mextDerivₗ`). Along the zero section,
$`\omega` pairs the tangent vector $`d0_x(w)` of the zero section with a tangent vector $`\xi` of
$`T\cdot M` to the value at $`w` of the vertical part of $`\xi`, its fibre component in the
canonical splitting $`T_{0_x}(T^*M) \cong T_x M \times T^*_x M` of
{name}`TauCeti.Bundle.zeroSectionTangentEquiv`
({forward}`TauCeti.CotangentBundle.eval₂_symplecticForm_mfderiv_zeroSection`). So $`\omega`
identifies the normal space of the zero section with the cotangent fibre, with the positive sign of
$`\omega = -d\lambda`.

The same holds after pushing graphs along a smooth map $`q : T\cdot M \to N` which pulls a two-form
$`\sigma` back to $`\omega` and lifts the bundle projection, such as the quotient of $`T\cdot M` by
a lattice family: $`q \circ s_{\alpha}` pulls $`\sigma` back to $`-d\alpha`
({forward}`TauCeti.CotangentBundle.mpullback_comp_section_eq_neg_mextDerivₗ`), and it is a
Lagrangian map exactly when $`\alpha` is closed
({forward}`TauCeti.CotangentBundle.isLagrangianMap_comp_section_iff`).

Since $`s_{\alpha}^*\lambda = \alpha`, the graph of $`\alpha` is an exact Lagrangian map for the
primitive $`\lambda` of $`\omega`, with primitive $`h`, exactly when $`\alpha = dh`
({forward}`TauCeti.CotangentBundle.isExactLagrangianMap_section_iff`). So the graph is exact
Lagrangian for some primitive exactly when $`\alpha` is an exact form
({forward}`TauCeti.CotangentBundle.exists_isExactLagrangianMap_section_iff`); the zero section is
exact Lagrangian with primitive $`0`
({forward}`TauCeti.CotangentBundle.isExactLagrangianMap_zeroSection`).

## Main declarations

* {forward}`TauCeti.CotangentBundle.mpullback_symplecticForm`: $`s_{\alpha}^*\omega = -d\alpha`.
* {forward}`TauCeti.CotangentBundle.isIsotropicMap_section_iff`: the graph of $`\alpha` is isotropic
  iff $`d\alpha = 0`.
* {forward}`TauCeti.CotangentBundle.isLagrangianMap_section_iff_isIsotropicMap`: for any
  nondegenerate two-form on $`T\cdot M`, the graph of $`\alpha` is Lagrangian iff it is isotropic.
* {forward}`TauCeti.CotangentBundle.isLagrangianMap_section_iff`: the graph of $`\alpha` is
  Lagrangian iff $`d\alpha = 0`.
* {forward}`TauCeti.CotangentBundle.isLagrangianMap_comp_section_iff`: the graph of $`\alpha` pushed
  along a symplectic map lifting the bundle projection is Lagrangian iff $`d\alpha = 0`.
* {forward}`TauCeti.CotangentBundle.isLagrangianMap_zeroSection`: the zero section is Lagrangian.
* {forward}`TauCeti.CotangentBundle.eval₂_symplecticForm_mfderiv_zeroSection`: along the zero
  section, $`\omega` pairs $`d0_x(w)` with $`\xi` to the vertical part of $`\xi` evaluated at $`w`.
* {forward}`TauCeti.CotangentBundle.isLagrangianMap_section_mextDerivₗ`: the graph of $`df` is
  Lagrangian.
* {forward}`TauCeti.CotangentBundle.isExactLagrangianMap_section_iff`: the graph of $`\alpha` is
  exact Lagrangian with primitive $`h` iff $`\alpha = dh`.
* {forward}`TauCeti.CotangentBundle.exists_isExactLagrangianMap_section_iff`: the graph of $`\alpha`
  is exact Lagrangian iff $`\alpha` is exact.
* {forward}`TauCeti.CotangentBundle.isExactLagrangianMap_zeroSection`: the zero section is exact
  Lagrangian.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 3.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- *The graphs of the multiples of a one-form form a smooth family.* For a smooth one-form
{lean}`θ`, the map $`(s, x) \mapsto s \theta_x` from $`\mathbb{R} \times M` to the cotangent bundle
is smooth. -/
theorem contMDiff_smul_section (θ : SmoothForm I M ℝ 1) :
    ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ fun q : ℝ × M ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (SmoothForm.degreeOneEquiv (q.1 • θ) q.2) := by
  refine (contMDiff_fst.smul_totalSpace (𝕜' := ℝ) (n := ∞)
    ((SmoothForm.degreeOneEquiv θ).contMDiff.comp contMDiff_snd)).congr fun q ↦ ?_
  simp [map_smul]

/-- *The graph of a one-form pulls the symplectic form back to minus its derivative.* The section of
the cotangent bundle defined by a smooth one-form {lean}`α` pulls the canonical symplectic form
$`\omega = -d\lambda` back to $`-d\alpha`. -/
theorem mpullback_symplecticForm (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x))
      (SmoothForm.degreeOneEquiv α).contMDiff (symplecticForm I M) = -mextDerivₗ I 1 α := by
  rw [symplecticForm_eq_neg_mextDerivₗ, map_neg, ← SmoothForm.mextDerivₗ_mpullback,
    mpullback_liouvilleForm]

/-- *The graph of a one-form is isotropic exactly when the form is closed.* The section of the
cotangent bundle defined by a smooth one-form {lean}`α` is an isotropic map for the canonical
symplectic form if and only if $`d\alpha = 0`. -/
theorem isIsotropicMap_section_iff (α : SmoothForm I M ℝ 1) :
    (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsIsotropicMap I
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)) ↔
      α.IsClosed := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
      (SmoothForm.degreeOneEquiv α).contMDiff, mpullback_symplecticForm, neg_eq_zero,
    SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]

section Quotient

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ModelProd H (E →L[ℝ] ℝ)) N]
  [IsManifold (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ N] {q : CotangentBundle I M → N}
  (hq : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ q)
  {σ : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) N}

/-- *Graphs of one-forms pushed along a symplectic map.* If a smooth map {lean}`q` out of the
cotangent bundle pulls a two-form {lean}`σ` back to the canonical symplectic form, then {lean}`q`
composed with the section defined by a one-form {lean}`α` pulls {lean}`σ` back to $`-d\alpha`. -/
theorem mpullback_comp_section_eq_neg_mextDerivₗ
    (hqσ : SmoothForm.mpullback q hq σ = symplecticForm I M) (α : SmoothForm I M ℝ 1) :
    SmoothForm.mpullback (fun x ↦ q (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)))
        (hq.comp (SmoothForm.degreeOneEquiv α).contMDiff) σ =
      -mextDerivₗ I 1 α := by
  rw [← mpullback_symplecticForm α, ← hqσ, SmoothForm.mpullback_mpullback]
  rfl

variable [FiniteDimensional ℝ E]

/-- *Graphs of one-forms in a symplectic quotient of $`T\cdot M`.* Let {lean}`q` be a smooth map out
of the cotangent bundle, into a manifold with the same model, which pulls a nondegenerate two-form
{lean}`σ` back to the canonical symplectic form and lifts the bundle projection through a smooth map
{lean}`p`. Then {lean}`q` composed with the section defined by a one-form {lean}`α` is a Lagrangian
map for {lean}`σ` exactly when {lean}`α` is closed. -/
theorem isLagrangianMap_comp_section_iff (hσ : σ.IsNondegenerate)
    (hqσ : SmoothForm.mpullback q hq σ = symplecticForm I M) {p : N → M}
    (hp : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞ p) (hpq : p ∘ q = TotalSpace.proj)
    (α : SmoothForm I M ℝ 1) :
    hσ.IsLagrangianMap I
        (fun x ↦ q (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x))) ↔
      α.IsClosed := by
  have hs : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ q (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x))) :=
    hq.comp (SmoothForm.degreeOneEquiv α).contMDiff
  have hiso : hσ.IsIsotropicMap I
      (fun x ↦ q (TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x))) ↔ α.IsClosed := by
    rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hs,
      mpullback_comp_section_eq_neg_mextDerivₗ hq hqσ, neg_eq_zero,
      SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  refine ⟨fun h ↦ hiso.1 h.isIsotropicMap, fun h ↦
    (hiso.2 h).isLagrangianMap_of_finrank (fun x ↦ ?_) ?_⟩
  · -- `p` is a left inverse of the composite of `q` with the section.
    exact mfderiv_injective_of_leftInverse ((hp _).mdifferentiableAt (by simp))
      ((hs x).mdifferentiableAt (by simp)) fun y ↦ congrFun hpq _
  · rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq, two_mul]

end Quotient

/-- *The canonical form along the zero section.* At the zero covector over {lean}`x`, the canonical
symplectic form pairs the differential $`d0_x(w)` of the zero section with any tangent vector
{lean}`ξ` of $`T\cdot M` to $`p(w)`, where $`p \in T^*_x M` is the vertical part of {lean}`ξ` in the
canonical splitting $`T_{0_x}(T^*M) \cong T_x M \times T^*_x M`. -/
theorem eval₂_symplecticForm_mfderiv_zeroSection (x : M) (w : TangentSpace I x)
    (ξ : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)) :
    SmoothBundleForm.eval₂ (symplecticForm I M)
        (zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
        (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)) x w) ξ =
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) x ξ).2 w := by
  rw [eval₂_symplecticForm, TauCeti.Bundle.zeroSectionTangentEquiv_apply,
    symmL_trivializationAt_self, TauCeti.Bundle.mfderiv_zeroSection]
  refine (strongDualCotangentSymplecticForm_apply (V := E) _ _).trans ?_
  -- The first factor inclusion `w ↦ (w, 0)` has zero second component.
  exact sub_zero _

variable [FiniteDimensional ℝ E]

/-- *A graph in $`T\cdot M` is Lagrangian exactly when it is isotropic.* On a finite-dimensional
manifold, for any nondegenerate two-form on the cotangent bundle, the section defined by a smooth
one-form {lean}`α` is a Lagrangian map if and only if it is an isotropic map: it is an immersion,
and $`T\cdot M` has twice the dimension of {lean}`M`. -/
theorem isLagrangianMap_section_iff_isIsotropicMap
    {σ : SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M)} (hσ : σ.IsNondegenerate)
    (α : SmoothForm I M ℝ 1) :
    hσ.IsLagrangianMap I (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)) ↔
      hσ.IsIsotropicMap I
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)) := by
  refine ⟨fun h ↦ h.isIsotropicMap, fun h ↦ h.isLagrangianMap_of_finrank (fun x ↦ ?_) ?_⟩
  · -- The projection is a left inverse of the section.
    exact Bundle.mfderiv_injective_of_proj_comp_eq_id
      (((SmoothForm.degreeOneEquiv α).contMDiff x).mdifferentiableAt (by simp)) rfl
  · rw [finrank_prod, ContinuousLinearMap.dual_finrank_eq, two_mul]

/-- *The graph of a one-form is Lagrangian exactly when the form is closed.* On a finite-dimensional
manifold, the section of the cotangent bundle defined by a smooth one-form {lean}`α` is a Lagrangian
map for the canonical symplectic form if and only if $`d\alpha = 0`. -/
theorem isLagrangianMap_section_iff (α : SmoothForm I M ℝ 1) :
    (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsLagrangianMap I
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)) ↔
      α.IsClosed := by
  rw [isLagrangianMap_section_iff_isIsotropicMap, isIsotropicMap_section_iff]

/-- *The zero section is Lagrangian.* On a finite-dimensional manifold, the zero section of the
cotangent bundle is a Lagrangian map for the canonical symplectic form. -/
theorem isLagrangianMap_zeroSection :
    (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsLagrangianMap I
      (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) := by
  have h := (isLagrangianMap_section_iff (0 : SmoothForm I M ℝ 1)).mpr
    SmoothForm.isClosed_zero
  -- The section of the zero one-form is the zero section.
  convert h using 2 with x
  simp [zeroSection]

/-- *The graph of an exact one-form is Lagrangian.* On a finite-dimensional manifold, the section of
the cotangent bundle defined by the differential $`df` of a smooth function {lean}`f` is a
Lagrangian map for the canonical symplectic form. -/
theorem isLagrangianMap_section_mextDerivₗ (f : SmoothForm I M ℝ 0) :
    (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsLagrangianMap I
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv (mextDerivₗ I 0 f) x)) :=
  (isLagrangianMap_section_iff _).mpr (SmoothForm.isClosed_mextDerivₗ f)

/-! ### Exact Lagrangian graphs -/

/-- *The graph of a one-form is exact Lagrangian exactly when the form is exact.* On a
finite-dimensional manifold, the section of the cotangent bundle defined by a smooth one-form
{lean}`α` is an exact Lagrangian map for the primitive $`\lambda` of $`\omega = -d\lambda`, with
primitive {lean}`h`, if and only if {lean}`h` is smooth and $`\alpha = dh`. -/
theorem isExactLagrangianMap_section_iff (α : SmoothForm I M ℝ 1) {h : M → ℝ} :
    (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsExactLagrangianMap I
        (liouvilleForm I M)
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)) h ↔
      ContMDiff I 𝓘(ℝ) ∞ h ∧ α.val = mextDeriv (RoughForm.ofFunction I h) := by
  -- The Liouville form is tautological: `s_α^*λ = α`.
  have hpull := congrArg Subtype.val (mpullback_liouvilleForm α)
  rw [SmoothForm.coe_mpullback] at hpull
  refine ⟨fun hL ↦ ⟨hL.contMDiff_primitive, hpull.symm.trans hL.mpullback_eq⟩,
    fun ⟨hh, hα⟩ ↦ ⟨(isLagrangianMap_section_iff α).mpr ?_, hh, hpull.trans hα⟩⟩
  rw [SmoothForm.isClosed_def, hα]
  exact mextDeriv_mextDeriv_ofFunction (hh.of_le (by simp))

/-- *The graph of a one-form is exact Lagrangian for some primitive exactly when the form is exact.*
On a finite-dimensional manifold, the pulled-back Liouville form on the graph of a smooth one-form
{lean}`α` has a smooth primitive making the graph an exact Lagrangian map if and only if {lean}`α`
is an exact form. -/
theorem exists_isExactLagrangianMap_section_iff (α : SmoothForm I M ℝ 1) :
    (∃ h : M → ℝ,
      (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsExactLagrangianMap I
        (liouvilleForm I M)
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)) h) ↔
      α ∈ exactForms I M 1 := by
  simp only [isExactLagrangianMap_section_iff, exactForms_succ, LinearMap.mem_range]
  refine ⟨fun ⟨h, hh, hα⟩ ↦ ⟨⟨RoughForm.ofFunction I h,
    (isSmoothForm_ofFunction_iff.mpr hh).mem_smoothBundleForms⟩, Subtype.ext ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨fun x ↦ g.val x 0, ?_, ?_⟩⟩
  · rw [mextDerivₗ_apply, hα]
  · rw [← isSmoothForm_ofFunction_iff, ← RoughForm.eq_ofFunction, isSmoothForm_def]
    exact g.contMDiff
  · rw [← hg, mextDerivₗ_apply, ← RoughForm.eq_ofFunction]

/-- *The zero section is exact Lagrangian.* On a finite-dimensional manifold, the zero section of
the cotangent bundle is an exact Lagrangian map for the primitive $`\lambda` of
$`\omega = -d\lambda`, with primitive $`0`, since $`\lambda` vanishes along it. -/
theorem isExactLagrangianMap_zeroSection :
    (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.IsExactLagrangianMap I
      (liouvilleForm I M) (zeroSection (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)) 0 := by
  have h := (isExactLagrangianMap_section_iff (0 : SmoothForm I M ℝ 1) (h := 0)).mpr
    ⟨contMDiff_const, ?_⟩
  · -- The section of the zero one-form is the zero section.
    convert h using 2 with x
    simp [zeroSection]
  · exact mextDeriv_ofFunction_zero.symm

end CotangentBundle

end TauCeti
