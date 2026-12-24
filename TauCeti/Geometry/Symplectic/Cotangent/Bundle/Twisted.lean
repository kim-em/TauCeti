/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Fiberwise
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted cotangent bundles

A two-form $`\beta` on a manifold $`M` twists the canonical symplectic form $`\omega = -d\lambda` of
the cotangent bundle $`T\cdot M` by the _magnetic term_ $`\pi^*\beta`, where $`\pi : T\cdot M \to M`
is the projection. The result is the *twisted symplectic form*

$`\omega_{\beta} = \omega + \pi^*\beta`

({forward}`TauCeti.CotangentBundle.twistedSymplecticForm`). For a closed $`\beta` the pair
$`(T\cdot M, \omega_{\beta})` is the phase space of a charged particle in the magnetic field
$`\beta`, and it is the model space of cotangent bundle reduction at a nonzero momentum value, where
$`\beta` is the curvature term of a principal connection. The exact magnetic forms
$`\omega + \pi^* d\sigma` are the special case $`\beta = d\sigma`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Magnetic")}`TauCeti.CotangentBundle.magneticSymplecticForm`).

The magnetic term vanishes on vertical vectors, those in the kernel of the differential of $`\pi`,
and the fibres are Lagrangian for $`\omega`
({name}`TauCeti.CotangentBundle.isLagrangian_ker_mfderiv_proj`). So $`\omega_{\beta}` agrees with
$`\omega` as soon as one argument is vertical. This gives:

* $`\omega_{\beta}` is nondegenerate for every two-form $`\beta`
  ({forward}`TauCeti.CotangentBundle.isNondegenerate_twistedSymplecticForm`): a vector $`v` with
  $`\omega_{\beta}(v, \cdot) = 0` is $`\omega`-orthogonal to the fibre, hence vertical, hence in the
  kernel of $`\omega`;
* the fibres stay Lagrangian for $`\omega_{\beta}`
  ({forward}`TauCeti.CotangentBundle.isLagrangian_ker_mfderiv_proj_twistedSymplecticForm`).

Since $`\pi^*` is injective and commutes with $`d`, the form $`\omega_{\beta}` is closed, hence
symplectic, exactly when $`\beta` is closed
({forward}`TauCeti.CotangentBundle.isSymplectic_twistedSymplecticForm_iff`).

Fibre translations change the magnetic term by exact forms. Translating the fibres by a one-form
$`\alpha`, $`p \mapsto p + \alpha_x`, pulls $`\omega_{\beta}` back to $`\omega_{\beta - d\alpha}`
({forward}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_twistedSymplecticForm`).
So cohomologous magnetic terms give symplectomorphic twisted cotangent bundles, and the translation
realizing this covers the identity of $`M`. Unlike an exact magnetic term, a closed $`\beta` which
is not exact cannot be removed in this way. In cotangent reduction this is the effect of changing
the principal connection.

Sections detect the class of $`\beta`. The section $`s_{\alpha}` of $`T\cdot M` defined by a
one-form $`\alpha` pulls $`\omega_{\beta}` back to $`\beta - d\alpha`
({forward}`TauCeti.CotangentBundle.mpullback_section_twistedSymplecticForm`), so on a
finite-dimensional manifold it is a Lagrangian map for $`\omega_{\beta}` exactly when
$`d\alpha = \beta`
({forward}`TauCeti.CotangentBundle.isLagrangianMap_section_twistedSymplecticForm_iff`). Hence
$`\omega_{\beta}` admits a Lagrangian section exactly when $`\beta` is exact
({forward}`TauCeti.CotangentBundle.exists_isLagrangianMap_section_twistedSymplecticForm_iff`); in
particular, the zero section is Lagrangian only when $`\beta = 0`.

## Main declarations

* {forward}`TauCeti.CotangentBundle.twistedSymplecticForm`: the twisted form $`\omega + \pi^*\beta`.
* {forward}`TauCeti.CotangentBundle.isNondegenerate_twistedSymplecticForm`: $`\omega_{\beta}` is
  nondegenerate.
* {forward}`TauCeti.CotangentBundle.isSymplectic_twistedSymplecticForm_iff`: $`\omega_{\beta}` is
  symplectic exactly when $`\beta` is closed.
* {forward}`TauCeti.CotangentBundle.isLagrangian_ker_mfderiv_proj_twistedSymplecticForm`: the fibres
  are Lagrangian for $`\omega_{\beta}`.
* {forward}`TauCeti.CotangentBundle.mpullback_vectorBundleTranslateDiffeomorph_twistedSymplecticForm`:
  translation by $`\alpha` pulls $`\omega_{\beta}` back to $`\omega_{\beta - d\alpha}`.
* {forward}`TauCeti.CotangentBundle.isLagrangianMap_section_twistedSymplecticForm_iff`: the graph of
  $`\alpha` is Lagrangian for $`\omega_{\beta}` exactly when $`d\alpha = \beta`.
* {forward}`TauCeti.CotangentBundle.exists_isLagrangianMap_section_twistedSymplecticForm_iff`:
  $`\omega_{\beta}` has a Lagrangian section exactly when $`\beta` is exact.

## References

* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Springer, 1999,
  Section 6.6 (magnetic terms on cotangent bundles).
* V. Guillemin, S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984 (minimal coupling and twisted cotangent bundles).
* J. E. Marsden, G. Misiołek, J.-P. Ortega, M. Perlmutter, T. S. Ratiu, *Hamiltonian Reduction by
  Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, Chapter 2 (cotangent bundle
  reduction, magnetic terms and the change of connection).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

namespace CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The *twisted symplectic form* $`\omega_{\beta} = \omega + \pi^*\beta` of the cotangent bundle
$`T\cdot M`, for a two-form {lean}`β` on {lean}`M`: the canonical symplectic form $`\omega` twisted
by the pullback of the magnetic term {lean}`β` along the projection $`\pi : T\cdot M \to M`. It is
nondegenerate for every {lean}`β`, and symplectic exactly when {lean}`β` is closed. -/
def twistedSymplecticForm (β : SmoothTwoForm I M) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) :=
  symplecticForm I M +
    SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _) β

theorem twistedSymplecticForm_def (β : SmoothTwoForm I M) :
    twistedSymplecticForm β = symplecticForm I M +
      SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I M → M) (contMDiff_proj _) β :=
  (rfl)

/-- Without a magnetic term the twisted symplectic form is the canonical one. -/
@[simp]
theorem twistedSymplecticForm_zero :
    twistedSymplecticForm (0 : SmoothTwoForm I M) = symplecticForm I M := by
  rw [twistedSymplecticForm_def, map_zero, add_zero]

/-- The magnetic term is determined by the twisted symplectic form. -/
theorem twistedSymplecticForm_injective :
    Function.Injective (twistedSymplecticForm : SmoothTwoForm I M → _) := fun _ _ h ↦
  SmoothForm.mpullback_proj_injective <| add_left_cancel <| by
    rwa [twistedSymplecticForm_def, twistedSymplecticForm_def] at h

/-- The twisted symplectic form is the canonical one exactly when the magnetic term vanishes. -/
theorem twistedSymplecticForm_eq_symplecticForm_iff (β : SmoothTwoForm I M) :
    twistedSymplecticForm β = symplecticForm I M ↔ β = 0 := by
  rw [← twistedSymplecticForm_zero (I := I) (M := M), twistedSymplecticForm_injective.eq_iff]

/-- The twisted symplectic form evaluates as the canonical symplectic form plus the magnetic term
evaluated on the projections of the two tangent vectors to {lean}`M`. -/
theorem eval₂_twistedSymplecticForm (β : SmoothTwoForm I M) (z : CotangentBundle I M)
    (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    SmoothBundleForm.eval₂ (twistedSymplecticForm β) z v w =
      SmoothBundleForm.eval₂ (symplecticForm I M) z v w +
        SmoothBundleForm.eval₂ β z.proj
          (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z v)
          (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z w) := by
  rw [twistedSymplecticForm_def, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_mpullback]

/-- *The twisted symplectic form agrees with $`\omega` on vertical vectors.* If {lean}`v` is
vertical, in the kernel of the differential of the projection, then
$`\omega_{\beta}(v, w) = \omega(v, w)` for every {lean}`w`. -/
theorem eval₂_twistedSymplecticForm_of_mem_ker (β : SmoothTwoForm I M) {z : CotangentBundle I M}
    {v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z}
    (hv : v ∈ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M) z).ker)
    (w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    SmoothBundleForm.eval₂ (twistedSymplecticForm β) z v w =
      SmoothBundleForm.eval₂ (symplecticForm I M) z v w := by
  have h0 : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z v =
      0 :=
    LinearMap.mem_ker.1 hv
  rw [eval₂_twistedSymplecticForm, h0, SmoothBundleForm.eval₂_zero_left, add_zero]

/-- The twisted symplectic form agrees with $`\omega` when its second argument is vertical. -/
theorem eval₂_twistedSymplecticForm_of_mem_ker_right (β : SmoothTwoForm I M)
    {z : CotangentBundle I M} (v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z)
    {w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z}
    (hw : w ∈ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M) z).ker) :
    SmoothBundleForm.eval₂ (twistedSymplecticForm β) z v w =
      SmoothBundleForm.eval₂ (symplecticForm I M) z v w := by
  have h0 : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z w =
      0 :=
    LinearMap.mem_ker.1 hw
  rw [eval₂_twistedSymplecticForm, h0, SmoothBundleForm.eval₂_zero_right, add_zero]

/-- *Twisted symplectic forms are nondegenerate.* For every two-form {lean}`β` on {lean}`M`, the
form $`\omega + \pi^*\beta` on $`T\cdot M` is fiberwise nondegenerate; closedness of {lean}`β` is
not needed. -/
theorem isNondegenerate_twistedSymplecticForm (β : SmoothTwoForm I M) :
    (twistedSymplecticForm β).IsNondegenerate := by
  have hω := (isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro z v hv
  -- Since the magnetic term vanishes on vertical vectors, `v` is `ω`-orthogonal to the fibre,
  -- which is Lagrangian for `ω`. So `v` is vertical, and then `ω(v, ·) = ω_β(v, ·) = 0`.
  have hvert : v ∈ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M) z).ker := by
    refine SymplecticForm.isCoisotropic_iff_le.1 (isLagrangian_ker_mfderiv_proj z).isCoisotropic
      (SymplecticForm.mem_orthogonal_iff'.2 fun w hw ↦ ?_)
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      ← eval₂_twistedSymplecticForm_of_mem_ker_right β v hw]
    exact hv w
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft] at hω
  exact hω z v fun w ↦ (eval₂_twistedSymplecticForm_of_mem_ker β hvert w).symm.trans (hv w)

/-- *The fibres of a twisted cotangent bundle are Lagrangian.* At every covector, the vertical
tangent space is a Lagrangian subspace for the twisted symplectic form $`\omega + \pi^*\beta`. -/
theorem isLagrangian_ker_mfderiv_proj_twistedSymplecticForm (β : SmoothTwoForm I M)
    (z : CotangentBundle I M) :
    ((isNondegenerate_twistedSymplecticForm β).symplecticFormAt z).IsLagrangian
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z).ker := by
  have h := isLagrangian_ker_mfderiv_proj (I := I) (M := M) z
  -- Pairing with a vertical vector, `ω_β` and `ω` agree, so the two orthogonals of the fibre agree.
  have horth : ((isNondegenerate_twistedSymplecticForm β).symplecticFormAt z).orthogonal
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z).ker =
      ((isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate.symplecticFormAt
        z).orthogonal
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I (TotalSpace.proj : CotangentBundle I M → M) z).ker := by
    ext v
    simp only [SymplecticForm.mem_orthogonal_iff,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
    exact forall₂_congr fun y hy ↦ by rw [eval₂_twistedSymplecticForm_of_mem_ker β hy]
  rw [SymplecticForm.isLagrangian_iff, SymplecticForm.isIsotropic_iff_le,
    SymplecticForm.isCoisotropic_iff_le, horth]
  exact ⟨SymplecticForm.isIsotropic_iff_le.1 h.isIsotropic,
    SymplecticForm.isCoisotropic_iff_le.1 h.isCoisotropic⟩

/-- The twisted symplectic form is closed exactly when the magnetic term is closed. -/
theorem isClosed_twistedSymplecticForm_iff (β : SmoothTwoForm I M) :
    (twistedSymplecticForm β).IsClosed ↔ β.IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, SmoothForm.isClosed_iff_mextDerivₗ_eq_zero,
    twistedSymplecticForm_def, map_add,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 isSymplectic_symplecticForm.isClosed,
    zero_add, SmoothForm.mextDerivₗ_mpullback,
    map_eq_zero_iff _ SmoothForm.mpullback_proj_injective]

/-- *The twisted symplectic form is symplectic exactly when the magnetic term is closed.* -/
theorem isSymplectic_twistedSymplecticForm_iff (β : SmoothTwoForm I M) :
    (twistedSymplecticForm β).IsSymplectic ↔ β.IsClosed :=
  ⟨fun h ↦ (isClosed_twistedSymplecticForm_iff β).1 h.isClosed, fun h ↦
    ⟨(isClosed_twistedSymplecticForm_iff β).2 h, isNondegenerate_twistedSymplecticForm β⟩⟩

/-- *Twisting by a closed two-form gives a symplectic form.* For a closed two-form {lean}`β` on
{lean}`M`, the form $`\omega + \pi^*\beta` makes $`T\cdot M` a symplectic manifold. -/
theorem isSymplectic_twistedSymplecticForm {β : SmoothTwoForm I M} (hβ : β.IsClosed) :
    (twistedSymplecticForm β).IsSymplectic :=
  (isSymplectic_twistedSymplecticForm_iff β).2 hβ

/-- *Fibre translation changes the magnetic term by an exact form.* Translating the fibres of the
cotangent bundle by a one-form {lean}`α` pulls the twisted symplectic form $`\omega_{\beta}` back to
$`\omega_{\beta - d\alpha}`. So for closed {lean}`β` the translation is a symplectomorphism from
$`(T\cdot M, \omega_{\beta - d\alpha})` to $`(T\cdot M, \omega_{\beta})`, covering the identity of
{lean}`M`: cohomologous magnetic terms give symplectomorphic twisted cotangent bundles. -/
theorem mpullback_vectorBundleTranslateDiffeomorph_twistedSymplecticForm (α : SmoothForm I M ℝ 1)
    (β : SmoothTwoForm I M) :
    SmoothForm.mpullback _
        (vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
          (SmoothForm.degreeOneEquiv α).contMDiff).contMDiff (twistedSymplecticForm β) =
      twistedSymplecticForm (β - mextDerivₗ I 1 α) := by
  rw [twistedSymplecticForm_def, map_add, mpullback_vectorBundleTranslateDiffeomorph_symplecticForm,
    SmoothForm.mpullback_mpullback]
  -- The translation covers the identity of `M`.
  have hproj : (TotalSpace.proj : CotangentBundle I M → M) ∘
      vectorBundleTranslateDiffeomorph (SmoothForm.degreeOneEquiv α)
        (SmoothForm.degreeOneEquiv α).contMDiff = TotalSpace.proj :=
    funext fun p ↦ by rw [Function.comp_apply, vectorBundleTranslateDiffeomorph_apply]
  simp only [hproj, twistedSymplecticForm_def, map_sub]
  abel

/-- *A section pulls the twisted symplectic form back to $`\beta - d\alpha`.* The section of the
cotangent bundle defined by a smooth one-form {lean}`α` pulls $`\omega + \pi^*\beta` back to
$`\beta - d\alpha`. -/
theorem mpullback_section_twistedSymplecticForm (α : SmoothForm I M ℝ 1) (β : SmoothTwoForm I M) :
    SmoothForm.mpullback (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x))
      (SmoothForm.degreeOneEquiv α).contMDiff (twistedSymplecticForm β) =
        β - mextDerivₗ I 1 α := by
  rw [twistedSymplecticForm_def, map_add, mpullback_symplecticForm, SmoothForm.mpullback_mpullback]
  -- The projection is a left inverse of the section.
  have hproj : (TotalSpace.proj : CotangentBundle I M → M) ∘
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)) = id :=
    rfl
  simp only [hproj, SmoothForm.mpullback_id, LinearMap.id_apply]
  abel

/-- *The graph of a one-form is isotropic for $`\omega_{\beta}` exactly when $`d\alpha = \beta`.* -/
theorem isIsotropicMap_section_twistedSymplecticForm_iff (α : SmoothForm I M ℝ 1)
    (β : SmoothTwoForm I M) :
    (isNondegenerate_twistedSymplecticForm β).IsIsotropicMap I
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)) ↔
      mextDerivₗ I 1 α = β := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
      (SmoothForm.degreeOneEquiv α).contMDiff, mpullback_section_twistedSymplecticForm,
    sub_eq_zero, eq_comm]

variable [FiniteDimensional ℝ E]

/-- *The graph of a one-form is Lagrangian for $`\omega_{\beta}` exactly when $`d\alpha = \beta`.*
On a finite-dimensional manifold, the section of the cotangent bundle defined by a smooth one-form
{lean}`α` is a Lagrangian map for the twisted symplectic form $`\omega + \pi^*\beta` if and only if
$`d\alpha = \beta`. -/
theorem isLagrangianMap_section_twistedSymplecticForm_iff (α : SmoothForm I M ℝ 1)
    (β : SmoothTwoForm I M) :
    (isNondegenerate_twistedSymplecticForm β).IsLagrangianMap I
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)) ↔
      mextDerivₗ I 1 α = β := by
  rw [isLagrangianMap_section_iff_isIsotropicMap, isIsotropicMap_section_twistedSymplecticForm_iff]

/-- *A twisted cotangent bundle has a Lagrangian section exactly when the magnetic term is exact.*
On a finite-dimensional manifold, some smooth one-form $`\alpha` has a Lagrangian graph for
$`\omega + \pi^*\beta` if and only if $`\beta = d\alpha` for some $`\alpha`. In particular the zero
section is Lagrangian only for $`\beta = 0`. -/
theorem exists_isLagrangianMap_section_twistedSymplecticForm_iff (β : SmoothTwoForm I M) :
    (∃ α : SmoothForm I M ℝ 1, (isNondegenerate_twistedSymplecticForm β).IsLagrangianMap I
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x))) ↔
      ∃ α : SmoothForm I M ℝ 1, mextDerivₗ I 1 α = β :=
  exists_congr fun α ↦ isLagrangianMap_section_twistedSymplecticForm_iff α β

end CotangentBundle

end TauCeti
