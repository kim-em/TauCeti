/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MappingTorus.Isotopy
public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian.MappingTorus
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Symplectic suspensions of isotopic symplectomorphisms

Let the diffeomorphisms $`\varphi, \psi` of $`M` (smooth with respect to the model $`I`) preserve a
two-form $`\sigma`, and let $`\Phi` be a diffeotopy of $`M` through diffeomorphisms preserving
$`\sigma`, with $`\psi \circ \Phi_1 = \varphi`, for instance a Hamiltonian isotopy of a symplectic
surface. The diffeotopy induces a diffeomorphism $`G : Y_{\varphi} \simeq Y_{\psi}`,
$`[t, x] \mapsto [t, g_t x]`, over the circle ({name}`TauCeti.SmoothMappingTorus.congrDiffeotopy`),
and with it the diffeomorphism $`id \times G` of the symplectic suspensions
$`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` and
$`X_{\psi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\psi}`. This file compares the suspension form
$`\Omega_{\psi} = ds \land dt + \sigma_v` of $`\psi`, pulled back along $`id \times G`, with the
suspension form $`\Omega_{\varphi}` of $`\varphi`, and joins them by symplectic forms on the fixed
manifold $`X_{\varphi}`.

*The pulled back form.* Since $`G` lies over the circle, $`id \times G` pulls $`\Omega_{\psi}` back
to $`ds \land dt + G^{*} \sigma_v`
({forward}`TauCeti.SmoothMappingTorus.mpullback_prodMap_congrDiffeotopy_suspensionForm`). The
two-form $`G^{*} \sigma_v` on $`Y_{\varphi}` restricts to $`\sigma` on every fibre, like the fiber
form of $`\sigma` on $`Y_{\varphi}`, but it need not equal that fiber form: the two differ by terms
containing $`dt`. So $`id \times G` is in general not a symplectomorphism from $`\Omega_{\varphi}`
to $`\Omega_{\psi}`.

*A criterion.* For any two-form $`\tau` on $`Y_{\varphi}`, the form $`ds \land dt + \tau` on
$`X_{\varphi}` is closed exactly when $`\tau` is
({name}`TauCeti.SmoothMappingTorus.isClosed_wedge_timeForm_add_mpullback_snd_iff`), and it is
nondegenerate exactly when $`\tau` restricts to a nondegenerate form on every fibre of
$`Y_{\varphi}`
({name}`TauCeti.SmoothMappingTorus.isNondegenerate_wedge_timeForm_add_mpullback_snd_iff`).

*The isotopy of forms.* For every real $`s` the two-form

$`\Omega_s = \Omega_{\varphi} + s (G^{*} \sigma_v - \sigma_v)`

on $`X_{\varphi}`, with the difference pulled back from $`Y_{\varphi}`
({forward}`TauCeti.SmoothMappingTorus.suspensionIsotopyForm`), is $`ds \land dt + \tau_s` for a
two-form $`\tau_s = (1 - s) \sigma_v + s G^{*} \sigma_v` on $`Y_{\varphi}` restricting to $`\sigma`
on every fibre. By the criterion, $`\Omega_s` is closed exactly when $`\sigma` is
({forward}`TauCeti.SmoothMappingTorus.isClosed_suspensionIsotopyForm_iff`), nondegenerate exactly
when $`\sigma` is ({forward}`TauCeti.SmoothMappingTorus.isNondegenerate_suspensionIsotopyForm_iff`),
and so symplectic exactly when $`\sigma` is
({forward}`TauCeti.SmoothMappingTorus.isSymplectic_suspensionIsotopyForm_iff`). It starts at
$`\Omega_0 = \Omega_{\varphi}` ({forward}`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_zero`)
and ends at $`\Omega_1 = (id \times G)^{*} \Omega_{\psi}`
({forward}`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_one`). So a perturbation of the
monodromy through an isotopy of symplectomorphisms is realized, after the diffeomorphism
$`id \times G`, as an affine path of symplectic forms on the fixed suspension $`X_{\varphi}`.

*Hamiltonian isotopies.* When $`\Phi` is a Hamiltonian diffeotopy, $`G^{*} \sigma_v - \sigma_v` is
exact, so the forms $`\Omega_s` all have one de Rham class
({forward}`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_sub_suspensionIsotopyForm_mem_exactForms`):
the path stays in a single cohomology class, that of $`\Omega_{\varphi}`.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.suspensionIsotopyForm`: the forms
  $`\Omega_s = \Omega_{\varphi} + s (G^{*} \sigma_v - \sigma_v)` on $`X_{\varphi}`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.mpullback_prodMap_congrDiffeotopy_suspensionForm`:
  $`(id \times G)^{*} \Omega_{\psi} = ds \land dt + G^{*} \sigma_v`.
* {forward}`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_zero`,
  {forward}`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_one`: $`\Omega_0 = \Omega_{\varphi}`
  and $`\Omega_1 = (id \times G)^{*} \Omega_{\psi}`.
* {forward}`TauCeti.SmoothMappingTorus.isSymplectic_suspensionIsotopyForm_iff`: every $`\Omega_s` is
  symplectic exactly when $`\sigma` is.
* {forward}`TauCeti.SmoothMappingTorus.suspensionIsotopyForm_sub_suspensionIsotopyForm_mem_exactForms`:
  along a Hamiltonian isotopy, the forms $`\Omega_s` differ by exact forms.

## References

* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic &
  Geometric Topology 5 (2005), 301–354 (the form $`ds \land dt + \omega_{\varphi}` on
  $`\mathbb{R} \times Y_{\varphi}`).
* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 6.3 (symplectic mapping tori).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  {φ ψ : M ≃ₘ⟮I, I⟯ M} {Φ : Diffeotopy I ∞ M} (hΦ : ψ * Φ.final = φ) {σ : SmoothTwoForm I M}
  {hφ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {hψ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ}

include hΦ in
/-- The diffeomorphism $`(\theta, [t, x]) \mapsto (\theta, [t, g_t x])` of symplectic suspensions
induced by a diffeotopy {lean}`Φ` with $`\psi \circ \Phi_1 = \varphi` pulls the form
$`\Omega = ds \land dt + \sigma_v` of {lean}`ψ` back to $`ds \land dt + G^{*} \sigma_v`, where $`G`
is the induced diffeomorphism of mapping tori. -/
theorem mpullback_prodMap_congrDiffeotopy_suspensionForm :
    SmoothForm.mpullback (Prod.map id (congrDiffeotopy Φ hΦ le_rfl))
        (contMDiff_id.prodMap (congrDiffeotopy Φ hΦ le_rfl).contMDiff) (suspensionForm ψ σ hψ) =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd
          (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
            (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ)) := by
  have hm := (congrDiffeotopy Φ hΦ le_rfl).contMDiff
  rw [suspensionForm_def, map_add, SmoothForm.mpullback_prodMap_mpullback_snd contMDiff_id hm]
  -- The wedge `ds ∧ dt` has degree `1 + 1`, which `rw` does not match with the degree `2` of `Ω`.
  refine congrArg (· + _) ((SmoothForm.mpullback_prodMap_wedge_mpullback_fst_snd (k := 1) (l := 1)
    contMDiff_id hm _ _).trans ?_)
  rw [SmoothForm.mpullback_id, LinearMap.id_apply, mpullback_congrDiffeotopy_timeForm]

variable (Φ σ hφ hψ) in
/-- The two-forms $`\Omega_s = \Omega_{\varphi} + s (G^{*} \sigma_v - \sigma_v)` on
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, $`s \in \mathbb{R}`, joining the suspension form
$`\Omega_{\varphi}` of {lean}`φ` (at $`s = 0`) to the pullback of the suspension form
$`\Omega_{\psi}` of {lean}`ψ` along the diffeomorphism $`id \times G` induced by a diffeotopy
{lean}`Φ` with $`\psi \circ \Phi_1 = \varphi` (at $`s = 1`). Here $`\sigma_v` is the fiber form of
{lean}`σ` on $`Y_{\varphi}` and $`G^{*} \sigma_v` the pullback of the fiber form of {lean}`σ` on
$`Y_{\psi}`. When {lean}`σ` is symplectic and preserved by every time slice of {lean}`Φ`, all of
them are symplectic ({forward}`TauCeti.SmoothMappingTorus.isSymplectic_suspensionIsotopyForm_iff`).
-/
def suspensionIsotopyForm (s : ℝ) :
    SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) :=
  suspensionForm φ σ hφ + s • SmoothForm.mpullback Prod.snd contMDiff_snd
    (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl) (congrDiffeotopy Φ hΦ le_rfl).contMDiff
      (fiberForm ψ σ hψ) - fiberForm φ σ hφ)

/-- The form $`\Omega_s` is $`\Omega_{\varphi} + s (G^{*} \sigma_v - \sigma_v)`. -/
theorem suspensionIsotopyForm_def (s : ℝ) :
    suspensionIsotopyForm Φ hΦ σ hφ hψ s =
      suspensionForm φ σ hφ + s • SmoothForm.mpullback Prod.snd contMDiff_snd
        (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
          (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ) - fiberForm φ σ hφ) :=
  (rfl)

/-- At $`s = 0` the form $`\Omega_s` is the suspension form $`\Omega_{\varphi}` of {lean}`φ`. -/
@[simp]
theorem suspensionIsotopyForm_zero :
    suspensionIsotopyForm Φ hΦ σ hφ hψ 0 = suspensionForm φ σ hφ := by
  rw [suspensionIsotopyForm_def, zero_smul, add_zero]

/-- At $`s = 1` the form $`\Omega_s` is the pullback of the suspension form $`\Omega_{\psi}` of
{lean}`ψ` along the diffeomorphism $`id \times G` of symplectic suspensions induced by the
diffeotopy. -/
@[simp]
theorem suspensionIsotopyForm_one :
    suspensionIsotopyForm Φ hΦ σ hφ hψ 1 =
      SmoothForm.mpullback (Prod.map id (congrDiffeotopy Φ hΦ le_rfl))
        (contMDiff_id.prodMap (congrDiffeotopy Φ hΦ le_rfl).contMDiff) (suspensionForm ψ σ hψ) := by
  rw [suspensionIsotopyForm_def, one_smul, mpullback_prodMap_congrDiffeotopy_suspensionForm,
    suspensionForm_def, map_sub, add_add_sub_cancel]

/-- The form $`\Omega_s` is $`ds \land dt + \tau_s` for the two-form
$`\tau_s = \sigma_v + s (G^{*} \sigma_v - \sigma_v)` on $`Y_{\varphi}`. -/
private theorem suspensionIsotopyForm_eq_wedge_add (s : ℝ) :
    suspensionIsotopyForm Φ hΦ σ hφ hψ s =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd
          (fiberForm φ σ hφ + s • (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl)
            (congrDiffeotopy Φ hΦ le_rfl).contMDiff (fiberForm ψ σ hψ) - fiberForm φ σ hφ)) := by
  rw [suspensionIsotopyForm_def, suspensionForm_def, map_add, map_smul, add_assoc]

/-- The form $`\Omega_s` is closed exactly when {lean}`σ` is. -/
@[simp]
theorem isClosed_suspensionIsotopyForm_iff (s : ℝ) :
    (suspensionIsotopyForm Φ hΦ σ hφ hψ s).IsClosed ↔ σ.IsClosed := by
  rw [suspensionIsotopyForm_eq_wedge_add, isClosed_wedge_timeForm_add_mpullback_snd_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- On the fibre over `0`, both `σ_v` and `G^* σ_v` restrict to `σ`.
    have h₀ := h.mpullback (mk φ 0) (contMDiff_mk φ 0)
    simpa only [map_add, map_smul, map_sub, mpullback_mk_zero_mpullback_congrDiffeotopy,
      mpullback_mk_fiberForm, sub_self, smul_zero, add_zero] using h₀
  · have hφv : (fiberForm φ σ hφ).IsClosed := isClosed_fiberForm_iff.2 h
    exact hφv.add ((((isClosed_fiberForm_iff.2 h).mpullback _ _).sub hφv).smul s)

/-- *Along a Hamiltonian isotopy the forms $`\Omega_s` are cohomologous.* If {lean}`Φ` is a
Hamiltonian diffeotopy of $`(M, \sigma)`, then $`G^{*} \sigma_v - \sigma_v` is exact on
$`Y_{\varphi}`
({name}`TauCeti.SmoothMappingTorus.mpullback_congrDiffeotopy_fiberForm_sub_mem_exactForms`), so any
two of the forms $`\Omega_s = \Omega_{\varphi} + s (G^{*} \sigma_v - \sigma_v)` differ by an exact
form: all of them, and in particular $`\Omega_{\varphi} = \Omega_0` and
$`(id \times G)^{*} \Omega_{\psi} = \Omega_1`, have the same de Rham class.
-/
theorem suspensionIsotopyForm_sub_suspensionIsotopyForm_mem_exactForms (hH : Φ.IsHamiltonian σ)
    (s s' : ℝ) :
    suspensionIsotopyForm Φ hΦ σ hφ hψ s - suspensionIsotopyForm Φ hΦ σ hφ hψ s' ∈
      exactForms (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) 2 := by
  have hD := mpullback_congrDiffeotopy_fiberForm_sub_mem_exactForms hΦ hH hφ hψ
  rw [exactForms_succ] at hD ⊢
  obtain ⟨γ, hγ⟩ := hD
  have hX : SmoothForm.mpullback (Prod.snd : UnitAddCircle × SmoothMappingTorus φ → _) contMDiff_snd
      (SmoothForm.mpullback (congrDiffeotopy Φ hΦ le_rfl) (congrDiffeotopy Φ hΦ le_rfl).contMDiff
        (fiberForm ψ σ hψ) - fiberForm φ σ hφ) ∈
        LinearMap.range (mextDerivₗ (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (F := ℝ) 1) :=
    ⟨SmoothForm.mpullback Prod.snd contMDiff_snd γ, by rw [SmoothForm.mextDerivₗ_mpullback, hγ]⟩
  rw [suspensionIsotopyForm_def, suspensionIsotopyForm_def, add_sub_add_left_eq_sub]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ s hX) (Submodule.smul_mem _ s' hX)

variable (hΦσ : ∀ s, SmoothForm.mpullback (Φ.timeSlice s) (Φ.timeSlice s).contMDiff σ = σ)
include hΦσ

/-- If every time slice of the diffeotopy preserves {lean}`σ`, then the form $`\Omega_s` is
nondegenerate exactly when {lean}`σ` is. -/
theorem isNondegenerate_suspensionIsotopyForm_iff (s : ℝ) :
    (suspensionIsotopyForm Φ hΦ σ hφ hψ s).IsNondegenerate ↔ σ.IsNondegenerate := by
  rw [suspensionIsotopyForm_eq_wedge_add, isNondegenerate_wedge_timeForm_add_mpullback_snd_iff]
  -- On every fibre, both `σ_v` and `G^* σ_v` restrict to `σ`.
  simp only [map_add, map_smul, map_sub, mpullback_mk_fiberForm,
    mpullback_mk_mpullback_congrDiffeotopy_fiberForm hΦ hψ hΦσ, sub_self, smul_zero, add_zero,
    forall_const]

/-- If every time slice of the diffeotopy preserves {lean}`σ`, then the form $`\Omega_s` is
symplectic exactly when {lean}`σ` is. So a diffeotopy through symplectomorphisms of $`(M, \sigma)`
joins the suspension form of {lean}`φ` to the pullback of the suspension form of {lean}`ψ` along
$`id \times G` by symplectic forms on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`. -/
theorem isSymplectic_suspensionIsotopyForm_iff (s : ℝ) :
    (suspensionIsotopyForm Φ hΦ σ hφ hψ s).IsSymplectic ↔ σ.IsSymplectic :=
  ⟨fun h ↦ ⟨(isClosed_suspensionIsotopyForm_iff hΦ s).1 h.isClosed,
      (isNondegenerate_suspensionIsotopyForm_iff hΦ hΦσ s).1 h.isNondegenerate⟩,
    fun h ↦ ⟨(isClosed_suspensionIsotopyForm_iff hΦ s).2 h.isClosed,
      (isNondegenerate_suspensionIsotopyForm_iff hΦ hΦσ s).2 h.isNondegenerate⟩⟩

end TauCeti.SmoothMappingTorus
