/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Velocity.Basic
public import TauCeti.Geometry.Manifold.DeRham.Diffeotopy
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.SymplecticVectorField
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Velocity fields of symplectic isotopies modulo Hamiltonian vector fields

Let $`\sigma` be a two-form on a manifold $`M`. A vector field $`X` is Hamiltonian for $`\sigma`
when $`\iota_X \sigma = df` for a function $`f`
({name}`TauCeti.SmoothTwoForm.IsHamiltonianVectorField`). For a closed $`\sigma` and a symplectic
vector field $`X`, one whose contraction $`\iota_X \sigma` is closed, this says that the de Rham
class $`[\iota_X \sigma]` vanishes. This file computes velocity fields
$`X_t = (\partial_t \varphi_t) \circ \varphi_t^{-1}` of diffeotopies
({name}`TauCeti.Diffeotopy.velocity`) modulo such fields, the computations by which an isotopy is
corrected to a Hamiltonian isotopy in the proof that symplectic isotopies of zero flux are homotopic
to Hamiltonian isotopies.

* *Pushforward by a diffeomorphism isotopic to the identity.* If the final diffeomorphism
  $`\varphi_1` of a smooth diffeotopy preserves $`\sigma` and $`Y` is a smooth symplectic vector
  field, then the pushforward $`(\varphi_1)_* Y` differs from $`Y` by a Hamiltonian vector field of
  a smooth function ({forward}`TauCeti.Diffeotopy.exists_eval₂_mfderiv_final_eq_add`). Indeed
  $`\iota_{(\varphi_1)_* Y} \sigma = (\varphi_1^{-1})^* \iota_Y \sigma`, and pullback along
  $`\varphi_1^{-1}`, the final diffeomorphism of the inverse diffeotopy, is the identity on de Rham
  cohomology ({name}`TauCeti.Diffeotopy.mpullback_final_sub_mem_exactForms`).
* *Composites.* By the product velocity identity
  $`X_{\psi \varphi} = X_{\psi} + (\psi_t)_* X_{\varphi}`
  ({name}`TauCeti.Diffeotopy.velocity_trans`), if $`\psi_t` preserves $`\sigma`, $`X_{\varphi} - Z`
  is Hamiltonian and $`(\psi_t)_* Z - Z` is Hamiltonian, then so is
  $`X_{\psi \varphi} - X_{\psi} - Z`
  ({forward}`TauCeti.Diffeotopy.isHamiltonianVectorField_velocity_trans_sub_sub`).
* *Corrections.* If $`\psi_t` preserves $`\sigma` and $`X_{\varphi} - X_{\psi}` is Hamiltonian for
  $`f`, then the velocity field of the corrected isotopy $`\psi_t^{-1} \circ \varphi_t` is
  Hamiltonian for $`f \circ \psi_t`
  ({forward}`TauCeti.Diffeotopy.isHamiltonianVectorField_velocity_trans_symm`), since it is
  $`(\psi_t^{-1})_* (X_{\varphi} - X_{\psi})`.

These statements are pointwise in the time $`t`; nothing is claimed about the dependence of the
Hamiltonians on $`t`.

## Main results

* {forward}`TauCeti.Diffeotopy.eval₂_mfderiv_final_eq_add_of_mextDeriv_eq`: $`(\varphi_1)_* Y - Y`
  is the Hamiltonian vector field of every primitive of
  $`(\varphi_1^{-1})^* \iota_Y \sigma - \iota_Y \sigma`.
* {forward}`TauCeti.Diffeotopy.exists_eval₂_mfderiv_final_eq_add`: $`(\varphi_1)_* Y - Y` is
  Hamiltonian.
* {forward}`TauCeti.Diffeotopy.isHamiltonianVectorField_velocity_trans_sub_sub`: velocity fields of
  composites modulo Hamiltonian vector fields.
* {forward}`TauCeti.Diffeotopy.isHamiltonianVectorField_velocity_trans_symm`: the velocity field of
  $`\psi_t^{-1} \circ \varphi_t` is Hamiltonian when $`X_{\varphi} - X_{\psi}` is.
* {forward}`TauCeti.Diffeotopy.isHamiltonianVectorField_velocity_trans_symm_of_sub`: the same, when
  $`X_{\varphi}` and $`X_{\psi}` differ from a common vector field by Hamiltonian vector fields.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the proof of Theorem 10.2.5).
* Augustin Banyaga, _The Structure of Classical Diffeomorphism Groups_, Kluwer, 1997,
  Section 3.1.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace Diffeotopy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M}

/-- *Pushforward by a symplectomorphism, given a primitive.* If the final diffeomorphism
$`\varphi_1` of a smooth diffeotopy preserves {lean}`σ`, {lean}`Y` is a smooth vector field and
$`df = (\varphi_1^{-1})^* \iota_Y \sigma - \iota_Y \sigma`, then the pushforward $`(\varphi_1)_* Y`
differs from {lean}`Y` by the Hamiltonian vector field of {lean}`f`:
$`\sigma(d\varphi_1(Y(z)), v) = \sigma(Y(\varphi_1(z)), v) + df(v)` for every tangent vector
{lean}`v` at $`\varphi_1 z`. -/
theorem eval₂_mfderiv_final_eq_add_of_mextDeriv_eq (Φ : Diffeotopy I ∞ M)
    (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer σ)
    {Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} {f : M → ℝ}
    (hdf : mextDeriv (RoughForm.ofFunction I f) =
      ((SmoothForm.mpullback Φ.final.symm Φ.final.symm.contMDiff (σ.interiorₗ Y) -
        σ.interiorₗ Y : SmoothForm I M ℝ 1) : RoughForm I M ℝ 1))
    (z : M) (v : TangentSpace I (Φ.final z)) :
    SmoothBundleForm.eval₂ σ (Φ.final z) (mfderiv I I Φ.final z (Y z)) v =
      SmoothBundleForm.eval₂ σ (Φ.final z) (Y (Φ.final z)) v + mvfderiv I f (Φ.final z) v := by
  -- Evaluating `df = (φ₁⁻¹)^* ι_Y σ - ι_Y σ` at `φ₁ z` on `v`.
  have h := congrArg (fun (β : RoughForm I M ℝ 1) ↦ β (Φ.final z) ![v]) hdf
  simp only [mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    Submodule.coe_sub, Pi.sub_apply, _root_.sub_apply,
    SmoothForm.coe_mpullback, mpullback_apply, SmoothTwoForm.coe_interiorₗ,
    RoughForm.interior_apply, Matrix.cons_val_zero] at h
  -- The pulled-back term is `σ(Y z, v')` at `φ₁⁻¹ (φ₁ z) = z`, for `v' = d(φ₁⁻¹) v`; pushing both
  -- vectors forward by `dφ₁`, which preserves `σ`, gives `σ(dφ₁ (Y z), v)`.
  set v' := mfderiv I I Φ.final.symm (Φ.final z) v
  have hvec : (fun i ↦ mfderiv I I Φ.final.symm (Φ.final z) (![v] i)) = ![v'] := by
    funext i
    fin_cases i
    rfl
  rw [hvec] at h
  have hpt : (σ : RoughForm I M ℝ 2) (Φ.final.symm (Φ.final z))
      ![Y (Φ.final.symm (Φ.final z)), v'] = SmoothBundleForm.eval₂ σ z (Y z) v' :=
    (congrArg (fun w : M ↦ (σ : RoughForm I M ℝ 2) w ![(Y w : E), (v' : E)])
      (Φ.final.symm_apply_apply z)).trans (SmoothBundleForm.eval₂_apply σ z (Y z) v').symm
  rw [SmoothForm.eval₂_mfderiv_left_of_mem_diffeomorphStabilizer hΦ z (Y z) v, ← hpt,
    SmoothBundleForm.eval₂_apply, h]
  ring

/-- *Pushforward by a symplectomorphism isotopic to the identity.* If the final diffeomorphism
$`\varphi_1` of a smooth diffeotopy preserves {lean}`σ` and {lean}`Y` is a smooth symplectic vector
field, then the pushforward $`(\varphi_1)_* Y` differs from {lean}`Y` by the Hamiltonian vector
field of a smooth function $`f`: $`\sigma(d\varphi_1(Y(z)), v) = \sigma(Y(\varphi_1(z)), v) + df(v)`
for every tangent vector $`v` at $`\varphi_1 z`. -/
theorem exists_eval₂_mfderiv_final_eq_add (Φ : Diffeotopy I ∞ M)
    (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer σ)
    {Y : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (hY : Y ∈ σ.symplecticVectorFields) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (z : M) (v : TangentSpace I (Φ.final z)),
      SmoothBundleForm.eval₂ σ (Φ.final z) (mfderiv I I Φ.final z (Y z)) v =
        SmoothBundleForm.eval₂ σ (Φ.final z) (Y (Φ.final z)) v +
          mvfderiv I f (Φ.final z) v := by
  have hβ : σ.interiorₗ Y ∈ closedForms I M 1 := by
    rw [mem_closedForms, SmoothTwoForm.coe_interiorₗ]
    exact SmoothTwoForm.mem_symplecticVectorFields_iff.1 hY
  -- Pullback along `φ₁⁻¹`, the final map of the inverse diffeotopy, changes `ι_Y σ` by `df`.
  have hex := Φ.symm.mpullback_final_sub_mem_exactForms ⟨σ.interiorₗ Y, hβ⟩
  rw [final_symm] at hex
  obtain ⟨f, hf, hdf⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms I hex
  exact ⟨f, hf, Φ.eval₂_mfderiv_final_eq_add_of_mextDeriv_eq hΦ hdf⟩

/-- *Velocity fields of composites modulo Hamiltonian vector fields.* Let $`\psi_t` preserve
{lean}`σ` at time {lean}`t`, and let {lean}`Z` be a vector field whose pushforward $`(\psi_t)_* Z`
differs from {lean}`Z` by the Hamiltonian vector field of {lean}`g`. If $`X_{\varphi} - Z` is the
Hamiltonian vector field of {lean}`f` at time {lean}`t`, then $`X_{\psi \varphi} - X_{\psi} - Z` is
the Hamiltonian vector field of $`f \circ \psi_t^{-1} + g` for the composite diffeotopy
$`\psi_t \circ \varphi_t`. -/
theorem isHamiltonianVectorField_velocity_trans_sub_sub (Φ Ψ : Diffeotopy I ∞ M) {t : unitInterval}
    (hΨ : Ψ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) {Z : (x : M) → TangentSpace I x}
    {f g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f) (hg : MDifferentiable I 𝓘(ℝ) g)
    (hΦ : σ.IsHamiltonianVectorField f fun x ↦ Φ.velocity t x - Z x)
    (hZ : ∀ (z : M) (v : TangentSpace I (Ψ.timeSlice t z)),
      SmoothBundleForm.eval₂ σ (Ψ.timeSlice t z) (mfderiv I I (Ψ.timeSlice t) z (Z z)) v =
        SmoothBundleForm.eval₂ σ (Ψ.timeSlice t z) (Z (Ψ.timeSlice t z)) v +
          mvfderiv I g (Ψ.timeSlice t z) v) :
    σ.IsHamiltonianVectorField (fun x ↦ f ((Ψ.timeSlice t).symm x) + g x)
      fun x ↦ (Φ.trans Ψ).velocity t x - Ψ.velocity t x - Z x := by
  have hΨ' : (Ψ.timeSlice t).symm ∈ SmoothForm.diffeomorphStabilizer σ := by
    rw [← Diffeomorph.inv_def]
    exact (SmoothForm.diffeomorphStabilizer σ).inv_mem hΨ
  -- The pushforward `P = (ψ_t)_* (X_φ - Z)` of the Hamiltonian vector field of `f` is Hamiltonian
  -- for `f ∘ ψ_t⁻¹`.
  obtain ⟨P, hP⟩ : ∃ P : (x : M) → TangentSpace I x, P = fun x ↦
      mfderiv I I (Ψ.timeSlice t) ((Ψ.timeSlice t).symm x)
        (Φ.velocity t ((Ψ.timeSlice t).symm x) - Z ((Ψ.timeSlice t).symm x)) := ⟨_, rfl⟩
  have h₁ := hΦ.mpullback (X := P) (Ψ.timeSlice t).symm.contMDiff (fun _ ↦ hf _) fun x ↦ by
    rw [hP]
    exact (Ψ.timeSlice t).symm.mfderiv_apply_mfderiv_symm_apply (by simp) x _
  rw [SmoothForm.mem_diffeomorphStabilizer.1 hΨ'] at h₁
  have hPz : ∀ z, P (Ψ.timeSlice t z) =
      mfderiv I I (Ψ.timeSlice t) z (Φ.velocity t z - Z z) := fun z ↦ by
    subst hP
    exact congrArg (fun y ↦ (mfderiv I I (Ψ.timeSlice t) y (Φ.velocity t y - Z y) : E))
      ((Ψ.timeSlice t).symm_apply_apply z)
  -- By the product velocity identity, the remainder is `(ψ_t)_* Z - Z`, Hamiltonian for `g`.
  have hrest : ∀ z, ((fun x ↦ (Φ.trans Ψ).velocity t x - Ψ.velocity t x - Z x) - P)
      (Ψ.timeSlice t z) = mfderiv I I (Ψ.timeSlice t) z (Z z) - Z (Ψ.timeSlice t z) := fun z ↦ by
    rw [Pi.sub_apply, hPz, Φ.velocity_trans (by simp) Ψ t z, map_sub]
    abel
  have h₂ : σ.IsHamiltonianVectorField g
      ((fun x ↦ (Φ.trans Ψ).velocity t x - Ψ.velocity t x - Z x) - P) :=
    SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ by
      obtain ⟨z, rfl⟩ : ∃ z, Ψ.timeSlice t z = x :=
        ⟨(Ψ.timeSlice t).symm x, (Ψ.timeSlice t).apply_symm_apply x⟩
      rw [hrest, SmoothBundleForm.eval₂_sub_left, hZ z v, add_sub_cancel_left]
  have hsum := h₁.add h₂ (hf.comp ((Ψ.timeSlice t).symm.mdifferentiable (by simp))) hg
  rwa [add_sub_cancel] at hsum

/-- *The velocity field of a corrected isotopy.* If $`\psi_t` preserves {lean}`σ` and the difference
$`X_{\varphi} - X_{\psi}` of the velocity fields of two diffeotopies at time {lean}`t` is the
Hamiltonian vector field of a differentiable function {lean}`f`, then the velocity field of the
corrected diffeotopy $`\psi_t^{-1} \circ \varphi_t` at time {lean}`t`, which is
$`(\psi_t^{-1})_* (X_{\varphi} - X_{\psi})`, is the Hamiltonian vector field of $`f \circ \psi_t`.
-/
theorem isHamiltonianVectorField_velocity_trans_symm (Φ Ψ : Diffeotopy I ∞ M) {t : unitInterval}
    (hΨ : Ψ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) {f : M → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) f)
    (h : σ.IsHamiltonianVectorField f fun x ↦ Φ.velocity t x - Ψ.velocity t x) :
    σ.IsHamiltonianVectorField (f ∘ Ψ.timeSlice t) ((Φ.trans Ψ.symm).velocity t) := by
  have h' := h.mpullback (Ψ.timeSlice t).contMDiff (fun _ ↦ hf _)
    (Φ.mfderiv_timeSlice_velocity_trans_symm (by simp) Ψ t)
  rwa [SmoothForm.mem_diffeomorphStabilizer.1 hΨ] at h'

/-- *The velocity field of a corrected isotopy, given a common reference field.* If $`\psi_t`
preserves {lean}`σ` and, at time {lean}`t`, the velocity fields $`X_{\varphi}` and $`X_{\psi}` of
two diffeotopies differ from the same vector field {lean}`V` by the Hamiltonian vector fields of
differentiable functions {lean}`f` and {lean}`h`, then the velocity field of the corrected
diffeotopy $`\psi_t^{-1} \circ \varphi_t` at time {lean}`t` is the Hamiltonian vector field of
$`(f - h) \circ \psi_t`. -/
theorem isHamiltonianVectorField_velocity_trans_symm_of_sub (Φ Ψ : Diffeotopy I ∞ M)
    {t : unitInterval} (hΨ : Ψ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ)
    {V : (x : M) → TangentSpace I x} {f h : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hh : MDifferentiable I 𝓘(ℝ) h)
    (hΦV : σ.IsHamiltonianVectorField f fun x ↦ Φ.velocity t x - V x)
    (hΨV : σ.IsHamiltonianVectorField h fun x ↦ Ψ.velocity t x - V x) :
    σ.IsHamiltonianVectorField ((f - h) ∘ Ψ.timeSlice t) ((Φ.trans Ψ.symm).velocity t) := by
  -- The two velocity fields differ by the Hamiltonian vector field of `f - h`.
  have hdiff := hΦV.sub hΨV hf hh
  have hfield : ((fun x ↦ Φ.velocity t x - V x) - fun x ↦ Ψ.velocity t x - V x) =
      fun x ↦ Φ.velocity t x - Ψ.velocity t x :=
    funext fun x ↦ sub_sub_sub_cancel_right _ _ _
  rw [hfield] at hdiff
  exact isHamiltonianVectorField_velocity_trans_symm Φ Ψ hΨ (hf.sub hh) hdiff

end Diffeotopy

end TauCeti
