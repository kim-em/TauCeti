/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Moser
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import scripts.DocRoles

set_option doc.verso true

/-!
# The Moser isotopy

Let $`\sigma` be a smooth two-form on $`\mathbb{R} \times M` with slices
$`\sigma_t = \iota_t^* \sigma`, and let $`\alpha` be a smooth one-form on $`\mathbb{R} \times M`
with slices $`\alpha_t`. The *Moser vector field* {name}`TauCeti.SmoothTwoForm.moserVectorField` σ α
is $`X_t = (\sigma_t^\flat)^{-1}(-\alpha_t)`: wherever $`\sigma_t` is nondegenerate it is the unique
solution of Moser's equation $`\iota_{X_t} \sigma_t = -\alpha_t`
({name}`TauCeti.SmoothTwoForm.eq_moserVectorField_iff`). Where $`\sigma_t` is nondegenerate, it
vanishes exactly where $`\alpha_t` does
({name}`TauCeti.SmoothTwoForm.moserVectorField_eq_zero_iff`), and it depends smoothly on $`(t, x)`
when every slice $`\sigma_t` is nondegenerate
({name}`TauCeti.SmoothTwoForm.contMDiff_moserVectorField`).

On a compact manifold without boundary its time-dependent flow is defined for all times, and the
flow from time $`s` to time $`t` is a diffeomorphism, the *Moser isotopy*
{forward}`TauCeti.SmoothTwoForm.moserDiffeomorph`. When the slices $`\sigma_t` are closed and the
$`\alpha_t` are primitives of their velocity, $`\iota_t^* L_{\partial_t} \sigma = d\alpha_t`, it
pulls $`\sigma_t` back to $`\sigma_s` ({forward}`TauCeti.SmoothTwoForm.mpullback_moserDiffeomorph`).
Unlike the existence statements of {module}`TauCeti.Geometry.Symplectic.Manifold.Moser`, the isotopy
here is a definite function of the data $`(\sigma, \alpha)`: in particular it is the identity when
$`\alpha = 0` ({forward}`TauCeti.SmoothTwoForm.moserDiffeomorph_zero_primitive`), and more generally
it fixes every point at which $`\alpha_t` vanishes for all $`t`. Its maps from time $`0` give
*Moser's stability theorem* on a compact manifold
({forward}`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_eq`).

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.moserDiffeomorph`: on a compact manifold, the flow of the Moser
  vector field from $`s` to $`t`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.mpullback_moserDiffeomorph`: the Moser isotopy pulls $`\sigma_t`
  back to $`\sigma_s`.
* {forward}`TauCeti.SmoothTwoForm.moserDiffeomorph_apply_eq_self_of_forall_eq_zero`,
  {forward}`TauCeti.SmoothTwoForm.moserDiffeomorph_zero_primitive`: it fixes the common zeros of the
  $`\alpha_t`, and it is the identity for $`\alpha = 0`.
* {forward}`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_eq`: Moser's stability theorem on a
  compact manifold.

## References

* J. Moser, _On the volume elements on a manifold_, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser isotopy).
-/

public section

noncomputable section

open Bundle Set Function
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### The Moser isotopy -/

section Isotopy

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  {σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2}

variable [CompactSpace M]
  (hσ : ∀ t,
    IsNondegenerate (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
  (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
include hσ

/-- On a compact manifold, the Moser vector field of a family of nondegenerate two-forms has a
complete suspension: its time-dependent flow is defined for all times. -/
theorem isCompleteVectorField_timeDependentSuspensionField_moserVectorField :
    IsCompleteVectorField (timeDependentSuspensionField (moserVectorField σ α)) :=
  isCompleteVectorField_timeDependentSuspensionField_of_compactSpace
    ((contMDiff_moserVectorField hσ).of_le (by simp))

/-- *The Moser isotopy.* On a compact manifold without boundary, the time-dependent flow of the
Moser vector field $`(\sigma_t^\flat)^{-1}(-\alpha_t)` of a family of nondegenerate two-forms
$`\sigma_t` and a family of one-forms $`\alpha_t`, from time {lean}`s` to time {lean}`t`, as a
diffeomorphism. When the $`\sigma_t` are closed and the $`\alpha_t` are primitives of their
velocity, it pulls $`\sigma_t` back to $`\sigma_s`
({forward}`TauCeti.SmoothTwoForm.mpullback_moserDiffeomorph`). -/
def moserDiffeomorph (s t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  timeDependentFlowDiffeomorph
    (isCompleteVectorField_timeDependentSuspensionField_moserVectorField hσ α) le_top
    (contMDiff_moserVectorField hσ) s t

/-- The Moser isotopy is the time-dependent flow of the Moser vector field. -/
theorem moserDiffeomorph_apply (s t : ℝ) (x : M) :
    moserDiffeomorph hσ α s t x = timeDependentFlowOf (moserVectorField σ α) s t x :=
  timeDependentFlowDiffeomorph_apply _ _ _ s t x

/-- The Moser isotopy depends smoothly on both times and the point. -/
theorem contMDiff_moserDiffeomorph :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
      (fun p : (ℝ × ℝ) × M ↦ moserDiffeomorph hσ α p.1.1 p.1.2 p.2) := by
  simp only [moserDiffeomorph_apply]
  exact contMDiff_timeDependentFlowOf
    (isCompleteVectorField_timeDependentSuspensionField_moserVectorField hσ α) le_top
    (contMDiff_moserVectorField hσ)

/-- The Moser isotopy from a time to itself is the identity. -/
@[simp]
theorem moserDiffeomorph_self (s : ℝ) : moserDiffeomorph hσ α s s = Diffeomorph.refl I M ∞ :=
  Diffeomorph.ext fun x ↦ by
    rw [moserDiffeomorph_apply, timeDependentFlowOf_self, Diffeomorph.coe_refl, id]

/-- The Moser isotopy composes: flowing from {lean}`r` to {lean}`s` and then from {lean}`s` to
{lean}`t` is flowing from {lean}`r` to {lean}`t`. -/
@[simp]
theorem moserDiffeomorph_moserDiffeomorph (r s t : ℝ) (x : M) :
    moserDiffeomorph hσ α s t (moserDiffeomorph hσ α r s x) = moserDiffeomorph hσ α r t x := by
  simp only [moserDiffeomorph_apply]
  exact timeDependentFlowOf_trans
    (isCompleteVectorField_timeDependentSuspensionField_moserVectorField hσ α)
    ((contMDiff_moserVectorField hσ).of_le (by simp)) r s t x

/-- The inverse of the Moser isotopy from {lean}`s` to {lean}`t` is the Moser isotopy from {lean}`t`
to {lean}`s`. -/
@[simp]
theorem moserDiffeomorph_symm (s t : ℝ) :
    (moserDiffeomorph hσ α s t).symm = moserDiffeomorph hσ α t s :=
  Diffeomorph.ext fun x ↦
    (timeDependentFlowDiffeomorph_symm_apply _ _ _ s t x).trans
      (moserDiffeomorph_apply hσ α t s x).symm

/-- The Moser isotopy fixes every point at which $`\alpha_u` vanishes for all $`u`. -/
theorem moserDiffeomorph_apply_eq_self_of_forall_eq_zero {x : M}
    (hx : ∀ u, (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x = 0)
    (s t : ℝ) : moserDiffeomorph hσ α s t x = x := by
  rw [moserDiffeomorph_apply]
  exact timeDependentFlowOf_eq_self_of_forall_eq_zero
    ((contMDiff_moserVectorField hσ).of_le (by simp))
    (fun u ↦ (moserVectorField_eq_zero_iff (hσ u) x).2 (hx u)) s t

/-- The Moser isotopy of the zero family of one-forms is the identity. -/
@[simp]
theorem moserDiffeomorph_zero_primitive (s t : ℝ) :
    moserDiffeomorph hσ 0 s t = Diffeomorph.refl I M ∞ :=
  Diffeomorph.ext fun _ ↦
    moserDiffeomorph_apply_eq_self_of_forall_eq_zero hσ 0 (fun _ ↦ by simp) s t

variable {α}

/-- *Moser's theorem for the Moser isotopy.* Let the slices $`\sigma_t` be closed and nondegenerate,
and the $`\alpha_t` primitives of their velocity, $`\iota_t^* L_{\partial_t} \sigma = d\alpha_t`.
Then the Moser isotopy $`\varphi_{s,t}` pulls $`\sigma_t` back to $`\sigma_s`. -/
theorem mpullback_moserDiffeomorph
    (hcl : ∀ t, SmoothForm.IsClosed
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (hα : ∀ t, TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) =
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val)
    (s t : ℝ) :
    SmoothForm.mpullback (moserDiffeomorph hσ α s t) (moserDiffeomorph hσ α s t).contMDiff
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) =
      SmoothForm.mpullback (Prod.mk s) (contMDiff_const.prodMk contMDiff_id) σ := by
  refine Subtype.ext ?_
  rw [SmoothForm.coe_mpullback, funext (moserDiffeomorph_apply hσ α s t)]
  exact mpullback_timeDependentFlowOf_eq σ α (fun u ↦ ⟨hcl u, hσ u⟩) hα
    (fun u ↦ interior_moserVectorField (hσ u))
    (isCompleteVectorField_timeDependentSuspensionField_moserVectorField hσ α) s t

end Isotopy

/-- *Moser's stability theorem.* Let {lean}`σ` be a smooth two-form on $`\mathbb{R} \times M`, for a
compact boundaryless manifold {lean}`M`, whose slices $`\sigma_t = \iota_t^* \sigma` are symplectic,
and let {lean}`α` be a smooth one-form on $`\mathbb{R} \times M` whose slices are primitives of the
velocity, $`\iota_t^* L_{\partial_t} \sigma = d\alpha_t`. Then there is an isotopy $`\psi_t` of
{lean}`M`, jointly smooth in $`(t, x)`, with $`\psi_0 = id` and $`\psi_t^* \sigma_t = \sigma_0` for
every $`t`, which fixes every point at which $`\alpha_t` vanishes for all $`t`: the Moser isotopy
{name}`TauCeti.SmoothTwoForm.moserDiffeomorph` from time $`0`. -/
theorem exists_isotopy_mpullback_eq [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [CompactSpace M]
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 2) (α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ 1)
    (hσ : ∀ t, IsSymplectic
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ))
    (hα : ∀ t, TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) =
      mextDeriv (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).val) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧
      (∀ t x, (∀ u,
        (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x = 0) →
        ψ t x = x) ∧
      ∀ t, SmoothForm.mpullback (ψ t) (ψ t).contMDiff
          (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ) =
        SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) σ := by
  have hnd (t : ℝ) := (hσ t).isNondegenerate
  refine ⟨moserDiffeomorph hnd α 0, (contMDiff_moserDiffeomorph hnd α).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd), fun x ↦ ?_,
    fun t x hx ↦ moserDiffeomorph_apply_eq_self_of_forall_eq_zero hnd α hx 0 t,
    mpullback_moserDiffeomorph hnd (fun t ↦ (hσ t).isClosed) hα 0⟩
  rw [moserDiffeomorph_self, Diffeomorph.coe_refl, id]

end SmoothTwoForm

end TauCeti
