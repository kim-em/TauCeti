/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MappingTorus.ClosedOrbit
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.DeRham.Wedge
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic form of a symplectic suspension

Let $`\varphi` (a map from $`M` to $`M` for the model $`I`) be a diffeomorphism of a locally compact
Hausdorff smooth manifold preserving a two-form $`\sigma`, and let
$`Y_{\varphi} = (\mathbb{R} \times M) / ((t, x) \sim (t + 1, \varphi^{-1} x))` be its smooth mapping
torus ({name}`TauCeti.SmoothMappingTorus` applied to φ), with time form $`dt` and fiber form
$`\sigma_v`. On the product $`X_{\varphi} = (\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` of a
second circle with the mapping torus, this file defines the two-form

$`\Omega = ds \land dt + \sigma_v`

({forward}`TauCeti.SmoothMappingTorus.suspensionForm` applied to φ, σ and hσ), where $`ds` and
$`dt`, $`\sigma_v` are pulled back along the two projections of $`X_{\varphi}`.

In the coordinates $`(s, t, x)` of $`\mathbb{R} \times \mathbb{R} \times M`, through the local
diffeomorphism $`(t, x) \mapsto [t, x]` onto $`Y_{\varphi}`, the form $`\Omega` is
$`ds \land dt + \sigma`: it pairs $`a \partial_s + b \partial_t + v` with
$`a' \partial_s + b' \partial_t + v'` to $`a b' - a' b + \sigma(v, v')`
({forward}`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_mk`). Hence $`\Omega` is fiberwise
nondegenerate exactly when $`\sigma` is. More generally, for any two-form $`\tau` on $`Y_{\varphi}`,
the form $`ds \land dt + \tau` is nondegenerate exactly when $`\tau` restricts to a nondegenerate
form on every fibre $`x \mapsto [t, x]`
({forward}`TauCeti.SmoothMappingTorus.isNondegenerate_wedge_timeForm_add_mpullback_snd_iff`),
whatever its values on $`\partial_t`, and it is closed exactly when $`\tau` is
({forward}`TauCeti.SmoothMappingTorus.isClosed_wedge_timeForm_add_mpullback_snd_iff`); the fiber
form $`\sigma_v` is the case $`\tau = \sigma_v`, which restricts to $`\sigma` on every fibre. Since
$`\sigma_v` is closed exactly when $`\sigma` is, $`\Omega` is closed exactly when $`\sigma` is. So a
symplectomorphism $`\varphi` of a symplectic manifold $`(M, \sigma)` makes $`(X_{\varphi}, \Omega)`
a symplectic manifold. No compactness of $`M` is needed.

On the mapping torus itself the fiber form $`\sigma_v` of a nondegenerate $`\sigma` is degenerate in
exactly one direction: its kernel at every point is the line spanned by the vector field
$`T = \partial_t` ({forward}`TauCeti.SmoothMappingTorus.ker_bilinFormAt_fiberForm`).

A point $`x` of period $`d` of $`\varphi` gives a closed orbit
$`\gamma : \mathbb{R} / d\mathbb{Z} \to Y_{\varphi}`, $`[t] \mapsto [t, x]`, of the suspension flow,
and with it the orbit torus

$`u : (\mathbb{R} / \mathbb{Z}) \times (\mathbb{R} / d\mathbb{Z}) \to X_{\varphi}`,
$`(s, \theta) \mapsto (s, \gamma \theta)`

({name}`TauCeti.SmoothMappingTorus.orbitTorus` applied to φ and h). Its image is the product of the
$`s`-circle with the image of $`\gamma`, and it is a smooth embedding exactly when $`d` is the least
period of $`x`. The fiber form $`\sigma_v` vanishes on it, so $`u` pulls $`\Omega` back to the
product $`ds \land dt_d` of the time forms of the two circles. The period $`d` need not be the least
period: for a multiple of it the orbit torus has the same image, which it traverses several times,
and the formula for the pullback of $`\Omega` holds with that $`d`.

## Main definitions

* {forward}`TauCeti.SmoothMappingTorus.suspensionForm` applied to φ, σ and hσ: the two-form
  $`\Omega = ds \land dt + \sigma_v` on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`.

## Main results

* {forward}`TauCeti.SmoothMappingTorus.eval₂_wedge_timeForm_add_mpullback_snd`,
  {forward}`TauCeti.SmoothMappingTorus.eval₂_wedge_timeForm_add_mpullback_snd_mk`: the evaluation of
  $`ds \land dt + \tau`, for any two-form $`\tau` on $`Y_{\varphi}`, through the components of the
  tangent vectors and in the coordinates $`(s, t, x)`.
* {forward}`TauCeti.SmoothMappingTorus.mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv`,
  {forward}`TauCeti.SmoothMappingTorus.mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv`: in
  the coordinates $`(s, t, x)`, the circle form $`ds` and the time form $`dt` send
  $`a \partial_s + b \partial_t + v` to $`a` and to $`b`.
* {forward}`TauCeti.SmoothMappingTorus.linearIndependent_mpullback_fst_timeForm_mpullback_snd_timeForm`:
  for $`M` nonempty, $`ds` and $`dt` are linearly independent.
* {forward}`TauCeti.SmoothMappingTorus.eval₂_suspensionForm`: the evaluation of $`\Omega` on two
  tangent vectors of $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, through their components.
* {forward}`TauCeti.SmoothMappingTorus.eval₂_suspensionForm_mk`: in the coordinates $`(s, t, x)`,
  $`\Omega` pairs $`a \partial_s + b \partial_t + v` with $`a' \partial_s + b' \partial_t + v'` to
  $`a b' - a' b + \sigma(v, v')`.
* {forward}`TauCeti.SmoothMappingTorus.exists_eq_symm_tangentSpaceProdEquiv`,
  {forward}`TauCeti.SmoothMappingTorus.symm_tangentSpaceProdEquiv_eq_zero_iff`: every tangent vector
  of $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` at $`(\theta, [t, x])` is
  $`a \partial_s + b \partial_t + v` in the coordinates $`(s, t, x)`, and it vanishes exactly when
  $`a`, $`b` and $`v` do.
* {forward}`TauCeti.SmoothMappingTorus.ker_bilinFormAt_fiberForm`: the kernel of the fiber form
  $`\sigma_v` of a nondegenerate $`\sigma` is the line spanned by $`T = \partial_t`.
* {forward}`TauCeti.SmoothMappingTorus.mpullback_prodMap_map_suspensionForm`: for a smooth map $`g`
  intertwining $`\varphi` and $`\psi`, the map $`(\theta, [t, x]) \mapsto (\theta, [t, g x])` pulls
  the form $`\Omega` built from $`\tau` back to the form $`\Omega` built from $`g^* \tau`. So a
  conjugacy of symplectomorphisms that is itself a symplectomorphism induces a symplectomorphism of
  the suspensions.
* {forward}`TauCeti.SmoothMappingTorus.isNondegenerate_wedge_timeForm_add_mpullback_snd_iff`,
  {forward}`TauCeti.SmoothMappingTorus.isClosed_wedge_timeForm_add_mpullback_snd_iff`:
  $`ds \land dt + \tau` is nondegenerate exactly when $`\tau` is nondegenerate on every fibre, and
  closed exactly when $`\tau` is.
* {forward}`TauCeti.SmoothMappingTorus.isClosed_suspensionForm_iff`,
  {forward}`TauCeti.SmoothMappingTorus.isNondegenerate_suspensionForm_iff`,
  {forward}`TauCeti.SmoothMappingTorus.isSymplectic_suspensionForm_iff`: $`\Omega` is closed,
  nondegenerate or symplectic exactly when $`\sigma` is.
* {name}`TauCeti.SmoothMappingTorus.mpullback_orbitTorus_mpullback_snd_fiberForm`,
  {forward}`TauCeti.SmoothMappingTorus.mpullback_orbitTorus_wedge_timeForm`,
  {forward}`TauCeti.SmoothMappingTorus.mpullback_orbitTorus_suspensionForm`: the orbit torus pulls
  $`\sigma_v` back to zero, and both $`ds \land dt` and $`\Omega` back to $`ds \land dt_d`.

## References

* Michael Hutchings and Michael Sullivan, _The periodic Floer homology of a Dehn twist_, Algebraic &
  Geometric Topology 5 (2005), 301–354 (the form $`ds \land dt + \omega_{\varphi}` on
  $`\mathbb{R} \times Y_{\varphi}`).
-/

public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-- The two-form $`\Omega = ds \land dt + \sigma_v` on the product
$`(\mathbb{R} / \mathbb{Z})_s \times Y_{\varphi}` of a circle with the mapping torus $`Y_{\varphi}`
of a diffeomorphism {lean}`φ` preserving the two-form {lean}`σ`. Here $`ds` is the time form of the
circle factor, and $`dt` and $`\sigma_v` are the time form and the fiber form of {lean}`σ` on
$`Y_{\varphi}`. When {lean}`σ` is symplectic, so is $`\Omega`
({forward}`TauCeti.SmoothMappingTorus.isSymplectic_suspensionForm_iff`). -/
def suspensionForm (σ : SmoothTwoForm I M) (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) :
    SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) :=
  SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
      (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
    SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ)

variable {φ} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}

/-- The form $`\Omega` is the sum of the wedge $`ds \land dt` of the pulled back time forms and of
the pulled back fiber form $`\sigma_v`. -/
theorem suspensionForm_def :
    suspensionForm φ σ hσ =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd (fiberForm φ σ hσ) :=
  (rfl)

/-- The form $`ds \land dt + \tau` on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, built from
any two-form {lean}`τ` on $`Y_{\varphi}`, evaluated on two tangent vectors through their circle and
mapping torus components. -/
theorem eval₂_wedge_timeForm_add_mpullback_snd
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ))
    (p : UnitAddCircle × SmoothMappingTorus φ) (v w : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) p) :
    SmoothBundleForm.eval₂
        (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
            (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
          SmoothForm.mpullback Prod.snd contMDiff_snd τ) p v w =
      (AddCircle.timeForm 1).val p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] *
          (timeForm φ).val p.2 ![(Manifold.tangentSpaceProdEquiv p w).2] -
        (AddCircle.timeForm 1).val p.1 ![(Manifold.tangentSpaceProdEquiv p w).1] *
          (timeForm φ).val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] +
        SmoothBundleForm.eval₂ τ p.2 (Manifold.tangentSpaceProdEquiv p v).2
          (Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_wedge_one_one, SmoothForm.eval₂_mpullback_snd]
  simp only [SmoothForm.mpullback_fst_apply, SmoothForm.mpullback_snd_apply,
    Matrix.vec_single_eq_const]

/-- The form $`\Omega = ds \land dt + \sigma_v` evaluated on two tangent vectors of
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, through their circle and mapping torus components.
-/
theorem eval₂_suspensionForm (p : UnitAddCircle × SmoothMappingTorus φ)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) p) :
    SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) p v w =
      (AddCircle.timeForm 1).val p.1 ![(Manifold.tangentSpaceProdEquiv p v).1] *
          (timeForm φ).val p.2 ![(Manifold.tangentSpaceProdEquiv p w).2] -
        (AddCircle.timeForm 1).val p.1 ![(Manifold.tangentSpaceProdEquiv p w).1] *
          (timeForm φ).val p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] +
        SmoothBundleForm.eval₂ (fiberForm φ σ hσ) p.2 (Manifold.tangentSpaceProdEquiv p v).2
          (Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [suspensionForm_def, eval₂_wedge_timeForm_add_mpullback_snd]

/-- In the coordinates $`(s, t, x)` of $`\mathbb{R} \times \mathbb{R} \times M`, the form
$`ds \land dt + \tau` built from any two-form {lean}`τ` on $`Y_{\varphi}` pairs, at
$`(\theta, [t, x])`, the vector $`a \partial_s + b \partial_t + v` with
$`a' \partial_s + b' \partial_t + v'` to
$`a b' - a' b + \tau(b \partial_t + v, b' \partial_t + v')`. Here $`b \partial_t + v` is the image
of the tangent vector $`(b, v)` of $`\mathbb{R} \times M` under the differential of
$`(t, x) \mapsto [t, x]`. -/
theorem eval₂_wedge_timeForm_add_mpullback_snd_mk
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) (θ : UnitAddCircle) (t : ℝ) (x : M)
    (a a' b b' : ℝ) (v v' : TangentSpace I x) :
    SmoothBundleForm.eval₂
        (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
            (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
          SmoothForm.mpullback Prod.snd contMDiff_snd τ) (θ, mk φ t x)
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))))
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a', mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v')))) =
      a * b' - a' * b + SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x))
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v'))) := by
  rw [eval₂_wedge_timeForm_add_mpullback_snd]
  simp only [ContinuousLinearEquiv.apply_symm_apply, AddCircle.timeForm_apply]
  rw [timeForm_apply_mfderiv_uncurry_mk, timeForm_apply_mfderiv_uncurry_mk]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  -- The one-entry vectors `![a]` and `![a']` evaluate at `0` to `a` and `a'`.
  rfl

/-- The circle form $`ds` of $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` sends
$`a \partial_s + b \partial_t + v` at $`(\theta, [t, x])`, in the coordinates $`(s, t, x)`, to
{lean}`a`. -/
theorem mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv (θ : UnitAddCircle) (t : ℝ)
    (x : M) (a b : ℝ) (v : TangentSpace I x) :
    (SmoothForm.mpullback (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) Prod.fst contMDiff_fst
        (AddCircle.timeForm 1)).val (θ, mk φ t x)
        ![(Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))] = a := by
  simp only [SmoothForm.mpullback_fst_apply, AddCircle.timeForm_apply, Matrix.cons_val_zero,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The time form $`dt` of $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` sends
$`a \partial_s + b \partial_t + v` at $`(\theta, [t, x])`, in the coordinates $`(s, t, x)`, to
{lean}`b`. -/
theorem mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv (θ : UnitAddCircle) (t : ℝ)
    (x : M) (a b : ℝ) (v : TangentSpace I x) :
    (SmoothForm.mpullback (I := 𝓘(ℝ).prod (𝓘(ℝ).prod I)) Prod.snd contMDiff_snd (timeForm φ)).val
        (θ, mk φ t x)
        ![(Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))] = b := by
  have h := timeForm_apply_mfderiv_uncurry_mk φ t x
    ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))
  simp only [ContinuousLinearEquiv.apply_symm_apply, timeForm_apply] at h
  simp only [SmoothForm.mpullback_snd_apply, timeForm_apply, Matrix.cons_val_zero,
    ContinuousLinearEquiv.apply_symm_apply]
  -- `h` is the goal, with the one-element family `![w]` evaluated at `0`.
  exact h

variable (φ) in
/-- *The circle and time forms are linearly independent.* When {lean}`M` is nonempty, the circle
form $`ds` and the time form $`dt` of $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` are linearly
independent one-forms. -/
theorem linearIndependent_mpullback_fst_timeForm_mpullback_snd_timeForm [Nonempty M] :
    LinearIndependent ℝ ![SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1),
      SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)] := by
  obtain ⟨x⟩ := ‹Nonempty M›
  -- Evaluate at the vectors `∂_s` and `∂_t` of the point `([0], [0, x])`.
  let e : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ((0 : UnitAddCircle), mk φ 0 x) →
      (SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ 1 →ₗ[ℝ]
        ℝ) := fun V ↦
    { toFun := fun a ↦ a.val _ ![V]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  set D := mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (0, x)
  set V₁ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ((0 : UnitAddCircle), mk φ 0 x) :=
    (Manifold.tangentSpaceProdEquiv _).symm
      ((1 : ℝ), D ((Manifold.tangentSpaceProdEquiv (0, x)).symm ((0 : ℝ), 0)))
  set V₂ : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ((0 : UnitAddCircle), mk φ 0 x) :=
    (Manifold.tangentSpaceProdEquiv _).symm
      ((0 : ℝ), D ((Manifold.tangentSpaceProdEquiv (0, x)).symm ((1 : ℝ), 0)))
  have h₁s : e V₁ (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)) = 1 :=
    mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv 0 0 x 1 0 0
  have h₁t : e V₁ (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) = 0 :=
    mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv 0 0 x 1 0 0
  have h₂s : e V₂ (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1)) = 0 :=
    mpullback_fst_timeForm_apply_symm_tangentSpaceProdEquiv 0 0 x 0 1 0
  have h₂t : e V₂ (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) = 1 :=
    mpullback_snd_timeForm_apply_symm_tangentSpaceProdEquiv 0 0 x 0 1 0
  refine LinearIndependent.pair_iff.2 fun c d hcd ↦ ⟨?_, ?_⟩
  · have h := congrArg (e V₁) hcd
    rw [map_add, map_smul, map_smul, h₁s, h₁t, map_zero, smul_eq_mul, smul_eq_mul] at h
    linarith
  · have h := congrArg (e V₂) hcd
    rw [map_add, map_smul, map_smul, h₂s, h₂t, map_zero, smul_eq_mul, smul_eq_mul] at h
    linarith

/-- In the coordinates $`(s, t, x)` of $`\mathbb{R} \times \mathbb{R} \times M`, the form $`\Omega`
is $`ds \land dt + \sigma`: at $`(\theta, [t, x])` it pairs the vector
$`a \partial_s + b \partial_t + v` with $`a' \partial_s + b' \partial_t + v'` to
$`a b' - a' b + \sigma(v, v')`. Here $`b \partial_t + v` is the image of the tangent vector
$`(b, v)` of $`\mathbb{R} \times M` under the differential of $`(t, x) \mapsto [t, x]`. -/
theorem eval₂_suspensionForm_mk (θ : UnitAddCircle) (t : ℝ) (x : M) (a a' b b' : ℝ)
    (v v' : TangentSpace I x) :
    SmoothBundleForm.eval₂ (suspensionForm φ σ hσ) (θ, mk φ t x)
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))))
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a', mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b', v')))) =
      a * b' - a' * b + SmoothBundleForm.eval₂ σ x v v' := by
  rw [suspensionForm_def, eval₂_wedge_timeForm_add_mpullback_snd_mk]
  refine congrArg (a * b' - a' * b + ·) ((eval₂_fiberForm_mfderiv_uncurry_mk t x _ _).trans ?_)
  simp only [ContinuousLinearEquiv.apply_symm_apply]

omit [T2Space M] [LocallyCompactSpace M] in
/-- Every tangent vector of $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` at $`(\theta, [t, x])`
is $`a \partial_s + b \partial_t + v` in the coordinates $`(s, t, x)`. -/
theorem exists_eq_symm_tangentSpaceProdEquiv [T2Space M] [LocallyCompactSpace M]
    (θ : UnitAddCircle) (t : ℝ) (x : M)
    (V : TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (θ, mk φ t x)) :
    ∃ (a b : ℝ) (v : TangentSpace I x), V = (Manifold.tangentSpaceProdEquiv _).symm
      (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))) := by
  set e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (θ, mk φ t x)
  set e' := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)
  obtain ⟨w, hw⟩ :=
    ((isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv (by simp) (t, x)).surjective (e V).2
  refine ⟨(e V).1, (e' w).1, (e' w).2, ?_⟩
  rw [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply, hw, Prod.mk.eta,
    ContinuousLinearEquiv.symm_apply_apply]

omit [T2Space M] [LocallyCompactSpace M] in
/-- In the coordinates $`(s, t, x)`, the vector $`a \partial_s + b \partial_t + v` vanishes exactly
when {lean}`a`, {lean}`b` and {lean}`v` do. -/
theorem symm_tangentSpaceProdEquiv_eq_zero_iff [T2Space M] [LocallyCompactSpace M]
    (θ : UnitAddCircle) (t : ℝ) (x : M) (a b : ℝ) (v : TangentSpace I x) :
    (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (θ, mk φ t x)).symm
        (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))) = 0 ↔
      a = 0 ∧ b = 0 ∧ v = 0 := by
  set D := mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
  set e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := 𝓘(ℝ).prod I) (θ, mk φ t x)
  set e' := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)
  have hD : Injective D :=
    ((isLocalDiffeomorph_uncurry_mk φ).isInvertible_mfderiv (by simp) (t, x)).injective
  constructor
  · intro h
    have h₁ := Prod.ext_iff.1 (e.symm.map_eq_zero_iff.1 h)
    have h₂ := Prod.ext_iff.1 (e'.symm.map_eq_zero_iff.1 (hD (h₁.2.trans D.map_zero.symm)))
    exact ⟨h₁.1, h₂.1, h₂.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact e.symm.map_eq_zero_iff.2
      (Prod.ext rfl ((congrArg D (e'.symm.map_eq_zero_iff.2 rfl)).trans D.map_zero))

/-- The fiber form $`\sigma_v` of a nondegenerate two-form {lean}`σ` preserved by {lean}`φ` has
kernel the line spanned by the vector field $`T = \partial_t` at every point of the mapping torus.
-/
theorem ker_bilinFormAt_fiberForm (h : σ.IsNondegenerate) (y : SmoothMappingTorus φ) :
    LinearMap.ker ((fiberForm φ σ hσ).bilinFormAt y) = ℝ ∙ timeVectorField φ y := by
  obtain ⟨⟨t, x⟩, rfl⟩ : ∃ p : ℝ × M, mk φ p.1 p.2 = y := uncurry_mk_surjective φ y
  set D := mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
  set B := (fiberForm φ σ hσ).bilinFormAt (mk φ t x)
  -- The vector `T` pairs to zero with every vector.
  have hT : B (timeVectorField φ (mk φ t x)) = 0 := LinearMap.ext fun w' ↦ by
    rw [SmoothForm.bilinFormAt_apply, eval₂_fiberForm_timeVectorField_left, LinearMap.zero_apply]
  refine le_antisymm (fun w hw ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_ker.2 hT))
  obtain ⟨b, v, rfl⟩ := exists_mfderiv_uncurry_mk_eq φ t x w
  -- Pairing with the vectors `v'` tangent to the fiber gives `σ(v, v') = 0`, so `v = 0`.
  obtain rfl : v = 0 := (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 h) x v fun v' ↦ by
    have h₁ := eval₂_fiberForm_mfderiv_uncurry_mk (hτ := hσ) t x
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v))
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm (0, v'))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h₁
    have h₂ := LinearMap.congr_fun (LinearMap.mem_ker.1 hw)
      (D ((Manifold.tangentSpaceProdEquiv (t, x)).symm (0, v')))
    exact h₁.symm.trans ((SmoothForm.bilinFormAt_apply _ _ _ _).symm.trans
      (h₂.trans (LinearMap.zero_apply _)))
  -- The vector `b ∂_t` is the image of `(b, 0) = b • (1, 0)`.
  refine Submodule.mem_span_singleton.2
    ⟨b, (congrArg (b • ·) (timeVectorField_mk φ t x)).trans ?_⟩
  refine (D.map_smul b _).symm.trans (congrArg D
    (((Manifold.tangentSpaceProdEquiv (t, x)).symm.map_smul b _).symm.trans ?_))
  exact congrArg (Manifold.tangentSpaceProdEquiv (t, x)).symm (Prod.ext (mul_one b) (smul_zero b))

/-- On the fibre through $`[t, x]`, the restriction of a two-form {lean}`τ` on $`Y_{\varphi}` is
{lean}`τ` on the vectors $`0 \partial_t + v`. -/
private theorem eval₂_mpullback_mk_eq (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ))
    (t : ℝ) (x : M) (v v' : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) τ) x v v' =
      SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x))
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v)))
        (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v'))) := by
  rw [SmoothForm.eval₂_mpullback, mfderiv_mk_apply φ (by simp), mfderiv_mk_apply φ (by simp)]
  -- The zero of the tangent line of `ℝ` is the real number `0`.
  rfl

omit [IsManifold I ∞ M] in
private theorem mfderiv_uncurry_mk_symm_zero (t : ℝ) (x : M) :
    mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), 0)) = 0 :=
  (congrArg _ ((Manifold.tangentSpaceProdEquiv (t, x)).symm.map_eq_zero_iff.2 rfl)).trans
    (map_zero _)

private theorem eval₂_mfderiv_uncurry_mk_symm_zero_left
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) (t : ℝ) (x : M)
    (w : TangentSpace (𝓘(ℝ).prod I) (uncurry (mk φ) (t, x))) :
    SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x))
      (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), 0))) w = 0 := by
  rw [mfderiv_uncurry_mk_symm_zero]
  exact SmoothBundleForm.eval₂_zero_left τ _ w

private theorem eval₂_mfderiv_uncurry_mk_symm_zero_right
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) (t : ℝ) (x : M)
    (v : TangentSpace (𝓘(ℝ).prod I) (uncurry (mk φ) (t, x))) :
    SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x)) v
      (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), 0))) = 0 := by
  rw [mfderiv_uncurry_mk_symm_zero]
  exact SmoothBundleForm.eval₂_zero_right τ _ v

/-- If $`ds \land dt + \tau` is nondegenerate, then so is the restriction of {lean}`τ` to every
fibre: a vector $`v` in the kernel of the restriction at $`[t, x]` gives the vector
$`-\tau(v, \partial_t) \partial_s + v` in the kernel of $`ds \land dt + \tau`. -/
private theorem isNondegenerate_mpullback_mk_of_isNondegenerate
    {τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)}
    (h : (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd τ :
          SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
            (UnitAddCircle × SmoothMappingTorus φ)).IsNondegenerate) (t : ℝ) :
    SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) τ) := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft] at h ⊢
  intro x v hv
  set β : ℝ := SmoothBundleForm.eval₂ τ (uncurry (mk φ) (t, x))
    (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v)))
    (mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), 0))) with hβ
  have hW := h ((0 : UnitAddCircle), mk φ t x) ((Manifold.tangentSpaceProdEquiv _).symm
    (-β, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
      ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v)))) fun W ↦ by
    obtain ⟨a', b', v', rfl⟩ := exists_eq_symm_tangentSpaceProdEquiv _ _ _ W
    -- The vector `b' ∂_t + v'` is `b' • ∂_t + (0 ∂_t + v')`.
    have hsplit : (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm (b', v') =
        b' • (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm ((1 : ℝ), 0) +
          (Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) (t, x)).symm ((0 : ℝ), v') := by
      rw [← map_smul, ← map_add]
      refine congrArg _ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst]
        -- `b' • 1 + 0` is `b' * 1 + 0` in the real tangent line.
        exact (by ring : b' = b' * 1 + 0)
      · simp
    have hv' := hv v'
    rw [eval₂_mpullback_mk_eq] at hv'
    rw [eval₂_wedge_timeForm_add_mpullback_snd_mk, hsplit, map_add, map_smul]
    rw [SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_smul_right, ← hβ, hv',
      smul_eq_mul]
    ring
  exact ((symm_tangentSpaceProdEquiv_eq_zero_iff _ _ _ _ _ _).1 hW).2.2

/-- If the restriction of {lean}`τ` to every fibre is nondegenerate, then so is
$`ds \land dt + \tau`: pairing a vector $`a \partial_s + b \partial_t + v` of its kernel with
$`\partial_s`, with the vectors tangent to the fibre and with $`\partial_t` gives $`b = 0`, $`v = 0`
and $`a = 0` in turn. -/
private theorem isNondegenerate_of_forall_isNondegenerate_mpullback_mk
    {τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)}
    (h : ∀ t : ℝ,
      SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) τ)) :
    (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd τ :
          SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
            (UnitAddCircle × SmoothMappingTorus φ)).IsNondegenerate := by
  simp only [SmoothTwoForm.isNondegenerate_iff_separatingLeft] at h ⊢
  rintro ⟨θ, y⟩ V hV
  obtain ⟨t, x, rfl⟩ : ∃ (t : ℝ) (x : M), mk φ t x = y :=
    let ⟨p, hp⟩ := uncurry_mk_surjective φ y; ⟨p.1, p.2, hp⟩
  obtain ⟨a, b, v, rfl⟩ := exists_eq_symm_tangentSpaceProdEquiv θ t x V
  have hb : b = 0 := by
    have h₁ := hV ((Manifold.tangentSpaceProdEquiv _).symm
      ((1 : ℝ), mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), 0))))
    rw [eval₂_wedge_timeForm_add_mpullback_snd_mk] at h₁
    rw [eval₂_mfderiv_uncurry_mk_symm_zero_right] at h₁
    linarith
  subst hb
  have hv : v = 0 := h t x v fun v' ↦ by
    have h₁ := hV ((Manifold.tangentSpaceProdEquiv _).symm
      ((0 : ℝ), mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((0 : ℝ), v'))))
    rw [eval₂_wedge_timeForm_add_mpullback_snd_mk] at h₁
    rw [eval₂_mpullback_mk_eq]
    linarith
  subst hv
  have ha : a = 0 := by
    have h₁ := hV ((Manifold.tangentSpaceProdEquiv _).symm
      ((0 : ℝ), mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
        ((Manifold.tangentSpaceProdEquiv (t, x)).symm ((1 : ℝ), 0))))
    rw [eval₂_wedge_timeForm_add_mpullback_snd_mk] at h₁
    rw [eval₂_mfderiv_uncurry_mk_symm_zero_left] at h₁
    linarith
  exact (symm_tangentSpaceProdEquiv_eq_zero_iff _ _ _ _ _ _).2 ⟨ha, rfl, rfl⟩

/-- The form $`ds \land dt + \tau` on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, built from a
two-form {lean}`τ` on $`Y_{\varphi}`, is fiberwise nondegenerate exactly when {lean}`τ` restricts to
a nondegenerate form on every fibre $`x \mapsto [t, x]` of the mapping torus. Nothing is asked of
the values of {lean}`τ` on the vector field $`T = \partial_t`. -/
theorem isNondegenerate_wedge_timeForm_add_mpullback_snd_iff
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) :
    (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd τ :
          SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
            (UnitAddCircle × SmoothMappingTorus φ)).IsNondegenerate ↔
      ∀ t : ℝ,
        SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback (mk φ t) (contMDiff_mk φ t) τ) :=
  ⟨isNondegenerate_mpullback_mk_of_isNondegenerate,
    isNondegenerate_of_forall_isNondegenerate_mpullback_mk⟩

/-- The form $`\Omega = ds \land dt + \sigma_v` is fiberwise nondegenerate exactly when {lean}`σ`
is. -/
@[simp]
theorem isNondegenerate_suspensionForm_iff :
    (suspensionForm φ σ hσ).IsNondegenerate ↔ σ.IsNondegenerate := by
  rw [suspensionForm_def, isNondegenerate_wedge_timeForm_add_mpullback_snd_iff]
  simp only [mpullback_mk_fiberForm, forall_const]

/-- The form $`ds \land dt + \tau` on $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}`, built from a
two-form {lean}`τ` on $`Y_{\varphi}`, is closed exactly when {lean}`τ` is. -/
theorem isClosed_wedge_timeForm_add_mpullback_snd_iff
    (τ : SmoothTwoForm (𝓘(ℝ).prod I) (SmoothMappingTorus φ)) :
    (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ)) +
        SmoothForm.mpullback Prod.snd contMDiff_snd τ :
          SmoothTwoForm (𝓘(ℝ).prod (𝓘(ℝ).prod I))
            (UnitAddCircle × SmoothMappingTorus φ)).IsClosed ↔ τ.IsClosed := by
  have hclosed {k : ℕ}
      {β : SmoothForm (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (UnitAddCircle × SmoothMappingTorus φ) ℝ k} :
      β ∈ closedForms _ _ k ↔ β.IsClosed :=
    (mem_closedForms (φ := β)).trans (SmoothForm.isClosed_def β).symm
  -- The wedge `ds ∧ dt` of closed forms is closed.
  have hdsdt : (SmoothForm.wedge
      (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
      (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ))).IsClosed :=
    hclosed.1 (SmoothForm.wedge_mpullback_fst_snd_mem_closedForms (AddCircle.isClosed_timeForm 1)
      (isClosed_timeForm φ))
  refine ⟨fun h ↦ ?_, fun h ↦ hdsdt.add (h.mpullback _ _)⟩
  -- Conversely, `τ` is the pullback of `(ds ∧ dt + τ) - ds ∧ dt` along the section `y ↦ (0, y)`.
  have h' := (h.sub hdsdt).mpullback (fun y ↦ ((0 : UnitAddCircle), y))
    (contMDiff_const.prodMk contMDiff_id)
  have hid : (Prod.snd ∘ fun y : SmoothMappingTorus φ ↦ ((0 : UnitAddCircle), y)) = id := rfl
  rw [add_sub_cancel_left, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp] at h'
  simpa only [hid, SmoothForm.mpullback_id, LinearMap.id_apply] using h'

/-- The form $`\Omega = ds \land dt + \sigma_v` is closed exactly when {lean}`σ` is. -/
@[simp]
theorem isClosed_suspensionForm_iff : (suspensionForm φ σ hσ).IsClosed ↔ σ.IsClosed := by
  rw [suspensionForm_def, isClosed_wedge_timeForm_add_mpullback_snd_iff, isClosed_fiberForm_iff]

/-- The form $`\Omega = ds \land dt + \sigma_v` is symplectic exactly when {lean}`σ` is. In
particular a symplectomorphism {lean}`φ` of a symplectic manifold $`(M, \sigma)` makes
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` a symplectic manifold. -/
@[simp]
theorem isSymplectic_suspensionForm_iff :
    (suspensionForm φ σ hσ).IsSymplectic ↔ σ.IsSymplectic :=
  ⟨fun h ↦ ⟨isClosed_suspensionForm_iff.1 h.isClosed,
      isNondegenerate_suspensionForm_iff.1 h.isNondegenerate⟩,
    fun h ↦ ⟨isClosed_suspensionForm_iff.2 h.isClosed,
      isNondegenerate_suspensionForm_iff.2 h.isNondegenerate⟩⟩

/-- For a smooth map {lean}`g` intertwining {lean}`φ` and {lean}`ψ`, the map
$`(\theta, [t, x]) \mapsto (\theta, [t, g x])` of $`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` to
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\psi}` pulls the form $`\Omega = ds \land dt + \tau_v` back to
the form $`\Omega = ds \land dt + \sigma_v` of $`\sigma = g^* \tau`. -/
theorem mpullback_prodMap_map_suspensionForm {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
    [LocallyCompactSpace N] {ψ : N ≃ₘ⟮J, J⟯ N} {g : M → N} (h : Semiconj g φ ψ)
    (hg : ContMDiff I J ∞ g) {τ : SmoothTwoForm J N}
    (hτ : SmoothForm.mpullback ψ ψ.contMDiff τ = τ) (hgτ : SmoothForm.mpullback g hg τ = σ) :
    SmoothForm.mpullback (Prod.map id (map φ ψ g h))
        (contMDiff_id.prodMap (contMDiff_map φ ψ g h hg)) (suspensionForm ψ τ hτ) =
      suspensionForm φ σ hσ := by
  have hm : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞ (map φ ψ g h) := contMDiff_map φ ψ g h hg
  rw [suspensionForm_def, suspensionForm_def, map_add,
    SmoothForm.mpullback_prodMap_mpullback_snd contMDiff_id hm, mpullback_map_fiberForm h hg hτ hgτ]
  -- The wedge `ds ∧ dt` has degree `1 + 1`, which `rw` does not match with the degree `2` of `Ω`.
  refine congrArg (· + _) ((SmoothForm.mpullback_prodMap_wedge_mpullback_fst_snd (k := 1) (l := 1)
    contMDiff_id hm _ _).trans ?_)
  rw [SmoothForm.mpullback_id, LinearMap.id_apply, mpullback_map_timeForm φ ψ h hg]

/-! ### Orbit tori -/

section OrbitTorus

variable {d : ℕ} {x : M} (h : IsPeriodicPt φ d x) [Fact (0 < (d : ℝ))]

/-- The orbit torus pulls the wedge $`ds \land dt` of the time forms of
$`(\mathbb{R} / \mathbb{Z}) \times Y_{\varphi}` back to $`ds \land dt_d`, the wedge of the time
forms of the circles $`\mathbb{R} / \mathbb{Z}` and $`\mathbb{R} / d\mathbb{Z}`. -/
@[simp]
theorem mpullback_orbitTorus_wedge_timeForm :
    SmoothForm.mpullback (orbitTorus φ h) (contMDiff_orbitTorus h)
        (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
          (SmoothForm.mpullback Prod.snd contMDiff_snd (timeForm φ))) =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (d : ℝ))) := by
  simp only [orbitTorus_eq_prodMap]
  rw [SmoothForm.mpullback_prodMap_wedge_mpullback_fst_snd contMDiff_id (contMDiff_closedOrbit h),
    SmoothForm.mpullback_id, LinearMap.id_apply, mpullback_closedOrbit_timeForm]

/-- The orbit torus pulls the form $`\Omega = ds \land dt + \sigma_v` back to $`ds \land dt_d`, the
wedge of the time forms of the circles $`\mathbb{R} / \mathbb{Z}` and $`\mathbb{R} / d\mathbb{Z}`:
the fiber form $`\sigma_v` vanishes on it. -/
@[simp]
theorem mpullback_orbitTorus_suspensionForm :
    SmoothForm.mpullback (orbitTorus φ h) (contMDiff_orbitTorus h) (suspensionForm φ σ hσ) =
      SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm 1))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (d : ℝ))) := by
  rw [suspensionForm_def, map_add, mpullback_orbitTorus_mpullback_snd_fiberForm h two_ne_zero,
    add_zero]
  exact mpullback_orbitTorus_wedge_timeForm h

end OrbitTorus

end SmoothMappingTorus

end TauCeti
