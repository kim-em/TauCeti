/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Descent
public import TauCeti.Geometry.Symplectic.Manifold.Plane
import TauCeti.Geometry.Manifold.Submersion.Split
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: basic and non-basic two-forms along $`(x, y, z) \mapsto (x, y)`

Let $`p : \mathbb{R}^3 \to \mathbb{R}^2`, $`(x, y, z) \mapsto (x, y)`, written here as the first
projection $`(\mathbb{R} \times \mathbb{R}) \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}`
({forward}`TauCeti.Examples.FormDescent.proj`). It is a surjective smooth submersion
({forward (full := TauCeti.Examples.FormDescent.isSubmersion_proj)}`isSubmersion_proj`), and the
kernel of its derivative at every point is the line $`\mathbb{R} \partial_z`
({forward (full := TauCeti.Examples.FormDescent.mem_ker_mfderiv_proj_iff)}`mem_ker_mfderiv_proj_iff`).
Two two-forms on $`\mathbb{R}^3` test the generic descent of forms along $`p`
({name}`TauCeti.RoughForm.IsBasic`, {name}`TauCeti.SmoothForm.descendedForm`).

* *$`dx \land dy` descends.* The form $`dx \land dy` on $`\mathbb{R}^3`
  ({forward (full := TauCeti.Examples.FormDescent.dxWedgeDy)}`dxWedgeDy`), the pullback along $`p`
  of the area form $`dx \land dy` of the plane, is basic for $`p`
  ({forward (full := TauCeti.Examples.FormDescent.isBasic_dxWedgeDy)}`isBasic_dxWedgeDy`). Its
  kernel at every point is $`\ker dp = \mathbb{R} \partial_z`
  ({forward (full := TauCeti.Examples.FormDescent.ker_bilinFormAt_dxWedgeDy)}`ker_bilinFormAt_dxWedgeDy`),
  it descends to the area form of the plane
  ({forward (full := TauCeti.Examples.FormDescent.descendedForm_dxWedgeDy)}`descendedForm_dxWedgeDy`),
  and the descended form is symplectic
  ({forward (full := TauCeti.Examples.FormDescent.isSymplectic_descendedForm_dxWedgeDy)}`isSymplectic_descendedForm_dxWedgeDy`).
* *$`z dx \land dy` does not.* The form $`z dx \land dy`
  ({forward (full := TauCeti.Examples.FormDescent.zDxWedgeDy)}`zDxWedgeDy`) also has every vertical
  vector, in particular $`\partial_z`, in its kernel at every point
  ({forward (full := TauCeti.Examples.FormDescent.ker_mfderiv_proj_le_ker_bilinFormAt_zDxWedgeDy)}`ker_mfderiv_proj_le_ker_bilinFormAt_zDxWedgeDy`).
  Yet its values at $`(x, y, 0)` and $`(x, y, 1)` on the same pair of vectors differ
  ({forward (full := TauCeti.Examples.FormDescent.eval₂_zDxWedgeDy_mk_zero_ne_eval₂_mk_one)}`eval₂_zDxWedgeDy_mk_zero_ne_eval₂_mk_one`),
  so it is not basic
  ({forward (full := TauCeti.Examples.FormDescent.not_isBasic_zDxWedgeDy)}`not_isBasic_zDxWedgeDy`)
  and is the pullback of no form on $`\mathbb{R}^2`
  ({forward (full := TauCeti.Examples.FormDescent.not_exists_mpullback_eq_zDxWedgeDy)}`not_exists_mpullback_eq_zDxWedgeDy`).
  A definition of basic forms asking only that the vertical vectors lie in the kernel would accept
  it. It is not closed
  ({forward (full := TauCeti.Examples.FormDescent.not_isClosed_zDxWedgeDy)}`not_isClosed_zDxWedgeDy`):
  the fibres of $`p` are lines, so a closed form with vertical null directions would be basic
  ({name}`TauCeti.SmoothForm.IsClosed.isBasic`).

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 14 (pullbacks of differential forms).
* Ana Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (descent of the restricted form in symplectic reduction).
-/

public section

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace TauCeti.Examples.FormDescent

/-- The projection $`p : \mathbb{R}^3 \to \mathbb{R}^2`, $`(x, y, z) \mapsto (x, y)`, with
$`\mathbb{R}^3` written as $`(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}`. -/
abbrev proj : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ

/-- The projection $`(x, y, z) \mapsto (x, y)` is a smooth submersion. -/
theorem isSubmersion_proj : IsSubmersion 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ proj :=
  ContinuousLinearMap.isSubmersion_of_surjective Prod.fst_surjective (by simp)

/-- *The vertical vectors of $`p` are the multiples of $`\partial_z`*: the kernel of the derivative
of $`p` at every point is the line $`\mathbb{R} \partial_z`. -/
theorem mem_ker_mfderiv_proj_iff (x : (ℝ × ℝ) × ℝ) (v : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) x) :
    v ∈ (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) proj x).ker ↔ ∃ c : ℝ, v = ((0, 0), c) := by
  rw [LinearMap.mem_ker, proj.mfderiv_eq, ContinuousLinearMap.coe_fst']
  exact ⟨fun hv ↦ ⟨v.2, Prod.ext hv rfl⟩, by rintro ⟨c, rfl⟩; rfl⟩

/-! ### The form $`dx \land dy` on $`\mathbb{R}^3` -/

/-- The two-form $`dx \land dy` on $`\mathbb{R}^3`: the pullback along $`p` of the area form of the
plane. -/
def dxWedgeDy : SmoothTwoForm 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) :=
  SmoothForm.mpullback proj isSubmersion_proj.contMDiff (stdSymplecticForm (V := ℝ)).constSmooth

/-- The form $`dx \land dy` evaluates as $`(v, w) \mapsto v_x w_y - v_y w_x`. -/
theorem eval₂_dxWedgeDy (x : (ℝ × ℝ) × ℝ) (v w : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) x) :
    dxWedgeDy.eval₂ x v w = v.1.1 * w.1.2 - v.1.2 * w.1.1 := by
  rw [dxWedgeDy, SmoothForm.eval₂_mpullback, proj.mfderiv_eq,
    eval₂_constSmooth_stdSymplecticForm]
  -- `ContinuousLinearMap.coe_fst'` does not fire here: `proj` is applied as a map of tangent
  -- spaces, which are `(ℝ × ℝ) × ℝ` and `ℝ × ℝ` only by definition of `TangentSpace`.
  rfl

/-- *$`dx \land dy` is basic for $`p`*, being a pullback along it. -/
theorem isBasic_dxWedgeDy :
    RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, ℝ × ℝ) proj dxWedgeDy.val := by
  rw [dxWedgeDy, SmoothForm.coe_mpullback]
  exact RoughForm.isBasic_mpullback _

/-- *$`dx \land dy` descends to the area form of the plane.* -/
theorem descendedForm_dxWedgeDy :
    SmoothForm.descendedForm isSubmersion_proj Prod.fst_surjective dxWedgeDy isBasic_dxWedgeDy =
      (stdSymplecticForm (V := ℝ)).constSmooth :=
  (SmoothForm.eq_descendedForm_iff.mpr rfl).symm

/-- *The descent of $`dx \land dy` is symplectic.* -/
theorem isSymplectic_descendedForm_dxWedgeDy :
    SmoothTwoForm.IsSymplectic (SmoothForm.descendedForm isSubmersion_proj Prod.fst_surjective
      dxWedgeDy isBasic_dxWedgeDy) := by
  rw [descendedForm_dxWedgeDy]
  exact SymplecticForm.isSymplectic_constSmooth _

/-- *The kernel of $`dx \land dy` is the vertical line $`\mathbb{R} \partial_z = \ker dp`*, at every
point. -/
theorem ker_bilinFormAt_dxWedgeDy (x : (ℝ × ℝ) × ℝ) :
    LinearMap.ker (dxWedgeDy.bilinFormAt x) =
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) proj x).ker :=
  (SmoothTwoForm.isNondegenerate_descendedForm_iff (hf := isSubmersion_proj)
    (hsurj := Prod.fst_surjective) (hσ := isBasic_dxWedgeDy)).mp
    isSymplectic_descendedForm_dxWedgeDy.isNondegenerate x

/-! ### The form $`z dx \land dy` on $`\mathbb{R}^3` -/

/-- The height function $`(x, y, z) \mapsto z` on $`\mathbb{R}^3`. -/
def height : C^∞⟮𝓘(ℝ, (ℝ × ℝ) × ℝ), (ℝ × ℝ) × ℝ; ℝ⟯ :=
  ⟨fun x ↦ x.2, (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).contMDiff⟩

/-- The height function evaluates as $`(x, y, z) \mapsto z`. -/
@[simp]
theorem height_apply (x : (ℝ × ℝ) × ℝ) : height x = x.2 :=
  (rfl)

/-- The two-form $`z dx \land dy` on $`\mathbb{R}^3`. -/
def zDxWedgeDy : SmoothTwoForm 𝓘(ℝ, (ℝ × ℝ) × ℝ) ((ℝ × ℝ) × ℝ) :=
  SmoothForm.funSMulₗ height dxWedgeDy

/-- The form $`z dx \land dy` evaluates as $`(v, w) \mapsto z (v_x w_y - v_y w_x)` at $`(x, y, z)`.
-/
theorem eval₂_zDxWedgeDy (x : (ℝ × ℝ) × ℝ) (v w : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × ℝ) x) :
    zDxWedgeDy.eval₂ x v w = x.2 * (v.1.1 * w.1.2 - v.1.2 * w.1.1) := by
  rw [SmoothBundleForm.eval₂_apply, zDxWedgeDy, SmoothForm.coe_funSMulₗ]
  simp only [smul_apply, smul_eq_mul]
  rw [← SmoothBundleForm.eval₂_apply, eval₂_dxWedgeDy, height_apply]

/-- *Every vertical vector, in particular $`\partial_z`, lies in the kernel of $`z dx \land dy`*, at
every point. -/
theorem ker_mfderiv_proj_le_ker_bilinFormAt_zDxWedgeDy (x : (ℝ × ℝ) × ℝ) :
    (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ) proj x).ker ≤
      LinearMap.ker (zDxWedgeDy.bilinFormAt x) := by
  rw [← ker_bilinFormAt_dxWedgeDy]
  intro v hv
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun w ↦ ?_)
  have hvw : dxWedgeDy.eval₂ x v w = 0 := by
    rw [← SmoothForm.bilinFormAt_apply, LinearMap.mem_ker.mp hv, LinearMap.zero_apply]
  rw [eval₂_dxWedgeDy] at hvw
  rw [LinearMap.zero_apply, SmoothForm.bilinFormAt_apply, eval₂_zDxWedgeDy, hvw, mul_zero]

/-- *The values of $`z dx \land dy` at $`(x, y, 0)` and $`(x, y, 1)` differ* on the pair
$`\partial_x, \partial_y`, whose images under the derivative of $`p` agree. -/
theorem eval₂_zDxWedgeDy_mk_zero_ne_eval₂_mk_one (b : ℝ × ℝ) :
    zDxWedgeDy.eval₂ (b, (0 : ℝ)) ((1, 0), 0) ((0, 1), 0) ≠
      zDxWedgeDy.eval₂ (b, (1 : ℝ)) ((1, 0), 0) ((0, 1), 0) := by
  have h₀ := eval₂_zDxWedgeDy (b, (0 : ℝ)) ((1, 0), 0) ((0, 1), 0)
  have h₁ := eval₂_zDxWedgeDy (b, (1 : ℝ)) ((1, 0), 0) ((0, 1), 0)
  rw [h₀, h₁]
  norm_num

/-- *$`z dx \land dy` is not basic for $`p`*, although its kernel contains every vertical vector. -/
theorem not_isBasic_zDxWedgeDy :
    ¬ RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, ℝ × ℝ) proj zDxWedgeDy.val := by
  intro h
  -- At `(0, 0, 0)` and `(0, 0, 1)`, the pair `∂_x, ∂_y` has the same images under `dp`.
  refine eval₂_zDxWedgeDy_mk_zero_ne_eval₂_mk_one 0 <| (SmoothBundleForm.eval₂_apply _ _ _ _).trans
    ((RoughForm.isBasic_iff.mp h (x := ((0, 0), 0)) (y := ((0, 0), 1)) rfl _ _ fun i ↦ ?_).trans
      (SmoothBundleForm.eval₂_apply _ _ _ _).symm)
  rw [proj.mfderiv_eq, proj.mfderiv_eq]
  exact (tangentSpaceCast_self _).symm

/-- *$`z dx \land dy` descends to no form on $`\mathbb{R}^2`*: it is the pullback along $`p` of no
smooth two-form. -/
theorem not_exists_mpullback_eq_zDxWedgeDy :
    ¬ ∃ β : SmoothTwoForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      SmoothForm.mpullback proj isSubmersion_proj.contMDiff β = zDxWedgeDy := by
  rw [isSubmersion_proj.exists_smoothForm_mpullback_eq_iff Prod.fst_surjective]
  exact not_isBasic_zDxWedgeDy

/-- *$`z dx \land dy` is not closed.* Along $`p`, whose fibres are lines, a closed two-form whose
kernel contains the vertical vectors is basic ({name}`TauCeti.SmoothForm.IsClosed.isBasic`);
$`z dx \land dy` has such kernels but is not basic. -/
theorem not_isClosed_zDxWedgeDy : ¬ zDxWedgeDy.IsClosed := by
  intro h
  refine not_isBasic_zDxWedgeDy (SmoothForm.IsClosed.isBasic (k := 1) h isSubmersion_proj
    (fun b ↦ ?_) fun x v _ hj ↦
      SmoothTwoForm.apply_eq_zero_of_ker_mfderiv_le
        (ker_mfderiv_proj_le_ker_bilinFormAt_zDxWedgeDy x) v hj)
  rw [ContinuousLinearMap.coe_fst', ← Set.prod_univ]
  exact isPreconnected_singleton.prod isPreconnected_univ

end TauCeti.Examples.FormDescent
