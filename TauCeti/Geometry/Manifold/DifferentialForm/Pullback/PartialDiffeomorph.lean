/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Forms and partial diffeomorphisms

Let $`\Phi` be a smooth partial diffeomorphism from a manifold $`M` to a normed space $`V`. A form
$`\varphi` on $`M` is read in the coordinates $`\Phi` as its pullback $`(\Phi^{-1})^* \varphi` along
the inverse, a flat form on the open set $`\Phi`'s target. This file records the facts needed to
work with this flat form:

* evaluated at $`\Phi y` on the images under $`d\Phi_y` of tangent vectors at $`y`, it is $`\varphi`
  on them ({forward}`PartialDiffeomorph.mpullbackWithin_symm_apply_mvfderiv`);
* it is continuous on $`\Phi`'s target when $`\varphi` is continuous
  ({forward}`PartialDiffeomorph.continuousOn_mpullback_symm`), and smooth there when $`\varphi` is
  smooth ({forward}`PartialDiffeomorph.contDiffOn_mpullbackWithin_symm`);
* it is closed on $`\Phi`'s target when $`\varphi` is closed
  ({forward}`PartialDiffeomorph.extDeriv_mpullbackWithin_symm_eq_zero`).

For a smooth partial diffeomorphism $`\Phi` between two manifolds, pullback along $`\Phi` commutes
with the exterior derivative on the source of $`\Phi`: if $`\Phi` pulls a smooth form $`\alpha` back
to a smooth form $`\beta` on its source, it pulls $`d\alpha` back to $`d\beta` there
({forward}`PartialDiffeomorph.mpullback_mextDerivₗ_apply`). Conjugating a diffeomorphism $`D` which
pulls a form $`\theta'` back to $`f \theta` by partial diffeomorphisms $`\varphi` and $`\varphi'`
which pull forms $`\alpha` and $`\alpha'` back to $`\theta` and $`\theta'` gives the partial
diffeomorphism $`\varphi' \circ D \circ \varphi^{-1}`, which pulls $`\alpha'` back to
$`(f \circ \varphi^{-1}) \alpha` ({forward}`PartialDiffeomorph.mpullback_symm_trans_trans_apply`).
More simply, if $`\Psi` pulls $`\alpha'` back to $`c \cdot \beta` at $`\varphi x`, then
$`\Psi \circ \varphi` pulls $`\alpha'` back to $`c` times $`\varphi^* \beta` at $`x`
({forward}`PartialDiffeomorph.mpullback_trans_apply_eq_smul`).
-/

public section

open Set TauCeti
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable {E H M V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Read through a partial diffeomorphism {lean}`Φ` into a normed space, the pullback of a form
{lean}`φ` along $`\Phi^{-1}` is {lean}`φ`: evaluated at {lean}`Φ y` on the images under $`d\Phi_y`
of tangent vectors at {lean}`y`, it is {lean}`φ` on them. -/
theorem mpullbackWithin_symm_apply_mvfderiv {n : WithTop ℕ∞}
    (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n) (hn : n ≠ 0) (φ : RoughForm I M F k) {y : M}
    (hy : y ∈ Φ.source) (v : Fin k → TangentSpace I y) :
    mpullbackWithin 𝓘(ℝ, V) I Φ.symm Φ.target φ (Φ y) (fun i ↦ mvfderiv I Φ y (v i)) =
      φ y v := by
  -- The base point `Φ⁻¹ (Φ y)` of the pulled back form is `y`.
  have key : ∀ z, z = y → ∀ w : Fin k → E, φ z w = φ y w := by
    rintro z rfl w
    rfl
  refine (mpullbackWithin_apply (I := 𝓘(ℝ, V)) _ _ _ (Φ y) _).trans ?_
  rw [mfderivWithin_of_isOpen Φ.open_target (Φ.map_source hy)]
  refine (key _ (Φ.left_inv hy) _).trans (congrArg (φ y) (funext fun i ↦ ?_))
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact Φ.mfderiv_symm_apply_mfderiv_apply hn hy (v i)

section Conjugation

variable {X M' X' H' E' HX EX HX' EX' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {K : ModelWithCorners ℝ EX HX}
  [TopologicalSpace X] [ChartedSpace HX X] [NormedAddCommGroup EX'] [NormedSpace ℝ EX']
  [TopologicalSpace HX'] {K' : ModelWithCorners ℝ EX' HX'} [TopologicalSpace X']
  [ChartedSpace HX' X']

/-- *Conjugating a conformal diffeomorphism.* Let $`D : X \to X'` be a diffeomorphism which pulls a
form {lean}`θ'` back to $`f \theta`, and let $`\varphi : X \to M` and $`\varphi' : X' \to M'` be
partial diffeomorphisms with $`\varphi^* \alpha = \theta` and $`\varphi'^* \alpha' = \theta'` on
their sources. Then the partial diffeomorphism $`\varphi' \circ D \circ \varphi^{-1}` pulls
{lean}`α'` back to $`(f \circ \varphi^{-1}) \alpha` on its source. -/
theorem mpullback_symm_trans_trans_apply (φ : PartialDiffeomorph K I X M ∞)
    (φ' : PartialDiffeomorph K' I' X' M' ∞) (D : X ≃ₘ⟮K, K'⟯ X') {α : RoughForm I M F k}
    {α' : RoughForm I' M' F k} {θ : RoughForm K X F k} {θ' : RoughForm K' X' F k} {f : X → ℝ}
    (hφ : ∀ y ∈ φ.source, mpullback K I φ α y = θ y)
    (hφ' : ∀ y ∈ φ'.source, mpullback K' I' φ' α' y = θ' y)
    (hD : ∀ y, mpullback K K' D θ' y = f y • θ y) {x : M}
    (hx : x ∈ (φ.symm.trans (D.toPartialDiffeomorph.trans φ')).source) :
    mpullback I I' (φ.symm.trans (D.toPartialDiffeomorph.trans φ')) α' x =
      f (φ.symm x) • α x := by
  rw [trans_source, trans_source] at hx
  obtain ⟨hxt, -, hDy⟩ := hx
  rw [mem_preimage, Diffeomorph.coe_toPartialDiffeomorph] at hDy
  have hy : φ.symm x ∈ φ.source := φ.map_target hxt
  -- The map `φ' ∘ D` pulls `α'` back to `f θ = f φ^* α` at `φ⁻¹ x`.
  have hG : mpullback K I' (φ' ∘ D) α' (φ.symm x) =
      f (φ.symm x) • mpullback K I φ α (φ.symm x) := by
    rw [mpullback_comp_at (D.mdifferentiable (by simp) _) (φ'.mdifferentiableAt (by simp) hDy),
      hφ _ hy, ← hD]
    ext w
    rw [mpullback_apply, hφ' _ hDy, mpullback_apply]
  -- Near `x`, `φ ∘ φ⁻¹` is the identity, so `φ⁻¹` pulls `φ^* α` back to `α` at `x`.
  have hα : mpullback I K φ.symm (mpullback K I φ α) x = α x := by
    rw [← mpullback_comp_at (φ.symm.mdifferentiableAt (by simp) hxt)
        (φ.mdifferentiableAt (by simp) hy),
      Filter.EventuallyEq.mpullback_eq (f := ⇑φ ∘ ⇑φ.symm) (g := _root_.id)
        (Filter.eventually_of_mem (φ.open_target.mem_nhds hxt) fun _ hz ↦ by
          rw [Function.comp_apply, id_eq]
          exact φ.right_inv hz),
      mpullback_id]
  rw [coe_trans, coe_trans, Diffeomorph.coe_toPartialDiffeomorph,
    mpullback_comp_at (φ.symm.mdifferentiableAt (by simp) hxt)
      ((φ'.mdifferentiableAt (by simp) hDy).comp _ (D.mdifferentiable (by simp) _))]
  ext v
  rw [mpullback_apply, hG, _root_.smul_apply, ← hα,
    _root_.smul_apply]
  simp only [mpullback_apply]

/-- *Pulling back along a composite with a conformal factor.* If a partial diffeomorphism {lean}`Ψ`
pulls {lean}`α'` back to $`c \cdot \beta` at {lean}`φ x`, then {lean}`φ.trans Ψ` pulls {lean}`α'`
back at {lean}`x` to {lean}`c` times the pullback of {lean}`β` along {lean}`φ`, for every point
{lean}`x` of its source. The partial diffeomorphisms need only be $`C^n` for some $`n \ne 0`. -/
theorem mpullback_trans_apply_eq_smul {n : WithTop ℕ∞} (φ : PartialDiffeomorph K I X M n)
    (Ψ : PartialDiffeomorph I I' M M' n) (hn : n ≠ 0) {x : X} (hx : x ∈ (φ.trans Ψ).source)
    {α' : RoughForm I' M' F k} {β : RoughForm I M F k} {c : ℝ}
    (h : mpullback I I' Ψ α' (φ x) = c • β (φ x)) :
    mpullback K I' (φ.trans Ψ) α' x = c • mpullback K I φ β x := by
  rw [trans_source] at hx
  rw [coe_trans, mpullback_comp_at (φ.mdifferentiableAt hn hx.1) (Ψ.mdifferentiableAt hn hx.2)]
  ext v
  simp [mpullback_apply, h]

end Conjugation

variable [IsManifold I 1 M]

/-- Read through a smooth partial diffeomorphism {lean}`Φ` into a normed space, a smooth form is
smooth: its pullback along $`\Phi^{-1}` is smooth on {lean}`Φ.target`. -/
theorem contDiffOn_mpullbackWithin_symm (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (φ : SmoothForm I M F k) :
    ContDiffOn ℝ (E := V) (F := V [⋀^Fin k]→L[ℝ] F) ∞
      (mpullbackWithin 𝓘(ℝ, V) I Φ.symm Φ.target φ.val) Φ.target := fun p hp ↦
  RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (ContMDiffOn.mpullbackWithin_form (φ.contMDiff.contMDiffOn (s := univ))
      Φ.contMDiffOn_invFun (by simp) (mapsTo_univ _ _) Φ.open_target.uniqueMDiffOn p hp)

/-- Read through a smooth partial diffeomorphism {lean}`Φ` into a normed space, a continuous form is
continuous: its pullback along $`\Phi^{-1}` is continuous on {lean}`Φ.target`. -/
theorem continuousOn_mpullback_symm (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {φ : RoughForm I M F k} (hφ : IsSmoothForm I 0 φ) :
    ContinuousOn (X := V) (Y := V [⋀^Fin k]→L[ℝ] F) (mpullback 𝓘(ℝ, V) I Φ.symm φ)
      Φ.target := fun p hp ↦
  (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (n := 0)
    ((hφ.contMDiff (Φ.symm p)).mpullback_form
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hp)) (by simp)).contMDiffWithinAt
    ).continuousWithinAt

/-- Read through a smooth partial diffeomorphism {lean}`Φ` into a normed space, a closed form is
closed: the exterior derivative of its pullback along $`\Phi^{-1}` vanishes on {lean}`Φ.target`. -/
theorem extDeriv_mpullbackWithin_symm_eq_zero [IsManifold I 2 M]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {φ : SmoothForm I M F k} (hφ : φ.IsClosed) {p : V} (hp : p ∈ Φ.target) :
    extDeriv (mpullbackWithin 𝓘(ℝ, V) I Φ.symm Φ.target φ.val) p = 0 := by
  refine (extDerivWithin_of_isOpen Φ.open_target hp).symm.trans
    ((extDerivWithin_mpullbackWithin ((Φ.contMDiffOn_invFun p hp).of_le (by simp))
      Φ.open_target.uniqueDiffOn (subset_closure (by rwa [Φ.open_target.interior_eq])) hp
      ((φ.contMDiff _).mdifferentiableAt (by simp))).trans ?_)
  rw [(SmoothForm.isClosed_def φ).1 hφ, map_zero, Pi.zero_apply]
  -- The two zeros are alternating maps on `TangentSpace 𝓘(ℝ, V) p` and on `V`, which Mathlib
  -- identifies definitionally.
  rfl

section Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]

/-- *Exterior derivatives of forms related by {lean}`Φ` are related by {lean}`Φ`.* If {lean}`Φ`
pulls a smooth form {lean}`α` on {lean}`M` back to the smooth form {lean}`β` on its source, then it
pulls $`d\alpha` back to $`d\beta` there: the source is open, and pullback commutes with the
exterior derivative. -/
theorem mpullback_mextDerivₗ_apply (Φ : PartialDiffeomorph I I N M ∞) {α : SmoothForm I M F k}
    {β : SmoothForm I N F k} (hαβ : ∀ y ∈ Φ.source, mpullback I I Φ α.val y = β.val y)
    {y : N} (hy : y ∈ Φ.source) :
    mpullback I I Φ (mextDerivₗ I k α).val y = (mextDerivₗ I k β).val y := by
  rw [mextDerivₗ_apply, mextDerivₗ_apply,
    mpullback_mextDeriv_at ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hy)).of_le
      (by simp)) ((α.contMDiff (Φ y)).of_le (by simp))]
  exact mextDeriv_congr_of_eventuallyEq
    (Filter.eventually_of_mem (Φ.open_source.mem_nhds hy) hαβ)

end Manifold

end PartialDiffeomorph
