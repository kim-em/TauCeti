/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Diffeomorphism.Sphere
public import TauCeti.Geometry.Diffeomorphism.Sphere.LocalIsotopy
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Analysis.Normed.MulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending a diffeotopy of the unit sphere radially over the ball

Let $`\Phi` be a $`C^k` diffeotopy of the unit sphere $`S^n` of a real inner product space $`E` of
dimension $`n + 1`, with $`k \le \infty`. Running $`\Phi` along the radius gives a diffeomorphism of
$`E`: the sphere of radius $`r` is moved by the time slice of $`\Phi` at time $`\tau r`, where
$`\tau` is the collared smooth transition {name}`TauCeti.collaredSmoothTransitionUnit`, equal to
$`0` for $`r \le 1 / 4` and to $`1` for $`r \ge 3 / 4`. In formulas,
{forward_lean (ns := TauCeti.Diffeotopy)}`radialExtension Φ` is

$`r \cdot u \mapsto r \cdot \Phi(\tau(r), u)` for $`r \ge 0` and $`u` on the unit sphere,

the cone over the time slice at time $`\tau \|x\|` evaluated at $`x` ({name}`TauCeti.sphereCone`).
Since $`\Phi` starts at the identity, the extension is the identity on the closed ball of radius
$`1 / 4`, which is what makes it smooth at the origin; away from the origin it is smooth as a
composite of the polar coordinates with the motion of $`\Phi`. Its inverse is the radial extension
of the inverse diffeotopy $`\Phi^{-1}`. It preserves norms, so it maps every closed ball about the
origin onto itself, and on the unit sphere it is the final diffeomorphism $`\Phi_1`.

So a diffeomorphism of $`S^n` which is diffeotopic to the restriction of a linear isometry extends
to a norm-preserving diffeomorphism of $`E`
({forward}`TauCeti.Diffeotopy.exists_diffeomorph_norm_eq_final_mul_unitSphereDiffeomorph`), and
hence to a diffeomorphism of the closed unit ball $`D^{n+1}` as a manifold with boundary
({forward}`TauCeti.Diffeotopy.exists_diffeomorph_closedBall_final_mul_unitSphereDiffeomorph`). This
is Cerf's derivation of $`\Gamma_4 = 0` from his theorem $`\pi_0 \operatorname{Diff}^+(S^3) = 0`
({name (scope := "TauCeti.Geometry.Diffeomorphism.Cerf")}`TauCeti.CerfTheorem`): every
diffeomorphism of $`S^3` is isotopic to an orthogonal one, and the isotopy, run along the radius,
extends it over the four-ball. A path in the weak Whitney topology is replaced by a diffeotopy
through {name}`TauCeti.joined_iff_exists_diffeotopy_mul_final_eq`, so for $`1 \le k \le \infty`
every $`C^k` diffeomorphism of $`S^n` joined to a linear isometry extends to a $`C^k` diffeomorphism
of the ball ({forward}`TauCeti.exists_diffeomorph_closedBall_of_joined_unitSphereDiffeomorph`).

## Main definitions

* {forward}`TauCeti.Diffeotopy.radialExtension`: the diffeomorphism
  $`r \cdot u \mapsto r \cdot \Phi(\tau(r), u)` of $`E`.

## Main results

* {forward}`TauCeti.Diffeotopy.radialExtension_smul_coe`: the defining formula on rays.
* {forward}`TauCeti.Diffeotopy.norm_radialExtension`: the radial extension preserves norms.
* {forward}`TauCeti.Diffeotopy.radialExtension_coe_sphere`: on the unit sphere it is the final
  diffeomorphism of $`\Phi`.
* {forward}`TauCeti.Diffeotopy.radialExtension_of_norm_le`: it is the identity near the origin.
* {forward}`TauCeti.Diffeotopy.radialExtension_symm`: its inverse is the radial extension of
  $`\Phi^{-1}`.
* {forward}`TauCeti.Diffeotopy.image_radialExtension_closedBall`: it maps each closed ball about the
  origin onto itself.
* {forward}`TauCeti.Diffeotopy.exists_diffeomorph_norm_eq_final_mul_unitSphereDiffeomorph`: a
  diffeomorphism of the sphere diffeotopic to a linear isometry extends to a norm-preserving
  diffeomorphism of $`E`.
* {forward}`TauCeti.Diffeotopy.exists_diffeomorph_closedBall_final_mul_unitSphereDiffeomorph`: such
  a diffeomorphism is the boundary restriction of a diffeomorphism of the closed unit ball.
* {forward}`TauCeti.exists_diffeomorph_closedBall_of_joined_unitSphereDiffeomorph`: for
  $`1 \le k \le \infty`, a $`C^k` diffeomorphism of the sphere joined to a linear isometry in the
  weak Whitney topology is the boundary restriction of a $`C^k` diffeomorphism of the closed unit
  ball.

## References

* J. Cerf, _Sur les difféomorphismes de la sphère de dimension trois (Γ₄ = 0)_, Lecture Notes in
  Mathematics 53, Springer (1968), Corollaire 1.
-/

public section

noncomputable section

open Metric Module Set
open scoped Manifold ContDiff unitInterval

namespace TauCeti

namespace Diffeotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {k : ℕ∞ω}

/-! ### The radial extension of a family of maps of the sphere -/

/-- The radial extension of a time-dependent family {lean}`g` of maps of the unit sphere: the cone
over the slice of {lean}`g` at time $`\tau \|x\|`, evaluated at {lean}`x`. -/
private def radialFun (g : I × sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) : E :=
  sphereCone (fun u ↦ (g (collaredSmoothTransitionUnit ‖x‖, u) : E)) x

/-- The radial extension of a family of maps into the unit sphere preserves norms. -/
private theorem norm_radialFun (g : I × sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) :
    ‖radialFun g x‖ = ‖x‖ :=
  norm_sphereCone (fun _ ↦ norm_eq_of_mem_sphere _) x

/-- Radial extension turns the timewise composite of two families into the composite of their
radial extensions. -/
private theorem radialFun_radialFun (g h : I × sphere (0 : E) 1 → sphere (0 : E) 1) (x : E) :
    radialFun h (radialFun g x) = radialFun (fun p ↦ h (p.1, g p)) x := by
  unfold radialFun
  rw [norm_sphereCone fun _ ↦ norm_eq_of_mem_sphere _]
  exact sphereCone_sphereCone _ _ x

/-- If {lean}`h` undoes {lean}`g` at every time, the radial extension of {lean}`h` undoes that of
{lean}`g`. -/
private theorem radialFun_radialFun_of_leftInverse {g h : I × sphere (0 : E) 1 → sphere (0 : E) 1}
    (hgh : ∀ t u, h (t, g (t, u)) = u) (x : E) : radialFun h (radialFun g x) = x := by
  rw [radialFun_radialFun, radialFun]
  simp only [hgh]
  rw [sphereCone_subtypeVal, id_eq]

/-- If {lean}`g` starts at the identity, its radial extension is the identity on the closed ball of
radius $`1 / 4`. -/
private theorem radialFun_of_norm_le {g : I × sphere (0 : E) 1 → sphere (0 : E) 1}
    (hg : ∀ u, g (0, u) = u) {x : E} (hx : ‖x‖ ≤ 1 / 4) : radialFun g x = x := by
  rw [radialFun, collaredSmoothTransitionUnit_eq_zero_of_le hx]
  simp only [hg]
  rw [sphereCone_subtypeVal, id_eq]

/-- Away from the origin, the radial extension of a $`C^k` family is $`C^k`: on the punctured space
it is $`x \mapsto \|x\| \cdot g (\tau \|x\|, x / \|x\|)`, a composite of $`C^k` maps. -/
private theorem contDiffAt_radialFun_of_ne_zero {g : I × sphere (0 : E) 1 → sphere (0 : E) 1}
    (hg : ContMDiff ((𝓡∂ 1).prod (𝓡 n)) (𝓡 n) k g) (hk : k ≤ ∞) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ k (radialFun g) x := by
  have hnorm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) k
      fun y : puncturedSpace E ↦ ‖(y : E)‖ := fun y ↦
    (contDiffAt_norm ℝ (mem_puncturedSpace.mp y.property)).contMDiffAt.comp y
      contMDiff_subtypeVal.contMDiffAt
  have hdir := contMDiff_normalize_sphere (E := E) (n := n) (m := k)
  have hmotion : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) k
      fun y : puncturedSpace E ↦
        ‖(y : E)‖ • (g (collaredSmoothTransitionUnit ‖(y : E)‖,
        ⟨NormedSpace.normalize (y : E), mem_sphere_zero_iff_norm.2
          (NormedSpace.norm_normalize_eq_one_iff.2 (mem_puncturedSpace.mp y.property))⟩) : E) :=
    hnorm.smul (contMDiff_coe_sphere.comp
      (hg.comp (((contMDiff_collaredSmoothTransitionUnit hk).comp hnorm).prodMk hdir)))
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) k
      (fun y : puncturedSpace E ↦ radialFun g y)
      ⟨x, mem_puncturedSpace.mpr hx⟩ := by
    refine (hmotion _).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
    dsimp only
    rw [radialFun, sphereCone_eq_norm_smul_sphereExtend,
      sphereExtend_of_ne_zero _ (mem_puncturedSpace.mp y.property)]
  exact contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 hcomp)

/-- The radial extension of a $`C^k` family starting at the identity is $`C^k`, for $`k \le \infty`.
Near the origin it is the identity. -/
private theorem contDiff_radialFun {g : I × sphere (0 : E) 1 → sphere (0 : E) 1}
    (hg : ContMDiff ((𝓡∂ 1).prod (𝓡 n)) (𝓡 n) k g) (hg₀ : ∀ u, g (0, u) = u) (hk : k ≤ ∞) :
    ContDiff ℝ k (radialFun g) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
    exact radialFun_of_norm_le hg₀ (mem_ball_zero_iff.1 hy).le
  · exact contDiffAt_radialFun_of_ne_zero hg hk hx

/-! ### The radial extension of a diffeotopy -/

/-- The *radial extension* of a $`C^k` diffeotopy {lean}`Φ` of the unit sphere, $`k \le \infty`: the
$`C^k` diffeomorphism of {lean}`E` which moves the sphere of radius $`r` by the time slice of
{lean}`Φ` at time $`\tau r`,

$`r \cdot u \mapsto r \cdot \Phi(\tau(r), u)`,

where {forward_lean}`τ = TauCeti.collaredSmoothTransitionUnit` is $`0` up to radius $`1 / 4` and
$`1` from radius $`3 / 4` on. It preserves norms, is the identity near the origin, and is
{lean}`Φ.final` on the unit sphere. Its inverse is the radial extension of {lean}`Φ.symm`. -/
def radialExtension (Φ : Diffeotopy (𝓡 n) k (sphere (0 : E) 1)) (hk : k ≤ ∞) :
    E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun := radialFun Φ
  invFun := radialFun Φ.symm
  left_inv := radialFun_radialFun_of_leftInverse Φ.symm_apply_mk_apply
  right_inv := radialFun_radialFun_of_leftInverse Φ.apply_mk_symm_apply
  contMDiff_toFun := (contDiff_radialFun Φ.contMDiff Φ.apply_zero hk).contMDiff
  contMDiff_invFun := (contDiff_radialFun Φ.symm.contMDiff Φ.symm.apply_zero hk).contMDiff

variable (Φ : Diffeotopy (𝓡 n) k (sphere (0 : E) 1)) (hk : k ≤ ∞)

/-- The radial extension at {lean}`x` is the cone over the time slice of {lean}`Φ` at time
$`\tau \|x\|`. -/
theorem radialExtension_apply (x : E) :
    Φ.radialExtension hk x =
      sphereCone (fun u ↦ (Φ (collaredSmoothTransitionUnit ‖x‖, u) : E)) x :=
  (rfl)

/-- On the ray through a unit vector {lean}`u`, the radial extension is
$`r \cdot u \mapsto r \cdot \Phi(\tau(r), u)`. -/
theorem radialExtension_smul_coe {r : ℝ} (hr : 0 ≤ r) (u : sphere (0 : E) 1) :
    Φ.radialExtension hk (r • (u : E)) = r • (Φ (collaredSmoothTransitionUnit r, u) : E) := by
  rw [radialExtension_apply, sphereCone_smul_coe hr, norm_smul_of_mem_sphere hr u]

/-- The inverse of the radial extension of {lean}`Φ` is the radial extension of the inverse
diffeotopy. -/
@[simp]
theorem radialExtension_symm : (Φ.radialExtension hk).symm = Φ.symm.radialExtension hk :=
  _root_.Diffeomorph.ext fun _ ↦ rfl

/-- The radial extension of the constant diffeotopy is the identity. -/
@[simp]
theorem radialExtension_refl :
    (Diffeotopy.refl (𝓡 n) k (sphere (0 : E) 1)).radialExtension hk =
      _root_.Diffeomorph.refl 𝓘(ℝ, E) E k :=
  _root_.Diffeomorph.ext fun x ↦ by
    rw [radialExtension_apply]
    simp only [refl_apply]
    rw [sphereCone_subtypeVal]
    rfl

/-- The radial extension of a composite diffeotopy is the composite of the radial extensions. -/
@[simp]
theorem radialExtension_trans (Ψ : Diffeotopy (𝓡 n) k (sphere (0 : E) 1)) :
    (Φ.trans Ψ).radialExtension hk = (Φ.radialExtension hk).trans (Ψ.radialExtension hk) :=
  _root_.Diffeomorph.ext fun x ↦ by
    rw [_root_.Diffeomorph.coe_trans, Function.comp_apply]
    refine ((radialFun_radialFun (g := ⇑Φ) Ψ x).trans ?_).symm
    simp only [radialFun, radialExtension_apply, trans_apply]

/-- The radial extension preserves norms. -/
@[simp]
theorem norm_radialExtension (x : E) : ‖Φ.radialExtension hk x‖ = ‖x‖ :=
  norm_radialFun Φ x

/-- The radial extension is the identity on the closed ball of radius $`1 / 4`. -/
theorem radialExtension_of_norm_le {x : E} (hx : ‖x‖ ≤ 1 / 4) : Φ.radialExtension hk x = x :=
  radialFun_of_norm_le (g := ⇑Φ) Φ.apply_zero hx

/-- The radial extension fixes the origin. -/
@[simp]
theorem radialExtension_zero : Φ.radialExtension hk 0 = 0 :=
  sphereCone_zero _

/-- From radius $`3 / 4` on, the radial extension is the cone over the final diffeomorphism. -/
theorem radialExtension_smul_coe_of_ge {r : ℝ} (hr : 3 / 4 ≤ r) (u : sphere (0 : E) 1) :
    Φ.radialExtension hk (r • (u : E)) = r • (Φ.final u : E) := by
  rw [radialExtension_smul_coe Φ hk (by linarith), collaredSmoothTransitionUnit_eq_one_of_ge hr,
    final_apply]

/-- On the unit sphere, the radial extension of {lean}`Φ` is the final diffeomorphism of {lean}`Φ`.
-/
@[simp]
theorem radialExtension_coe_sphere (u : sphere (0 : E) 1) :
    Φ.radialExtension hk u = Φ.final u := by
  simpa using Φ.radialExtension_smul_coe_of_ge hk (by norm_num : (3 / 4 : ℝ) ≤ 1) u

/-- The radial extension maps each closed ball about the origin onto itself. -/
@[simp]
theorem image_radialExtension_closedBall (r : ℝ) :
    Φ.radialExtension hk '' closedBall 0 r = closedBall 0 r := by
  rw [_root_.Diffeomorph.image_eq_preimage_symm]
  ext y
  simp only [mem_preimage, mem_closedBall_zero_iff, radialExtension_symm, norm_radialExtension]

/-- *Extension over the ball.* If a diffeomorphism of the unit sphere is a linear isometry followed
by the final diffeomorphism of a $`C^k` diffeotopy, $`k \le \infty`, it extends to a norm-preserving
$`C^k` diffeomorphism of {lean}`E`; in particular it extends to a diffeomorphism of the closed unit
ball. The extension is the linear isometry followed by the radial extension of the diffeotopy. -/
theorem exists_diffeomorph_norm_eq_final_mul_unitSphereDiffeomorph (hk : k ≤ ∞)
    (e : E ≃ₗᵢ[ℝ] E) :
    ∃ F : E ≃ₘ^k⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ x, ‖F x‖ = ‖x‖) ∧
      ∀ u : sphere (0 : E) 1,
        F u = ((Φ.final * e.unitSphereDiffeomorph k : Diff (𝓡 n) (sphere (0 : E) 1) k) u : E) := by
  refine ⟨(e.toContinuousLinearEquiv.toContDiffDiffeomorph k).trans (Φ.radialExtension hk),
    fun x ↦ ?_, fun u ↦ ?_⟩
  · rw [_root_.Diffeomorph.coe_trans, Function.comp_apply, norm_radialExtension,
      ContinuousLinearEquiv.coe_toContDiffDiffeomorph,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, e.norm_map]
  · rw [_root_.Diffeomorph.coe_trans, Function.comp_apply,
      ContinuousLinearEquiv.coe_toContDiffDiffeomorph,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, _root_.Diffeomorph.mul_apply,
      ← e.coe_unitSphereDiffeomorph_apply (n := n) (k := n) (m := k) u,
      radialExtension_coe_sphere]

/-- *Extension over the disc.* If a diffeomorphism of the unit sphere $`S^n` is a linear isometry
followed by the final diffeomorphism of a $`C^k` diffeotopy, $`k \le \infty`, it is the restriction
to the boundary sphere of a $`C^k` diffeomorphism of the closed unit ball $`D^{n+1}`, as a manifold
with boundary. -/
theorem exists_diffeomorph_closedBall_final_mul_unitSphereDiffeomorph (hk : k ≤ ∞)
    (e : E ≃ₗᵢ[ℝ] E) :
    ∃ G : closedBall (0 : E) 1 ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ closedBall (0 : E) 1,
      ∀ u : sphere (0 : E) 1, (G ⟨u, sphere_subset_closedBall u.property⟩ : E) =
        ((Φ.final * e.unitSphereDiffeomorph k : Diff (𝓡 n) (sphere (0 : E) 1) k) u : E) := by
  obtain ⟨F, hF, hFu⟩ := Φ.exists_diffeomorph_norm_eq_final_mul_unitSphereDiffeomorph hk e
  exact ⟨F.restrictUnitClosedBall fun x ↦ by rw [hF], fun u ↦ by
    rw [_root_.Diffeomorph.coe_restrictUnitClosedBall_apply, hFu]⟩

end Diffeotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {k : ℕ∞ω}

open scoped TauCeti.DiffeomorphWeakWhitney in
/-- *Extension over the disc of a diffeomorphism isotopic to an isometry.* If a $`C^k`
diffeomorphism {lean}`f` of the unit sphere $`S^n`, $`1 \le k \le \infty`, is joined in the weak
Whitney topology to the restriction of a linear isometry {lean}`e`, then {lean}`f` is the
restriction to the boundary sphere of a $`C^k` diffeomorphism of the closed unit ball $`D^{n+1}`. -/
theorem exists_diffeomorph_closedBall_of_joined_unitSphereDiffeomorph [FiniteDimensional ℝ E]
    (hk₁ : 1 ≤ k) (hk : k ≤ ∞) (e : E ≃ₗᵢ[ℝ] E) {f : Diff (𝓡 n) (sphere (0 : E) 1) k}
    (h : Joined (e.unitSphereDiffeomorph k : Diff (𝓡 n) (sphere (0 : E) 1) k) f) :
    ∃ G : closedBall (0 : E) 1 ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ closedBall (0 : E) 1,
      ∀ u : sphere (0 : E) 1, (G ⟨u, sphere_subset_closedBall u.property⟩ : E) = f u := by
  obtain ⟨Φ, hΦ⟩ := (joined_iff_exists_diffeotopy_mul_final_eq hk₁).1 h
  -- `e ∘ φ₁` is `(e ∘ φ₁ ∘ e⁻¹) ∘ e`, the final diffeomorphism of the conjugated diffeotopy
  -- followed by the isometry.
  obtain ⟨G, hG⟩ := (Φ.transDiffeomorph (e.unitSphereDiffeomorph k)
    ).exists_diffeomorph_closedBall_final_mul_unitSphereDiffeomorph hk e
  refine ⟨G, fun u ↦ ?_⟩
  rw [hG, Diffeotopy.final_transDiffeomorph_eq_mul_mul_inv, inv_mul_cancel_right, hΦ]

end TauCeti
