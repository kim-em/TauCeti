/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype.Cutoff
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Instances.AddCircle.Angle
import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
import TauCeti.Geometry.Symplectic.Manifold.Moser.Isotopy
import TauCeti.Topology.Circle.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Moser's theorem on the torus: an exact path and a path of changing area

Moser's stability theorem ({name}`TauCeti.SmoothTwoForm.exists_isotopy_mpullback_eq`) turns a path
of symplectic forms $`\omega_t` on a compact manifold whose velocity is exact,
$`\partial_t \omega_t = d\alpha_t`, into an isotopy $`\psi_t` with $`\psi_t^* \omega_t = \omega_0`.
On tori, this file gives a path of symplectic forms violating the exactness hypothesis which admits
no such isotopy, and a path satisfying it, with its isotopy.

*A path of changing area.* On the torus
$`T = \prod_{i \in \iota \oplus \iota} \operatorname{AddCircle}(p(i))` with its standard symplectic
form $`\omega_T` ({name}`TauCeti.torusSymplecticForm`), the forms $`r \cdot \omega_T` and
$`\omega_T` are not symplectomorphic unless $`|r| = 1`: a differentiable homeomorphism pulling
$`r \cdot \omega_T` back to $`\omega_T` would carry the Liouville measure of $`\omega_T` to that of
$`r \cdot \omega_T`, which has $`|r|^n` times its total mass
({name}`Homeomorph.abs_pow_eq_one_of_mpullback_smul_eq`). So the path $`(1 + t) \omega_T`, whose
classes $`(1 + t) [\omega_T]` are not constant, admits no isotopy with
$`\psi_t^* \omega_t = \omega_0`
({forward}`TauCeti.not_exists_isotopy_mpullback_one_add_smul_torusSymplecticForm`). Its velocity is
$`\omega_T`, which is not exact
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Torus.Aspherical")}`TauCeti.torusSymplecticForm_notMem_exactForms`),
so it violates the hypothesis of Moser's theorem.

*An exact path.* On the two-torus
$`T^2 = \operatorname{AddCircle}(2\pi) \times \operatorname{AddCircle}(2\pi)`, written as
$`\prod_{\_ \in \operatorname{Unit} \oplus \operatorname{Unit}} \operatorname{AddCircle}(2 \pi)`,
with angles $`\theta = x(\operatorname{inl}())` and $`\varphi = x(\operatorname{inr}())` and
$`\omega_T = d\theta \wedge d\varphi`, the one-form $`\sin \theta \, d\varphi`
({forward}`TauCeti.twoTorusSinForm`) has exterior derivative
$`d(\sin \theta \, d\varphi) = \cos \theta \, d\theta \wedge d\varphi`
({forward}`TauCeti.mextDerivₗ_twoTorusSinForm`), by the Leibniz rule and the closedness of
$`d\varphi`. Hence

$`\omega_t = d\theta \wedge d\varphi + (t / 2) \, d(\sin \theta \, d\varphi) = (1 + (t / 2) \cos \theta) \, d\theta \wedge d\varphi`

({forward}`TauCeti.torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm`), which is symplectic
for $`|t| < 2`
({forward}`TauCeti.isSymplectic_torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm`), in
particular for $`t \in [0, 1]`. Its velocity $`(1 / 2) \, d(\sin \theta \, d\varphi)` is exact, and
Moser's isotopy exists: there are diffeomorphisms $`\psi_t`, jointly smooth in $`(t, x)`, with
$`\psi_0 = id` and $`\psi_t^* \omega_t = \omega_0` for $`t \in [0, 1]`
({forward}`TauCeti.exists_isotopy_mpullback_torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm`).
Moser's theorem is stated for families over the whole line, so the proof reparametrizes the path by
a smooth function equal to $`t` on $`[0, 1]` and of absolute value less than $`2`, keeping every
slice symplectic.

The two paths have the same initial form, and both stay symplectic for $`t \in [0, 1]`. They differ
in their de Rham classes: the classes of the second path are constant, those of the first are not.

## Main definitions

* {forward}`TauCeti.twoTorusSin`, {forward}`TauCeti.twoTorusCos`: the functions $`\sin \theta` and
  $`\cos \theta` on the two-torus, the angle functions {name}`TauCeti.torusAngleSin` and
  {name}`TauCeti.torusAngleCos` of $`\theta`.
* {forward}`TauCeti.twoTorusSinForm`: the one-form $`\sin \theta \, d\varphi` on the two-torus.

## Main results

* {forward}`TauCeti.mpullback_smul_torusSymplecticForm_ne`: no differentiable homeomorphism of the
  torus pulls $`r \cdot \omega_T` back to $`\omega_T` when $`|r| \ne 1`.
* {forward}`TauCeti.not_exists_isotopy_mpullback_one_add_smul_torusSymplecticForm`: the path
  $`(1 + t) \omega_T` has no Moser isotopy.
* {forward}`TauCeti.mextDerivₗ_twoTorusSinForm`:
  $`d(\sin \theta \, d\varphi) = \cos \theta \, d\theta \wedge d\varphi`.
* {forward}`TauCeti.torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm`:
  $`d\theta \wedge d\varphi + s \, d(\sin \theta \, d\varphi) = (1 + s \cos \theta) \, d\theta \wedge d\varphi`.
* {forward}`TauCeti.isSymplectic_torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm`: these
  forms are symplectic for $`|s| < 1`.
* {forward}`TauCeti.exists_isotopy_mpullback_torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm`:
  the path $`d\theta \wedge d\varphi + (t / 2) \, d(\sin \theta \, d\varphi)`, $`t \in [0, 1]`, has
  a Moser isotopy.

## References

* J. Moser, _On the volume elements on a manifold_, Transactions of the American Mathematical
  Society 120 (1965), 286–294.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2 (Moser isotopy and Moser stability).
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff Real

namespace TauCeti

/-! ### Rescaling the standard symplectic form of a torus -/

section Rescaling

variable {ι : Type*} [Fintype ι] (p : ι ⊕ ι → ℝ) [∀ i, Fact (0 < p i)]

/-- *Rescaling changes the symplectic volume of a torus.* For nonempty {lean}`ι` and $`|r| \ne 1`,
no differentiable homeomorphism of the torus {lean}`∀ i : ι ⊕ ι, AddCircle (p i)` pulls
$`r \cdot \omega_T` back to the standard symplectic form $`\omega_T`, since the Liouville volume of
$`r \cdot \omega_T` is $`|r|^{|\iota|}` times that of $`\omega_T`. -/
theorem mpullback_smul_torusSymplecticForm_ne [Nonempty ι] {r : ℝ} (hr : |r| ≠ 1)
    (Φ : (∀ i, AddCircle (p i)) ≃ₜ (∀ i, AddCircle (p i)))
    (hΦ : MDifferentiable (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) Φ) :
    TauCeti.mpullback (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) Φ (r • torusSymplecticForm p).val ≠
      (torusSymplecticForm p).val := fun h ↦ by
  -- The torus has dimension `2 |ι|`.
  have : Fact (Module.finrank ℝ (ι ⊕ ι → ℝ) = 2 * Fintype.card ι) :=
    ⟨by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]⟩
  exact hr ((pow_eq_one_iff_of_nonneg (abs_nonneg r) (Fintype.card_ne_zero (α := ι))).1
    (Φ.abs_pow_eq_one_of_mpullback_smul_eq hΦ
      (isSymplectic_torusSymplecticForm p).isNondegenerate h))

/-- *The path $`(1 + t) \omega_T` has no Moser isotopy.* For nonempty {lean}`ι`, there is no family
of diffeomorphisms $`\psi_t` of the torus with $`\psi_t^* ((1 + t) \omega_T) = \omega_T` for
$`t \in [0, 1]`. The velocity $`\omega_T` of this path is not exact
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Torus.Aspherical")}`TauCeti.torusSymplecticForm_notMem_exactForms`),
so Moser's theorem does not apply to it. -/
theorem not_exists_isotopy_mpullback_one_add_smul_torusSymplecticForm [Nonempty ι] :
    ¬∃ ψ : ℝ → (∀ i, AddCircle (p i)) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ),
        ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)⟯ (∀ i, AddCircle (p i)),
      ∀ t ∈ Icc (0 : ℝ) 1, SmoothForm.mpullback (ψ t) (ψ t).contMDiff
        ((1 + t) • torusSymplecticForm p) = torusSymplecticForm p := by
  rintro ⟨ψ, hψ⟩
  have h := congrArg Subtype.val (hψ 1 ⟨zero_le_one, le_rfl⟩)
  rw [SmoothForm.coe_mpullback] at h
  exact mpullback_smul_torusSymplecticForm_ne p (by norm_num) (ψ 1).toHomeomorph
    ((ψ 1).mdifferentiable (by simp)) h

end Rescaling

/-! ### The exact path $`(1 + (t / 2) \cos \theta) \, d\theta \wedge d\varphi` on the two-torus -/

section TwoTorus

/-- The period $`2\pi` of the angles of the two-torus is positive. -/
local instance twoTorusTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The function $`\sin \theta` on the two-torus {lean}`∀ _ : Unit ⊕ Unit, AddCircle (2 * π)`, where
$`\theta = x(\operatorname{inl}())` is the first angle ({name}`TauCeti.torusAngleSin`). -/
def twoTorusSin :
    C^∞⟮ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ), ∀ _ : Unit ⊕ Unit, AddCircle (2 * π); ℝ⟯ :=
  torusAngleSin (Unit ⊕ Unit) (.inl ())

/-- The function $`\cos \theta` on the two-torus {lean}`∀ _ : Unit ⊕ Unit, AddCircle (2 * π)`, where
$`\theta = x(\operatorname{inl}())` is the first angle ({name}`TauCeti.torusAngleCos`). -/
def twoTorusCos :
    C^∞⟮ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ), ∀ _ : Unit ⊕ Unit, AddCircle (2 * π); ℝ⟯ :=
  torusAngleCos (Unit ⊕ Unit) (.inl ())

/-- $`\sin \theta` at a point whose first angle is the class of {lean}`t` is $`\sin t`. -/
theorem twoTorusSin_apply_of_eq {x : ∀ _ : Unit ⊕ Unit, AddCircle (2 * π)} {t : ℝ}
    (ht : x (.inl ()) = t) : twoTorusSin x = Real.sin t := by
  rw [twoTorusSin, torusAngleSin_apply, ht, AddCircle.im_toCircle_coe,
    div_self Real.two_pi_pos.ne', one_mul]

/-- $`\cos \theta` at a point whose first angle is the class of {lean}`t` is $`\cos t`. -/
theorem twoTorusCos_apply_of_eq {x : ∀ _ : Unit ⊕ Unit, AddCircle (2 * π)} {t : ℝ}
    (ht : x (.inl ()) = t) : twoTorusCos x = Real.cos t := by
  rw [twoTorusCos, torusAngleCos_apply, ht, AddCircle.re_toCircle_coe,
    div_self Real.two_pi_pos.ne', one_mul]

/-- $`\sin \theta` is $`\sin` lifted to the circle of the first angle
$`\theta = x(\operatorname{inl}())`. -/
@[simp]
theorem twoTorusSin_apply (x : ∀ _ : Unit ⊕ Unit, AddCircle (2 * π)) :
    twoTorusSin x = Real.sin_periodic.lift (x (.inl ())) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x (.inl ()))
  rw [twoTorusSin_apply_of_eq ht.symm, ← ht, Real.sin_periodic.lift_coe]

/-- $`\cos \theta` is $`\cos` lifted to the circle of the first angle
$`\theta = x(\operatorname{inl}())`. -/
@[simp]
theorem twoTorusCos_apply (x : ∀ _ : Unit ⊕ Unit, AddCircle (2 * π)) :
    twoTorusCos x = Real.cos_periodic.lift (x (.inl ())) := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (x (.inl ()))
  rw [twoTorusCos_apply_of_eq ht.symm, ← ht, Real.cos_periodic.lift_coe]

/-- The values of $`\cos \theta` lie in $`[-1, 1]`. -/
theorem abs_twoTorusCos_le_one (x : ∀ _ : Unit ⊕ Unit, AddCircle (2 * π)) :
    |twoTorusCos x| ≤ 1 :=
  abs_torusAngleCos_le_one _ x

/-- The differential of $`\sin \theta` is $`\cos \theta \, d\theta`: on a tangent vector {lean}`v`
of the two-torus it is $`\cos \theta \cdot v(\operatorname{inl}())`. -/
@[simp]
theorem mfderiv_twoTorusSin (x : ∀ _ : Unit ⊕ Unit, AddCircle (2 * π))
    (v : TangentSpace (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) x) :
    mfderiv (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) 𝓘(ℝ, ℝ) twoTorusSin x v =
      twoTorusCos x * v (.inl ()) := by
  unfold twoTorusSin twoTorusCos
  -- `mvfderiv` into `ℝ` is `mfderiv` read in the model.
  exact mvfderiv_torusAngleSin (ι := Unit ⊕ Unit) (.inl ()) x v

/-- The one-form $`\sin \theta \, d\varphi` on the two-torus
{lean}`∀ _ : Unit ⊕ Unit, AddCircle (2 * π)`, where $`\theta = x(\operatorname{inl}())` and
$`\varphi = x(\operatorname{inr}())` are the two angles. -/
def twoTorusSinForm :
    SmoothForm (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ))
      (∀ _ : Unit ⊕ Unit, AddCircle (2 * π)) ℝ 1 :=
  SmoothForm.funSMulₗ twoTorusSin (torusTimeForm (fun _ ↦ 2 * π) (.inr ()))

/-- The one-form $`\sin \theta \, d\varphi` is $`\sin \theta` times the coordinate time form
$`d\varphi`. -/
theorem twoTorusSinForm_def :
    twoTorusSinForm =
      SmoothForm.funSMulₗ twoTorusSin (torusTimeForm (fun _ ↦ 2 * π) (.inr ())) :=
  (rfl)

/-- *$`d(\sin \theta \, d\varphi) = \cos \theta \, d\theta \wedge d\varphi`* on the two-torus. -/
theorem mextDerivₗ_twoTorusSinForm :
    mextDerivₗ (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) 1 twoTorusSinForm =
      SmoothForm.funSMulₗ twoTorusCos (torusSymplecticForm fun _ ↦ 2 * π) := by
  apply Subtype.ext
  funext x
  ext v
  have hclosed := isClosed_torusTimeForm (fun _ : Unit ⊕ Unit ↦ 2 * π) (.inr ())
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero] at hclosed
  rw [twoTorusSinForm_def, SmoothForm.mextDerivₗ_funSMulₗ_apply, hclosed]
  -- The degree `0 + 1 + 1` of `d(sin θ) ∧ dφ` is `2`; read it as a wedge of two one-forms.
  have hv : v ∘ Fin.cast (show 0 + 1 + 1 = 1 + 1 by omega) = ![v 0, v 1] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hv, RoughForm.wedge_apply_one_one (mextDeriv (RoughForm.ofFunction _ twoTorusSin))
    (torusTimeForm (fun _ : Unit ⊕ Unit ↦ 2 * π) (.inr ())).val x (v 0) (v 1)]
  simp only [mextDeriv_ofFunction_apply, mfderiv_twoTorusSin]
  simp only [Fin.isValue, torusTimeForm_apply, Matrix.cons_val_fin_one, Nat.reduceAdd,
    ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero, mul_zero, add_zero,
    SmoothForm.coe_funSMulₗ, FunLike.coe_smul, Pi.smul_apply,
    torusSymplecticForm_apply, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_sub_distrib,
    Finset.sum_singleton, smul_eq_mul]
  ring

/--
*$`d\theta\wedge d\varphi + s\,d(\sin\theta\,d\varphi) = (1 + s\cos\theta)\,d\theta\wedge d\varphi`*
on the two-torus. -/
theorem torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm (s : ℝ) :
    torusSymplecticForm (fun _ ↦ 2 * π) +
        s • mextDerivₗ (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) 1 twoTorusSinForm =
      SmoothForm.funSMulₗ (1 + s • twoTorusCos) (torusSymplecticForm fun _ ↦ 2 * π) := by
  rw [mextDerivₗ_twoTorusSinForm]
  apply Subtype.ext
  funext x
  simp [add_smul, smul_smul]

/-- *The forms
$`d\theta \wedge d\varphi + s \, d(\sin \theta \, d\varphi) = (1 + s \cos \theta) \, d\theta \wedge d\varphi`
are symplectic for $`|s| < 1`.* In particular
$`d\theta \wedge d\varphi + (t / 2) \, d(\sin \theta \, d\varphi)` is symplectic for
$`t \in [0, 1]`. -/
theorem isSymplectic_torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm {s : ℝ}
    (hs : |s| < 1) :
    SmoothTwoForm.IsSymplectic (torusSymplecticForm (fun _ ↦ 2 * π) +
      s • mextDerivₗ (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) 1 twoTorusSinForm) := by
  have hω := isSymplectic_torusSymplecticForm (fun _ : Unit ⊕ Unit ↦ 2 * π)
  refine ⟨hω.isClosed.add ((SmoothForm.isClosed_mextDerivₗ _).smul _), ?_⟩
  rw [torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm,
    SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro x v hv
  -- The coefficient `1 + s cos θ` does not vanish, so `v` is in the kernel of `dθ ∧ dφ`.
  have hcoeff : 1 + s * twoTorusCos x ≠ 0 := by
    have h := abs_twoTorusCos_le_one x
    have : |s * twoTorusCos x| < 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg s, abs_nonneg (twoTorusCos x)]
    intro h0
    linarith [neg_abs_le (s * twoTorusCos x)]
  refine (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hω.isNondegenerate) x v fun w ↦ ?_
  have h := hv w
  simp only [SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ,
    _root_.smul_apply, smul_eq_mul, ContMDiffMap.coe_add,
    ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply, ContMDiffMap.coe_one, Pi.one_apply,
    mul_eq_zero, hcoeff, false_or] at h
  rwa [SmoothBundleForm.eval₂_apply]

/-- *Moser's isotopy for $`(1 + (t / 2) \cos \theta) \, d\theta \wedge d\varphi`.* On the two-torus,
the path $`\omega_t = d\theta \wedge d\varphi + (t / 2) \, d(\sin \theta \, d\varphi)`, whose
velocity $`(1 / 2) \, d(\sin \theta \, d\varphi)` is exact, has a Moser isotopy: there are
diffeomorphisms $`\psi_t`, jointly smooth in $`(t, x)`, with $`\psi_0 = id` and
$`\psi_t^* \omega_t = \omega_0` for $`t \in [0, 1]`. -/
theorem exists_isotopy_mpullback_torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm :
    ∃ ψ : ℝ → (∀ _ : Unit ⊕ Unit, AddCircle (2 * π)) ≃ₘ⟮ModelWithCorners.pi fun _ ↦ 𝓘(ℝ),
        ModelWithCorners.pi fun _ ↦ 𝓘(ℝ)⟯ (∀ _ : Unit ⊕ Unit, AddCircle (2 * π)),
      ContMDiff (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)))
        (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) ∞
        (fun q : ℝ × (∀ _ : Unit ⊕ Unit, AddCircle (2 * π)) ↦ ψ q.1 q.2) ∧
      (∀ x, ψ 0 x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, SmoothForm.mpullback (ψ t) (ψ t).contMDiff
        (torusSymplecticForm (fun _ ↦ 2 * π) +
          (t / 2) • mextDerivₗ (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) 1
            twoTorusSinForm) =
        torusSymplecticForm fun _ ↦ 2 * π := by
  -- Reparametrize by a smooth `c` with `c t = t` on `[0, 1]` and `|c| < 2`, keeping the slices
  -- `ω_(c t)` symplectic.
  obtain ⟨g, hg, hgid⟩ :=
    (⟨Ioo (-2) 2, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ).exists_contMDiff_eventuallyEq_id
      (convex_Icc 0 1) isCompact_Icc (nonempty_Icc.2 zero_le_one)
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set c : ℝ → ℝ := fun t ↦ (g t : ℝ)
  have hc : ContDiff ℝ ∞ c := contMDiff_iff_contDiff.1 (contMDiff_subtypeVal.comp hg)
  have hct (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t = t := (hgid t ht).self_of_nhds
  have hc2 (t : ℝ) : |c t| < 2 := abs_lt.2 (g t).property
  have hc' : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  -- The family with slices `ω_(c t)`, and the family of primitives `c'(t) (1 / 2) sin θ dφ` of its
  -- velocities.
  have hslice (t : ℝ) : SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
      (SmoothForm.lineMapFamily (torusSymplecticForm fun _ ↦ 2 * π)
        (torusSymplecticForm (fun _ ↦ 2 * π) + (1 / 2 : ℝ) •
          mextDerivₗ (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) 1 twoTorusSinForm) hc) =
      torusSymplecticForm (fun _ ↦ 2 * π) + (c t / 2) •
        mextDerivₗ (ModelWithCorners.pi fun _ : Unit ⊕ Unit ↦ 𝓘(ℝ)) 1 twoTorusSinForm := by
    rw [SmoothForm.mpullback_prodMk_lineMapFamily, add_sub_cancel_left, smul_smul]
    congr 2
    ring
  obtain ⟨ψ, hψ, hψ0, -, hψω⟩ := SmoothTwoForm.exists_isotopy_mpullback_eq _
    (SmoothForm.lineMapFamily 0 ((1 / 2 : ℝ) • twoTorusSinForm) hc')
    (fun t ↦ by
      rw [hslice]
      refine isSymplectic_torusSymplecticForm_add_smul_mextDerivₗ_twoTorusSinForm ?_
      rw [abs_div, abs_two]
      linarith [hc2 t])
    (fun t ↦ by
      rw [← SmoothForm.coe_timeDeriv,
        ← SmoothForm.coe_mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id),
        SmoothForm.mpullback_prodMk_timeDeriv_lineMapFamily,
        SmoothForm.mpullback_prodMk_lineMapFamily, ← mextDerivₗ_apply]
      simp only [sub_zero, zero_add, add_sub_cancel_left, map_smul])
  refine ⟨ψ, hψ, hψ0, fun t ht ↦ ?_⟩
  have h := hψω t
  rwa [hslice, hslice, hct t ht, hct 0 ⟨le_rfl, zero_le_one⟩, zero_div, zero_smul,
    add_zero] at h

end TwoTorus

end TauCeti
