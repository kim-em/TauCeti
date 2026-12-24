/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Dynamics.Billiard.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity of the billiard lift of a convex table

Let $`\gamma` be a convex table of class $`C^k` and perimeter $`\mathcal{l}`, with billiard lift
$`F(s, \delta) = (s_1, \delta_1)` ({name}`TauCeti.ConvexTable.billiardLift`). On the open strip
$`\mathbb{R} \times (0, \pi)` the lift is
$`F(s, \delta) = (t(s, \cos \delta), \arccos w(s, \cos \delta))`, where $`(t, w)` is the
next-collision map of the underlying strictly convex billiard table
({forward}`TauCeti.ConvexTable.billiardLift_eq_nextCollision`). That map is $`C^n` on its strip
$`\mathbb{R} \times (-1, 1)` when the table is $`C^{n+1}`
({name}`TauCeti.StrictConvexBilliardTable.contDiffOn_nextCollision`), the implicit function theorem
applied to the generating function, and {name}`Real.arccos` is smooth on $`(-1, 1)`. So for
$`n + 1 \le k` the lift is $`C^n` on the open strip
({forward}`TauCeti.ConvexTable.contDiffOn_billiardLift`; for $`k \ge 2` it is differentiable there,
{forward}`TauCeti.ConvexTable.differentiableAt_billiardLift`), and so is its inverse
$`(s, \delta) \mapsto (s_1 - \mathcal{l}, \pi - \delta_1)` with
$`(s_1, \delta_1) = F(s, \pi - \delta)` ({name}`TauCeti.ConvexTable.billiardLift_billiardLiftInv`,
{name}`TauCeti.ConvexTable.billiardLiftInv_billiardLift`), by time reversal
({name}`TauCeti.ConvexTable.billiardLift_billiardLift_fst_pi_sub`). Hence for $`k \ge 2` the lift is
a $`C^{k-1}` diffeomorphism of the open strip onto itself
({forward}`TauCeti.ConvexTable.billiardLiftPartialDiffeomorph`). For $`k = \infty` it is smooth.

For $`k \ge 2` the exit parameter has, besides $`\partial s_1/\partial\delta = L / \sin \delta_1`
({name}`TauCeti.ConvexTable.hasDerivAt_exitParam`), the derivative
$`\partial s_1/\partial s = (\kappa(s) L - \sin \delta) / \sin \delta_1` in the base point
({forward}`TauCeti.ConvexTable.hasDerivAt_exitParam_left`), where $`\kappa` is the curvature and
$`L = |\gamma(s_1) - \gamma(s)|`.

## References

* A. Katok and B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Function Set Complex
open scoped ComplexConjugate
open scoped Manifold ContDiff

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- On the open strip the billiard lift is the next-collision map of the underlying strictly convex
billiard table read through $`(s, \delta) \mapsto (s, \cos \delta)`, with the angle $`\delta_1`
recovered as the arccosine of the next tangential component. -/
theorem billiardLift_eq_nextCollision {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardLift (s, δ) = (T.toStrictConvexBilliardTable.nextParam s (Real.cos δ),
      Real.arccos (T.toStrictConvexBilliardTable.nextTangential s (Real.cos δ))) := by
  have h := T.billiardLift_snd_mem_Ioo (s := s) hδ
  refine Prod.ext ?_ ?_
  · rw [T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  · rw [← T.cos_billiardLift_snd hδ, Real.arccos_cos h.1.le h.2.le]

/-- *Regularity of the billiard lift.* If the table is $`C^{n+1}`, the billiard lift is $`C^n` on
the open strip $`\mathbb{R} \times (0, \pi)`. -/
theorem contDiffOn_billiardLift {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    ContDiffOn ℝ n T.billiardLift (univ ×ˢ Ioo 0 Real.pi) := by
  have hT : ContDiff ℝ (n + 1) T.toStrictConvexBilliardTable := by
    simpa only [coe_toStrictConvexBilliardTable] using T.contDiff.of_le hn
  have hcos : ContDiff ℝ n (fun x : ℝ × ℝ => (x.1, Real.cos x.2)) :=
    contDiff_fst.prodMk (Real.contDiff_cos.comp contDiff_snd)
  have hB := (T.toStrictConvexBilliardTable.contDiffOn_nextCollision hT).comp hcos.contDiffOn
    fun (x : ℝ × ℝ) (hx : x ∈ univ ×ˢ Ioo 0 Real.pi) => ⟨mem_univ _, Real.mapsTo_cos_Ioo hx.2⟩
  have hG : ContDiffOn ℝ n (fun x : ℝ × ℝ =>
      (T.toStrictConvexBilliardTable.nextParam x.1 (Real.cos x.2),
        Real.arccos (T.toStrictConvexBilliardTable.nextTangential x.1 (Real.cos x.2))))
      (univ ×ˢ Ioo 0 Real.pi) := by
    refine fun x hx => ContDiffWithinAt.prodMk ?_ ?_
    · simpa [comp_def] using (contDiff_fst.comp_contDiffOn hB) x hx
    · have hw := T.toStrictConvexBilliardTable.nextTangential_mem_Ioo (s := x.1)
        (Real.mapsTo_cos_Ioo hx.2)
      refine ContDiffAt.comp_contDiffWithinAt (g := Real.arccos) x
        (Real.contDiffAt_arccos hw.1.ne' hw.2.ne) ?_
      simpa [comp_def] using (contDiff_snd.comp_contDiffOn hB) x hx
  exact hG.congr fun x hx => T.billiardLift_eq_nextCollision hx.2

/-- If the table is $`C^2`, the billiard lift is differentiable at every state of the open strip. -/
theorem differentiableAt_billiardLift (hk : 2 ≤ k) {p : ℝ × ℝ} (hp : p ∈ univ ×ˢ Ioo 0 Real.pi) :
    DifferentiableAt ℝ T.billiardLift p :=
  ((T.contDiffOn_billiardLift (n := 1)
    (by rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 hk)).differentiableOn
      one_ne_zero).differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)

/-- If the table is $`C^{n+1}`, the inverse lift is $`C^n` on the open strip. -/
theorem contDiffOn_billiardLiftInv {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    ContDiffOn ℝ n T.billiardLiftInv (univ ×ˢ Ioo 0 Real.pi) := by
  have hι : ContDiff ℝ n (fun x : ℝ × ℝ => (x.1, Real.pi - x.2)) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have h := (T.contDiffOn_billiardLift hn).comp hι.contDiffOn
    fun (x : ℝ × ℝ) (hx : x ∈ univ ×ˢ Ioo 0 Real.pi) =>
      ⟨mem_univ _, sub_mem_Ioo_zero_iff_right.2 hx.2⟩
  have h₁ : ContDiffOn ℝ n (fun x : ℝ × ℝ => (T.billiardLift (x.1, Real.pi - x.2)).1 - ℓ)
      (univ ×ˢ Ioo 0 Real.pi) :=
    (contDiff_fst.comp_contDiffOn h).sub contDiffOn_const
  have h₂ : ContDiffOn ℝ n (fun x : ℝ × ℝ => Real.pi - (T.billiardLift (x.1, Real.pi - x.2)).2)
      (univ ×ˢ Ioo 0 Real.pi) :=
    contDiffOn_const.sub (contDiff_snd.comp_contDiffOn h)
  exact (h₁.prodMk h₂).congr fun x _ => T.billiardLiftInv_def x

/-- *The billiard lift is a diffeomorphism of the open strip.* If the table is $`C^{n+1}`, the
billiard lift is a $`C^n` diffeomorphism of the open strip $`\mathbb{R} \times (0, \pi)` onto
itself, with inverse $`(s, \delta) \mapsto (s_1 - \mathcal{l}, \pi - \delta_1)`,
$`(s_1, \delta_1) = F(s, \pi - \delta)`. For a table of class $`C^k`, $`k \ge 2`, take $`n = k - 1`.
-/
def billiardLiftPartialDiffeomorph {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) n where
  toFun := T.billiardLift
  invFun := T.billiardLiftInv
  source := univ ×ˢ Ioo 0 Real.pi
  target := univ ×ˢ Ioo 0 Real.pi
  map_source' := T.mapsTo_billiardLift
  map_target' := T.mapsTo_billiardLiftInv
  left_inv' _ hx := T.billiardLiftInv_billiardLift hx.2
  right_inv' _ hx := T.billiardLift_billiardLiftInv hx.2
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := isOpen_univ.prod isOpen_Ioo
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 (T.contDiffOn_billiardLift hn)
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 (T.contDiffOn_billiardLiftInv hn)

@[simp]
theorem coe_billiardLiftPartialDiffeomorph {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    ⇑(T.billiardLiftPartialDiffeomorph hn) = T.billiardLift :=
  (rfl)

@[simp]
theorem billiardLiftPartialDiffeomorph_symm_apply {n : WithTop ℕ∞} (hn : n + 1 ≤ k)
    (p : ℝ × ℝ) :
    (T.billiardLiftPartialDiffeomorph hn).toPartialEquiv.symm p = T.billiardLiftInv p :=
  (rfl)

@[simp]
theorem billiardLiftPartialDiffeomorph_source {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    (T.billiardLiftPartialDiffeomorph hn).source = univ ×ˢ Ioo 0 Real.pi :=
  (rfl)

@[simp]
theorem billiardLiftPartialDiffeomorph_target {n : WithTop ℕ∞} (hn : n + 1 ≤ k) :
    (T.billiardLiftPartialDiffeomorph hn).target = univ ×ˢ Ioo 0 Real.pi :=
  (rfl)

/-! ### The derivative of the exit parameter in the base point -/

/-- If the table is $`C^2`, the exit parameter $`s_1 = F_1(s, \delta)` is differentiable in the base
point {lean}`s` for every angle {lean}`δ` of the open strip. -/
theorem differentiableAt_exitParam_left (hk : 2 ≤ k) {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    DifferentiableAt ℝ (fun s' => T.exitParam s' δ) s := by
  have hF : DifferentiableAt ℝ T.billiardLift (s, δ) :=
    ((T.contDiffOn_billiardLift (n := 1)
      (by rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 hk)).differentiableOn
        one_ne_zero).differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hδ⟩)
  have h : DifferentiableAt ℝ (fun s' => (T.billiardLift (s', δ)).1) s :=
    differentiableAt_fst.comp s (hF.comp s (differentiableAt_id.prodMk
      (differentiableAt_const δ)))
  exact h.congr_of_eventuallyEq (.of_forall fun s' => (T.billiardLift_fst hδ).symm)

/-- The derivative in {lean}`s` of $`\overline{e(s)}\,(\gamma(s_1) - \gamma(s))`,
$`e(s) = \exp(i\delta)\,\tau(s)`, along the exit parameter $`s_1`, given its derivative {lean}`d`:
it is $`-i\kappa L + d \exp(i\delta_1) - \exp(-i\delta)`. -/
private theorem hasDerivAt_conj_mul_apply_exitParam_sub (hk : 2 ≤ k) {s δ d : ℝ}
    (hδ : δ ∈ Ioo 0 Real.pi) (hd : HasDerivAt (fun s' => T.exitParam s' δ) d s) :
    HasDerivAt (fun s' => conj (exp (δ * I) * deriv T s') * (T (T.exitParam s' δ) - T s'))
      (-I * T.curvature s * ‖T (T.billiardLift (s, δ)).1 - T s‖ +
        d * exp ((T.billiardLift (s, δ)).2 * I) - conj (exp (δ * I))) s := by
  have hτ : HasDerivAt (deriv T) (I * T.curvature s * deriv T s) s := by
    rw [← T.deriv_deriv]
    exact (T.differentiable_deriv hk s).hasDerivAt
  have hE : HasDerivAt (fun s' => conj (exp (δ * I) * deriv T s'))
      (conj (exp (δ * I) * (I * T.curvature s * deriv T s))) s :=
    HasDerivAt.star (hτ.const_mul (exp (δ * I)))
  have hP : HasDerivAt (fun s' => T (T.exitParam s' δ) - T s')
      (d • deriv T (T.exitParam s δ) - deriv T s) s :=
    ((T.hasDerivAt (T.exitParam s δ)).scomp s hd).sub (T.hasDerivAt s)
  refine (hE.fun_mul hP).congr_deriv ?_
  -- Evaluate with the chord `γ(s₁) − γ(s) = L e` and the reflection law `τ(s₁) = exp(iδ₁) e`.
  have hchord := T.apply_exitParam_sub_eq_norm_smul (s := s) hδ
  have hτ₁ := T.deriv_billiardLift_fst (s := s) hδ
  rw [real_smul] at hchord
  rw [T.billiardLift_fst hδ] at hτ₁ ⊢
  have he := T.conj_exp_mul_deriv_mul_self s δ
  have ht := T.conj_deriv_mul_deriv s
  set L := ‖T (T.exitParam s δ) - T s‖
  set w := exp ((T.billiardLift (s, δ)).2 * I)
  rw [hchord, hτ₁]
  simp only [map_mul, conj_I, conj_ofReal, real_smul] at he ⊢
  linear_combination (-I * T.curvature s * L + d * w) * he - conj (exp (δ * I)) * ht

/-- *The derivative of the exit parameter in the base point.* If the table is $`C^2`, then on the
open strip $`\partial s_1/\partial s = (\kappa(s) L - \sin \delta) / \sin \delta_1`, where $`\kappa`
is the curvature, $`L = |\gamma(s_1) - \gamma(s)|` the length of the chord and $`(s_1, \delta_1)`
the billiard lift of $`(s, \delta)`. -/
theorem hasDerivAt_exitParam_left (hk : 2 ≤ k) {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => T.exitParam s' δ)
      ((T.curvature s * ‖T (T.billiardLift (s, δ)).1 - T s‖ - Real.sin δ) /
        Real.sin (T.billiardLift (s, δ)).2) s := by
  -- The exit point satisfies `e(s) × (γ(s₁) − γ(s)) = 0` with `e(s) = exp(iδ) τ(s)`;
  -- differentiating in `s` with `e' = iκe` (`deriv_deriv`) and the reflection law
  -- `τ(s₁) = exp(iδ₁) e` gives `−κL + sin δ₁ ∂s₁/∂s + sin δ = 0`.
  have hd := (T.differentiableAt_exitParam_left (s := s) hk hδ).hasDerivAt
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  have hsin₁ := (Real.sin_pos_of_pos_of_lt_pi hδ₁.1 hδ₁.2).ne'
  -- `conj(e) (γ(s₁) − γ(s))` is the real number `L`, so its imaginary part is constant.
  have hzero : (fun s' => (conj (exp (δ * I) * deriv T s') *
      (T (T.exitParam s' δ) - T s')).im) = fun _ => (0 : ℝ) :=
    funext fun _ => T.im_conj_exp_mul_deriv_mul_apply_exitParam_sub hδ
  have hIm := imCLM.hasFDerivAt.comp_hasDerivAt s
    (T.hasDerivAt_conj_mul_apply_exitParam_sub hk hδ hd)
  simp only [comp_def, imCLM_apply] at hIm
  rw [hzero] at hIm
  have h0 := (hasDerivAt_const s (0 : ℝ)).unique hIm
  simp only [sub_im, add_im, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im, conj_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] at h0
  convert hd using 1
  field_simp
  linarith

end ConvexTable

end TauCeti
