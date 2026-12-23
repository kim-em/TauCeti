/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernel and adjoint kernel of the Cauchy–Riemann operator on the annulus with real boundary values

Let $`0 < r_1 < r_2` and let
$`A = \operatorname{closedBall}(0, r_2) \setminus \operatorname{ball}(0, r_1)` be the closed
annulus, with open interior
$`\operatorname{ball}(0, r_2) \setminus \operatorname{closedBall}(0, r_1)` and boundary circles
$`\operatorname{sphere}(0, r_1)` and $`\operatorname{sphere}(0, r_2)`. This file computes the kernel
and the adjoint kernel of the Cauchy–Riemann operator
$`D = \partial/\partial(\operatorname{conj}(z))` on the trivial line bundle $`\mathbb{C}` over $`A`,
with the totally real boundary condition $`\mathbb{R}` on both circles. These are the two counts in
the annulus example of the Riemann–Roch theorem for bordered Riemann surfaces (McDuff–Salamon,
*J-holomorphic curves and symplectic topology*, Theorem C.1.10): there $`\chi(A) = 0` and
$`\mu(\mathbb{C}, \mathbb{R}) = 0`, so the index is $`0`, with kernel and cokernel both of real
dimension $`1`.

* Kernel. A function $`f` that is holomorphic on the open annulus, continuous on $`A` and real on
  both circles is a real constant on $`A`
  ({forward}`TauCeti.Complex.exists_eq_ofReal_of_im_eq_zero_on_annulus_boundary`). The maximum
  modulus principle applied to $`\exp(\pm i(f))`, whose modulus is $`\exp(\mp im f)`, forces
  $`\operatorname{im} f = 0` on $`A`, and the open mapping theorem then makes $`f` constant on the
  connected open annulus.
* Adjoint kernel. A $`(0,1)`-form $`\eta = \operatorname{conj}(g)\, d(\operatorname{conj}(z))`
  satisfies the adjoint boundary condition $`\eta(\partial_\theta) \in \mathbb{R}` on both circles
  exactly when $`i z g(z)` is real there, because
  $`d(\operatorname{conj}(z))(\partial_\theta) = \operatorname{conj}(i z)`. Applying the kernel
  computation to $`i z g(z)` shows that $`g` is a real multiple of $`(i z)^{-1}` on $`A`
  ({forward}`TauCeti.Complex.exists_eq_mul_inv_of_im_I_mul_eq_zero_on_annulus_boundary`).

Restricting to $`A`, both spaces are real lines
({forward}`TauCeti.Complex.finrank_annulusRealBoundaryKernel`,
{forward}`TauCeti.Complex.finrank_annulusRealBoundaryAdjointKernel`), and the difference of their
dimensions is $`0 = \chi(A) + \mu(\mathbb{C}, \mathbb{R})`
({forward}`TauCeti.Complex.annulusRealBoundary_index_eq_zero`).

## Main definitions

* {forward_lean}`TauCeti.Complex.realBoundaryHolomorphic r₁ r₂`: the real subspace of functions
  $`\mathbb{C} \to \mathbb{C}` holomorphic on the open annulus, continuous on the closed annulus and
  real on both circles.
* {forward_lean}`TauCeti.Complex.realBoundaryAdjointHolomorphic r₁ r₂`: the same, with $`i z g(z)`
  real on both circles in place of $`g`.
* {forward_lean}`TauCeti.Complex.annulusRealBoundaryKernel r₁ r₂`,
  {forward_lean}`TauCeti.Complex.annulusRealBoundaryAdjointKernel r₁ r₂`: their restrictions to the
  closed annulus.
-/

public section

open Complex Set Metric Module

namespace TauCeti.Complex

/-- If {lean}`f` is holomorphic on the open annulus, continuous on the closed annulus and real on
both boundary circles, then its imaginary part is nonnegative on the closed annulus. This is the
maximum modulus principle for $`\exp(i(f))`, whose modulus is {forward_lean}`exp (-im f)`. -/
private theorem im_nonneg_of_im_eq_zero_on_annulus_boundary {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h : r₁ < r₂) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 r₂ \ closedBall 0 r₁))
    (hfc : ContinuousOn f (closedBall 0 r₂ \ ball 0 r₁))
    (hbd : ∀ z ∈ sphere (0 : ℂ) r₁ ∪ sphere 0 r₂, (f z).im = 0) {z : ℂ}
    (hz : z ∈ closedBall 0 r₂ \ ball 0 r₁) : 0 ≤ (f z).im := by
  have hnorm : ∀ w, ‖exp (I * f w)‖ = Real.exp (-(f w).im) := fun w => by
    rw [norm_exp, mul_re, I_re, I_im]
    ring_nf
  have hd : DiffContOnCl ℂ (fun w => exp (I * f w)) (ball 0 r₂ \ closedBall 0 r₁) := by
    refine ⟨(hf.const_mul I).cexp, ?_⟩
    rw [closure_ball_diff_closedBall hr₁ h]
    exact (hfc.const_mul I).cexp
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset sdiff_subset) hd (C := 1)
    (fun w hw => by
      rw [sdiff_eq] at hw
      rw [hnorm, hbd w (union_comm (sphere (0 : ℂ) r₂) _ ▸
        frontier_ball_inter_compl_closedBall_subset 0 r₁ r₂ hw), neg_zero, Real.exp_zero])
    (by rwa [closure_ball_diff_closedBall hr₁ h])
  rw [hnorm, Real.exp_le_one_iff] at hle
  linarith

/-- *Kernel of the Cauchy–Riemann operator on the annulus with real boundary values.* If {lean}`f`
is holomorphic on the open annulus {lean}`ball 0 r₂ \ closedBall 0 r₁`, continuous on the closed
annulus and real on both boundary circles, then {lean}`f` is a real constant on the closed annulus.
-/
theorem exists_eq_ofReal_of_im_eq_zero_on_annulus_boundary {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h : r₁ < r₂) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 r₂ \ closedBall 0 r₁))
    (hfc : ContinuousOn f (closedBall 0 r₂ \ ball 0 r₁))
    (hbd : ∀ z ∈ sphere (0 : ℂ) r₁ ∪ sphere 0 r₂, (f z).im = 0) :
    ∃ c : ℝ, ∀ z ∈ closedBall (0 : ℂ) r₂ \ ball 0 r₁, f z = c := by
  have hUA : ball (0 : ℂ) r₂ \ closedBall 0 r₁ ⊆ closedBall 0 r₂ \ ball 0 r₁ := by
    rw [← closure_ball_diff_closedBall hr₁ h]
    exact subset_closure
  -- the imaginary part vanishes on the closed annulus
  have him : ∀ z ∈ closedBall (0 : ℂ) r₂ \ ball 0 r₁, (f z).im = 0 := fun z hz =>
    le_antisymm
      (by
        have := im_nonneg_of_im_eq_zero_on_annulus_boundary hr₁ h hf.neg hfc.neg
          (fun w hw => by rw [Pi.neg_apply, neg_im, hbd w hw, neg_zero]) hz
        rw [Pi.neg_apply, neg_im] at this
        linarith)
      (im_nonneg_of_im_eq_zero_on_annulus_boundary hr₁ h hf hfc hbd hz)
  -- a point of the open annulus
  have hz₀ : (((r₁ + r₂) / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r₂ \ closedBall 0 r₁ := by
    rw [ball_diff_closedBall_eq_preimage, mem_preimage, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), mem_Ioo]
    constructor <;> linarith
  -- open mapping: `f` is constant on `U`
  have hU : IsOpen (ball (0 : ℂ) r₂ \ closedBall 0 r₁) := isOpen_ball.sdiff isClosed_closedBall
  obtain ⟨w, hw⟩ := (hf.analyticOnNhd hU).eq_const_of_im_eq_const (fun z hz => him z (hUA hz)) hU
    ⟨⟨_, hz₀⟩, isPreconnected_ball_diff_closedBall hr₁ r₂⟩
  have hweq : EqOn f (fun _ => w) (closedBall 0 r₂ \ ball 0 r₁) :=
    EqOn.of_subset_closure hw hfc continuousOn_const hUA
      (closure_ball_diff_closedBall hr₁ h).ge
  refine ⟨w.re, fun z hz => ?_⟩
  rw [hweq hz]
  refine Complex.ext (by simp) ?_
  rw [ofReal_im, ← hw _ hz₀, him _ (hUA hz₀)]

/-- *Adjoint kernel of the Cauchy–Riemann operator on the annulus with real boundary values.* If
{lean}`g` is holomorphic on the open annulus, continuous on the closed annulus, and $`i z g(z)` is
real on both boundary circles (the adjoint boundary condition for
$`\eta = \operatorname{conj}(g)\, d(\operatorname{conj}(z))`), then {lean}`g` is a real multiple of
$`(i z)^{-1}` on the closed annulus. -/
theorem exists_eq_mul_inv_of_im_I_mul_eq_zero_on_annulus_boundary {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h : r₁ < r₂) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 r₂ \ closedBall 0 r₁))
    (hgc : ContinuousOn g (closedBall 0 r₂ \ ball 0 r₁))
    (hbd : ∀ z ∈ sphere (0 : ℂ) r₁ ∪ sphere 0 r₂, (I * z * g z).im = 0) :
    ∃ c : ℝ, ∀ z ∈ closedBall (0 : ℂ) r₂ \ ball 0 r₁, g z = c * (I * z)⁻¹ := by
  obtain ⟨c, hc⟩ := exists_eq_ofReal_of_im_eq_zero_on_annulus_boundary (f := fun z => I * z * g z)
    hr₁.le h ((differentiableOn_id.const_mul I).mul hg) ((continuousOn_id.const_mul I).mul hgc) hbd
  refine ⟨c, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [mem_sdiff, mem_ball_zero_iff, norm_zero] at hz
    exact hz.2 hr₁
  rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero I_ne_zero hz0), ← hc z hz]
  ring

/-- The real subspace of functions $`\mathbb{C} \to \mathbb{C}` that are holomorphic on the open
annulus {lean}`ball 0 r₂ \ closedBall 0 r₁`, continuous on the closed annulus, and real on both
boundary circles: before restriction to the annulus, the kernel of
$`\partial/\partial(\operatorname{conj}(z))` with the totally real boundary condition $`\mathbb{R}`.
-/
noncomputable def realBoundaryHolomorphic (r₁ r₂ : ℝ) : Submodule ℝ (ℂ → ℂ) where
  carrier := {f | DifferentiableOn ℂ f (ball 0 r₂ \ closedBall 0 r₁) ∧
    ContinuousOn f (closedBall 0 r₂ \ ball 0 r₁) ∧
    ∀ z ∈ sphere (0 : ℂ) r₁ ∪ sphere 0 r₂, (f z).im = 0}
  zero_mem' := ⟨differentiableOn_const 0, continuousOn_const, fun _ _ => zero_im⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun z hz => by
    rw [Pi.add_apply, add_im, hf.2.2 z hz, hg.2.2 z hz, add_zero]⟩
  smul_mem' := fun c f hf => by
    have hsmul : c • f = fun z => (c : ℂ) * f z := funext fun z => by
      rw [Pi.smul_apply, real_smul]
    rw [hsmul]
    exact ⟨hf.1.const_mul _, hf.2.1.const_mul _, fun z hz => by
      rw [im_ofReal_mul, hf.2.2 z hz, mul_zero]⟩

/-- Membership in {name}`realBoundaryHolomorphic` unfolds to its three defining conditions. -/
@[simp]
theorem mem_realBoundaryHolomorphic {r₁ r₂ : ℝ} {f : ℂ → ℂ} :
    f ∈ realBoundaryHolomorphic r₁ r₂ ↔
      DifferentiableOn ℂ f (ball 0 r₂ \ closedBall 0 r₁) ∧
        ContinuousOn f (closedBall 0 r₂ \ ball 0 r₁) ∧
          ∀ z ∈ sphere (0 : ℂ) r₁ ∪ sphere 0 r₂, (f z).im = 0 :=
  Iff.rfl

/-- The real subspace of functions $`g : \mathbb{C} \to \mathbb{C}` that are holomorphic on the open
annulus, continuous on the closed annulus, and satisfy the adjoint boundary condition that
$`i z g(z)` is real on both boundary circles: before restriction to the annulus, the kernel of the
formal adjoint of $`\partial/\partial(\operatorname{conj}(z))`, through
$`\eta = \operatorname{conj}(g)\, d(\operatorname{conj}(z))`. -/
noncomputable def realBoundaryAdjointHolomorphic (r₁ r₂ : ℝ) : Submodule ℝ (ℂ → ℂ) where
  carrier := {g | DifferentiableOn ℂ g (ball 0 r₂ \ closedBall 0 r₁) ∧
    ContinuousOn g (closedBall 0 r₂ \ ball 0 r₁) ∧
    ∀ z ∈ sphere (0 : ℂ) r₁ ∪ sphere 0 r₂, (I * z * g z).im = 0}
  zero_mem' := ⟨differentiableOn_const 0, continuousOn_const, fun _ _ => by
    rw [Pi.zero_apply, mul_zero, zero_im]⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun z hz => by
    rw [Pi.add_apply, mul_add, add_im, hf.2.2 z hz, hg.2.2 z hz, add_zero]⟩
  smul_mem' := fun c f hf => by
    have hsmul : c • f = fun z => (c : ℂ) * f z := funext fun z => by
      rw [Pi.smul_apply, real_smul]
    rw [hsmul]
    exact ⟨hf.1.const_mul _, hf.2.1.const_mul _, fun z hz => by
      rw [mul_left_comm, im_ofReal_mul, hf.2.2 z hz, mul_zero]⟩

/-- Membership in {name}`realBoundaryAdjointHolomorphic` unfolds to its three defining conditions.
-/
@[simp]
theorem mem_realBoundaryAdjointHolomorphic {r₁ r₂ : ℝ} {g : ℂ → ℂ} :
    g ∈ realBoundaryAdjointHolomorphic r₁ r₂ ↔
      DifferentiableOn ℂ g (ball 0 r₂ \ closedBall 0 r₁) ∧
        ContinuousOn g (closedBall 0 r₂ \ ball 0 r₁) ∧
          ∀ z ∈ sphere (0 : ℂ) r₁ ∪ sphere 0 r₂, (I * z * g z).im = 0 :=
  Iff.rfl

/-- The kernel of the Cauchy–Riemann operator $`\partial/\partial(\operatorname{conj}(z))` on the
closed annulus with real boundary values on both circles: the restrictions to
{lean}`closedBall 0 r₂ \ ball 0 r₁` of {lean}`realBoundaryHolomorphic r₁ r₂`. -/
noncomputable def annulusRealBoundaryKernel (r₁ r₂ : ℝ) :
    Submodule ℝ (↥(closedBall (0 : ℂ) r₂ \ ball 0 r₁) → ℂ) :=
  (realBoundaryHolomorphic r₁ r₂).map (LinearMap.funLeft ℝ ℂ Subtype.val)

/-- The kernel of the formal adjoint of the Cauchy–Riemann operator
$`\partial/\partial(\operatorname{conj}(z))` on the closed annulus with real boundary values on both
circles: the restrictions to {lean}`closedBall 0 r₂ \ ball 0 r₁` of
{lean}`realBoundaryAdjointHolomorphic r₁ r₂`. -/
noncomputable def annulusRealBoundaryAdjointKernel (r₁ r₂ : ℝ) :
    Submodule ℝ (↥(closedBall (0 : ℂ) r₂ \ ball 0 r₁) → ℂ) :=
  (realBoundaryAdjointHolomorphic r₁ r₂).map (LinearMap.funLeft ℝ ℂ Subtype.val)

/-- A function on the closed annulus lies in {name}`annulusRealBoundaryKernel` exactly when it is
the restriction of a function in {name}`realBoundaryHolomorphic`. -/
theorem mem_annulusRealBoundaryKernel_iff {r₁ r₂ : ℝ}
    {f : ↥(closedBall (0 : ℂ) r₂ \ ball 0 r₁) → ℂ} :
    f ∈ annulusRealBoundaryKernel r₁ r₂ ↔
      ∃ F ∈ realBoundaryHolomorphic r₁ r₂,
        ∀ z : ↥(closedBall (0 : ℂ) r₂ \ ball 0 r₁), F z = f z :=
  Submodule.mem_map.trans <| exists_congr fun _ => and_congr_right fun _ => funext_iff

/-- A function on the closed annulus lies in {name}`annulusRealBoundaryAdjointKernel` exactly when
it is the restriction of a function in {name}`realBoundaryAdjointHolomorphic`. -/
theorem mem_annulusRealBoundaryAdjointKernel_iff {r₁ r₂ : ℝ}
    {g : ↥(closedBall (0 : ℂ) r₂ \ ball 0 r₁) → ℂ} :
    g ∈ annulusRealBoundaryAdjointKernel r₁ r₂ ↔
      ∃ G ∈ realBoundaryAdjointHolomorphic r₁ r₂,
        ∀ z : ↥(closedBall (0 : ℂ) r₂ \ ball 0 r₁), G z = g z :=
  Submodule.mem_map.trans <| exists_congr fun _ => and_congr_right fun _ => funext_iff

/-- The annulus kernel with real boundary values is the line of real constants. -/
theorem annulusRealBoundaryKernel_eq_span {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    annulusRealBoundaryKernel r₁ r₂ = ℝ ∙ fun _ => 1 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, ⟨hf, hfc, hbd⟩, rfl⟩
    obtain ⟨c, hc⟩ := exists_eq_ofReal_of_im_eq_zero_on_annulus_boundary hr₁ h hf hfc hbd
    refine Submodule.mem_span_singleton.2 ⟨c, funext fun z => ?_⟩
    rw [Pi.smul_apply, real_smul, mul_one, LinearMap.funLeft_apply, hc z z.property]
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 ⟨fun _ => 1, ?_, rfl⟩
    exact ⟨differentiableOn_const 1, continuousOn_const, fun _ _ => one_im⟩

/-- The annulus adjoint kernel with real boundary values is the real line spanned by
$`z \mapsto (i z)^{-1}`. -/
theorem annulusRealBoundaryAdjointKernel_eq_span {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂) :
    annulusRealBoundaryAdjointKernel r₁ r₂ =
      ℝ ∙ fun z : ↥(closedBall (0 : ℂ) r₂ \ ball 0 r₁) => (I * z)⁻¹ := by
  have hne : ∀ z ∈ closedBall (0 : ℂ) r₂ \ ball 0 r₁, z ≠ 0 := by
    rintro z hz rfl
    simp only [mem_sdiff, mem_ball_zero_iff, norm_zero] at hz
    exact hz.2 hr₁
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, ⟨hg, hgc, hbd⟩, rfl⟩
    obtain ⟨c, hc⟩ := exists_eq_mul_inv_of_im_I_mul_eq_zero_on_annulus_boundary hr₁ h hg hgc hbd
    refine Submodule.mem_span_singleton.2 ⟨c, funext fun z => ?_⟩
    rw [Pi.smul_apply, real_smul, LinearMap.funLeft_apply, hc z z.property]
  · refine (Submodule.span_singleton_le_iff_mem _ _).2 ⟨fun z => (I * z)⁻¹, ?_, rfl⟩
    have hU : ∀ z ∈ ball (0 : ℂ) r₂ \ closedBall 0 r₁, I * z ≠ 0 := fun z hz =>
      mul_ne_zero I_ne_zero (hne z (by
        rw [← closure_ball_diff_closedBall hr₁.le h]
        exact subset_closure hz))
    refine ⟨(differentiableOn_id.const_mul I).inv hU,
      (continuousOn_id.const_mul I).inv₀ fun z hz => mul_ne_zero I_ne_zero (hne z hz),
      fun z hz => ?_⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      rcases hz with hz | hz <;>
        simp only [mem_sphere_zero_iff_norm, norm_zero] at hz <;> linarith
    rw [mul_inv_cancel₀ (mul_ne_zero I_ne_zero hz0), one_im]

/-- The annulus kernel with real boundary values has real dimension $`1`. -/
theorem finrank_annulusRealBoundaryKernel {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    finrank ℝ (annulusRealBoundaryKernel r₁ r₂) = 1 := by
  rw [annulusRealBoundaryKernel_eq_span hr₁ h]
  refine finrank_span_singleton fun h0 => ?_
  have hz : (r₁ : ℂ) ∈ closedBall (0 : ℂ) r₂ \ ball 0 r₁ := by
    rw [closedBall_diff_ball_eq_preimage, mem_preimage, norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr₁]
    exact ⟨le_rfl, h.le⟩
  simpa using congrFun h0 ⟨_, hz⟩

/-- The annulus adjoint kernel with real boundary values has real dimension $`1`. -/
theorem finrank_annulusRealBoundaryAdjointKernel {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂) :
    finrank ℝ (annulusRealBoundaryAdjointKernel r₁ r₂) = 1 := by
  rw [annulusRealBoundaryAdjointKernel_eq_span hr₁ h]
  refine finrank_span_singleton fun h0 => ?_
  have hz : (r₁ : ℂ) ∈ closedBall (0 : ℂ) r₂ \ ball 0 r₁ := by
    rw [closedBall_diff_ball_eq_preimage, mem_preimage, norm_real, Real.norm_eq_abs,
      abs_of_pos hr₁]
    exact ⟨le_rfl, h.le⟩
  have := congrFun h0 ⟨_, hz⟩
  simp only [Pi.zero_apply, inv_eq_zero, mul_eq_zero, I_ne_zero, ofReal_eq_zero, false_or]
    at this
  exact hr₁.ne' this

/-- The index of the Cauchy–Riemann operator on the annulus with real boundary values on both
circles is $`0`, the value $`\chi + \mu = 0 + 0` predicted by Riemann–Roch: kernel and adjoint
kernel are both real lines. -/
theorem annulusRealBoundary_index_eq_zero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ < r₂) :
    (finrank ℝ (annulusRealBoundaryKernel r₁ r₂) : ℤ) -
      finrank ℝ (annulusRealBoundaryAdjointKernel r₁ r₂) = 0 := by
  rw [finrank_annulusRealBoundaryKernel hr₁.le h, finrank_annulusRealBoundaryAdjointKernel hr₁ h,
    sub_self]

end TauCeti.Complex
