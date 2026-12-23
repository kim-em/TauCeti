/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Complexification
public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ToLp
public import TauCeti.MeasureTheory.Function.Lp.RCLike
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex interpolation of real Lebesgue spaces

Calderón's complex method interpolates a couple of real Banach spaces through complex endpoints
$`Y_0 \supseteq X_0`, $`Y_1 \supseteq X_1`: the interpolation space is the closure of
$`X_0 \cap X_1` in $`[Y_0, Y_1]_{\theta}`
({name}`TauCeti.CompatibleCouple.ComplexMethodSpace.realInterClosure`). For the real Lebesgue couple
$`(L^{p_0}(\mu; \mathbb{R}), L^{p_1}(\mu; \mathbb{R}))` the natural complex endpoints are the
complex Lebesgue spaces $`L^{p_j}(\mu; \mathbb{C})` with their usual norms, a real function being
viewed as a complex one. The resulting real subspace of
$`[L^{p_0}(\mu; \mathbb{C}), L^{p_1}(\mu; \mathbb{C})]_{\theta}` is
{forward}`TauCeti.CompatibleCouple.realLebesgueComplexMethod`, applied to $`\mu`, $`p_0`, $`p_1`
and $`\theta`.

On a σ-finite measure space, for $`1 \le p_0, p_1 \le \infty`, $`0 < \theta < 1` and
$`1 / p = (1 - \theta) / p_0 + \theta / p_1`, this space is the real Lebesgue space
$`L^p(\mu; \mathbb{R})` with equal norms. Under Calderón's identification
$`[L^{p_0}(\mu; \mathbb{C}), L^{p_1}(\mu; \mathbb{C})]_{\theta} \simeq L^p(\mu; \mathbb{C})`
({name}`TauCeti.CompatibleCouple.lebesgueComplexMethodEquiv`), its elements are exactly the almost
everywhere real-valued functions
({forward}`TauCeti.CompatibleCouple.mem_realLebesgueComplexMethod_iff`). The isometry
{forward}`TauCeti.CompatibleCouple.realLebesgueComplexMethodEquiv` takes such an element to its real
part, and it restricts on $`L^{p_0}(\mu; \mathbb{R}) \cap L^{p_1}(\mu; \mathbb{R})` to the identity
on functions.

The real-valued elements form a closed subspace, because the real functions form a complete subspace
of $`L^p(\mu; \mathbb{C})`. It contains the image of the real intersection, and conversely the real
intersection is dense in $`L^p(\mu; \mathbb{R})`: for $`p < \infty` it contains the simple functions
of $`L^p`, and for $`p = \infty`, that is $`p_0 = p_1 = \infty`, it is all of
$`L^{\infty}(\mu; \mathbb{R})`.

## Main declarations

* {forward}`TauCeti.CompatibleCouple.realLebesgueComplexMethod`: the complex interpolation space of
  the real Lebesgue couple, inside the complex interpolation space of the complex Lebesgue couple.
* {forward}`TauCeti.CompatibleCouple.mem_realLebesgueComplexMethod_iff`: its elements are the
  real-valued functions.
* {forward}`TauCeti.CompatibleCouple.realLebesgueComplexMethodEquiv`: its isometric identification
  with $`L^p(\mu; \mathbb{R})`.

## References

* A.-P. Calderón, _Intermediate spaces and interpolation, the complex method_, Studia Math. 24
  (1964), 113–190.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Springer, 2016, Appendix C.2 (complex interpolation of real Banach couples).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p₀ p₁ p : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- The inclusions $`L^{p_0}(\mu; \mathbb{R}) \to L^{p_0}(\mu; \mathbb{C})` and
$`L^{p_1}(\mu; \mathbb{R}) \to L^{p_1}(\mu; \mathbb{C})` agree on
$`L^{p_0}(\mu; \mathbb{R}) \cap L^{p_1}(\mu; \mathbb{R})`. -/
theorem lebesgue_embed₀_ofRealCLM_interFst (x : (lebesgue ℝ ℝ μ p₀ p₁).inter) :
    (lebesgue ℂ ℂ μ p₀ p₁).embed₀ (Lp.ofRealCLM p₀ μ ((lebesgue ℝ ℝ μ p₀ p₁).interFst x)) =
      (lebesgue ℂ ℂ μ p₀ p₁).embed₁ (Lp.ofRealCLM p₁ μ ((lebesgue ℝ ℝ μ p₀ p₁).interSnd x)) := by
  rw [lebesgue_embed₀, lebesgue_embed₁, L1AddLinfty.ofLp_eq_ofLp_iff, Lp.ofRealCLM_apply,
    Lp.ofRealCLM_apply]
  filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) ((lebesgue ℝ ℝ μ p₀ p₁).interFst x),
    Lp.coeFn_ofRealLI (𝕜 := ℂ) ((lebesgue ℝ ℝ μ p₀ p₁).interSnd x),
    mem_lebesgue_inter_iff.1 x.property] with s h₀ h₁ hx
  rw [h₀, h₁, interFst_apply, interSnd_apply, hx]

variable (μ p₀ p₁) in
/-- The complex interpolation space $`[L^{p_0}(\mu; \mathbb{R}), L^{p_1}(\mu; \mathbb{R})]_{\theta}`
of the real Lebesgue couple: the closure of
$`L^{p_0}(\mu; \mathbb{R}) \cap L^{p_1}(\mu; \mathbb{R})` in the complex interpolation space
$`[L^{p_0}(\mu; \mathbb{C}), L^{p_1}(\mu; \mathbb{C})]_{\theta}` of the complex Lebesgue couple,
with the inherited norm. -/
abbrev realLebesgueComplexMethod (θ : ℝ) :
    Submodule ℝ ((lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ) :=
  ComplexMethodSpace.realInterClosure θ (Lp.ofRealCLM p₀ μ) (Lp.ofRealCLM p₁ μ)
    lebesgue_embed₀_ofRealCLM_interFst

variable [SigmaFinite μ] [Fact (1 ≤ p)] {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)

/-- A real function of $`L^p(\mu; \mathbb{R})`, as an element of
$`[L^{p_0}(\mu; \mathbb{C}), L^{p_1}(\mu; \mathbb{C})]_{\theta}` through Calderón's identification.
-/
private def lpToComplexMethod :
    Lp ℝ p μ →ₗᵢ[ℝ] (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ :=
  -- the real structure of `L^p(μ; ℂ)` in which `Lp.ofRealCLM` is real-linear
  letI : Module ℝ (Lp ℂ p μ) := NormedSpace.complexToReal.toModule
  { toLinearMap := ((lebesgueComplexMethodEquiv hθ hp).symm.toLinearEquiv.toLinearMap
      |>.restrictScalars ℝ).comp (Lp.ofRealCLM p μ).toLinearMap
    norm_map' f := by simp }

private theorem lebesgueComplexMethodEquiv_lpToComplexMethod (f : Lp ℝ p μ) :
    lebesgueComplexMethodEquiv hθ hp (lpToComplexMethod hθ hp f) = Lp.ofRealLI ℂ p μ f := by
  simp [lpToComplexMethod]

/-- The elements of $`[L^{p_0}(\mu; \mathbb{C}), L^{p_1}(\mu; \mathbb{C})]_{\theta}` that are real
functions are those of $`L^p(\mu; \mathbb{R})`. -/
private theorem mem_range_lpToComplexMethod_iff
    {u : (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ} :
    u ∈ LinearMap.range (lpToComplexMethod hθ hp).toLinearMap ↔
      ∀ᵐ s ∂μ, (lebesgueComplexMethodEquiv hθ hp u s).im = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [LinearIsometry.coe_toLinearMap, lebesgueComplexMethodEquiv_lpToComplexMethod]
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) f] with s hs
    rw [hs, ← RCLike.im_to_complex, RCLike.ofReal_im]
  · intro hu
    refine ⟨Lp.reCLM ℂ p μ (lebesgueComplexMethodEquiv hθ hp u), ?_⟩
    rw [LinearIsometry.coe_toLinearMap, ← (lebesgueComplexMethodEquiv hθ hp).injective.eq_iff,
      lebesgueComplexMethodEquiv_lpToComplexMethod]
    refine Lp.ext ?_
    filter_upwards
      [Lp.coeFn_ofRealLI (𝕜 := ℂ) (Lp.reCLM ℂ p μ (lebesgueComplexMethodEquiv hθ hp u)),
      Lp.coeFn_reCLM (lebesgueComplexMethodEquiv hθ hp u), hu] with s h₁ h₂ hs
    rw [h₁, h₂]
    exact RCLike.ext (RCLike.ofReal_re _) (by rw [RCLike.ofReal_im, RCLike.im_to_complex, hs])

/-- Under Calderón's identification, an element of the real intersection is the same function,
viewed as a complex one. -/
private theorem coeFn_lebesgueComplexMethodEquiv_ofInter (x : (lebesgue ℝ ℝ μ p₀ p₁).inter) :
    ⇑(lebesgueComplexMethodEquiv hθ hp (ComplexMethodSpace.ofInter θ
        (interOfReal _ _ lebesgue_embed₀_ofRealCLM_interFst x))) =ᵐ[μ]
      fun s ↦ (((lebesgue ℝ ℝ μ p₀ p₁).interFst x s : ℝ) : ℂ) := by
  have h : (L1AddLinfty.ofLp (lebesgueComplexMethodEquiv hθ hp (ComplexMethodSpace.ofInter θ
        (interOfReal _ _ lebesgue_embed₀_ofRealCLM_interFst x))) : L1AddLinfty ℂ ℂ μ) =
      L1AddLinfty.ofLp (Lp.ofRealLI ℂ p₀ μ ((lebesgue ℝ ℝ μ p₀ p₁).interFst x)) := by
    rw [lebesgueComplexMethodEquiv_apply, ComplexMethodSpace.ofLp_lebesgueToLp,
      ComplexMethodSpace.toSum_ofInter (Ioo_subset_Icc_self hθ), sumSpaceEmbed_fstToSum,
      interFst_interOfReal, lebesgue_embed₀, Lp.ofRealCLM_apply]
  exact (L1AddLinfty.ofLp_eq_ofLp_iff.1 h).trans (Lp.coeFn_ofRealLI (𝕜 := ℂ) _)

/-- A real function that agrees with an element of the real intersection is that element. -/
private theorem lpToComplexMethod_eq_ofInter {f : Lp ℝ p μ} {x : (lebesgue ℝ ℝ μ p₀ p₁).inter}
    (hfx : ⇑f =ᵐ[μ] (lebesgue ℝ ℝ μ p₀ p₁).interFst x) :
    lpToComplexMethod hθ hp f = ComplexMethodSpace.ofInter θ
      (interOfReal _ _ lebesgue_embed₀_ofRealCLM_interFst x) := by
  rw [← (lebesgueComplexMethodEquiv hθ hp).injective.eq_iff,
    lebesgueComplexMethodEquiv_lpToComplexMethod]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) f, coeFn_lebesgueComplexMethodEquiv_ofInter hθ hp x,
    hfx] with s h₁ h₂ hs
  rw [h₁, h₂, hs, RCLike.ofReal_eq_complex_ofReal]

omit [SigmaFinite μ] in
include hθ hp in
/-- The real functions of $`L^p(\mu; \mathbb{R})` that lie in
$`L^{p_0}(\mu; \mathbb{R}) \cap L^{p_1}(\mu; \mathbb{R})` are dense in $`L^p(\mu; \mathbb{R})`: for
$`p < \infty` they contain the simple functions, and for $`p = \infty` they are everything, since
then $`p_0 = p_1 = \infty`. -/
private theorem dense_setOf_ae_eq_interFst :
    Dense {f : Lp ℝ p μ | ∃ x : (lebesgue ℝ ℝ μ p₀ p₁).inter,
      ⇑f =ᵐ[μ] (lebesgue ℝ ℝ μ p₀ p₁).interFst x} := by
  by_cases hp_top : p = ∞
  · obtain ⟨rfl, rfl⟩ := (eq_top_iff_of_inv_eq hθ hp).1 hp_top
    subst hp_top
    refine dense_univ.mono fun f _ ↦ ⟨⟨(f, f), mem_lebesgue_inter_iff.2 .rfl⟩, ?_⟩
    rw [interFst_apply]
  refine (Lp.simpleFunc.denseRange hp_top).mono ?_
  rintro _ ⟨g, rfl⟩
  have h₀ := Lp.simpleFunc.memLp_of_ne_top hp_top p₀ g
  have h₁ := Lp.simpleFunc.memLp_of_ne_top hp_top p₁ g
  refine ⟨⟨(h₀.toLp _, h₁.toLp _),
    mem_lebesgue_inter_iff.2 (h₀.coeFn_toLp.trans h₁.coeFn_toLp.symm)⟩, ?_⟩
  rw [interFst_apply]
  exact h₀.coeFn_toLp.symm

/-- The complex interpolation space of the real Lebesgue couple consists of the real functions of
$`L^p(\mu; \mathbb{R})`: it is closed and contains the real intersection, which is dense in
$`L^p(\mu; \mathbb{R})`. -/
private theorem realLebesgueComplexMethod_eq_range :
    realLebesgueComplexMethod μ p₀ p₁ θ =
      LinearMap.range (lpToComplexMethod hθ hp).toLinearMap := by
  refine le_antisymm ((ComplexMethodSpace.realInterClosure_le_iff θ _ _ _ ?_).2 fun x ↦ ?_) ?_
  · exact (lpToComplexMethod hθ hp).isometry.isClosedEmbedding.isClosed_range
  · refine (mem_range_lpToComplexMethod_iff hθ hp).2 ?_
    filter_upwards [coeFn_lebesgueComplexMethodEquiv_ofInter hθ hp x] with s hs
    rw [hs, Complex.ofReal_im]
  · rintro _ ⟨f, rfl⟩
    refine (ComplexMethodSpace.isClosed_realInterClosure θ _ _ _).closure_subset
      (map_mem_closure (lpToComplexMethod hθ hp).continuous (dense_setOf_ae_eq_interFst hθ hp f)
        fun g ⟨x, hgx⟩ ↦ ?_)
    rw [SetLike.mem_coe, LinearIsometry.coe_toLinearMap, lpToComplexMethod_eq_ofInter hθ hp hgx]
    exact ComplexMethodSpace.ofInter_interOfReal_mem_realInterClosure θ _ _ _ x

include hθ hp in
/-- *Complex interpolation of real Lebesgue spaces.* On a σ-finite measure space, for
$`1 \le p_0, p_1 \le \infty`, $`0 < \theta < 1` and $`1 / p = (1 - \theta) / p_0 + \theta / p_1`,
the complex interpolation space $`[L^{p_0}(\mu; \mathbb{R}), L^{p_1}(\mu; \mathbb{R})]_{\theta}`,
taken inside $`[L^{p_0}(\mu; \mathbb{C}), L^{p_1}(\mu; \mathbb{C})]_{\theta}`, is
$`L^p(\mu; \mathbb{R})` with equal norms. An element is sent to the real function that Calderón's
identification {name}`lebesgueComplexMethodEquiv` gives
({forward}`ofRealLI_realLebesgueComplexMethodEquiv`). -/
def realLebesgueComplexMethodEquiv : realLebesgueComplexMethod μ p₀ p₁ θ ≃ₗᵢ[ℝ] Lp ℝ p μ :=
  (LinearIsometryEquiv.ofEq _ _ (realLebesgueComplexMethod_eq_range hθ hp)).trans
    (lpToComplexMethod hθ hp).equivRange.symm

private theorem lpToComplexMethod_realLebesgueComplexMethodEquiv
    (u : realLebesgueComplexMethod μ p₀ p₁ θ) :
    lpToComplexMethod hθ hp (realLebesgueComplexMethodEquiv hθ hp u) = u := by
  rw [realLebesgueComplexMethodEquiv, LinearIsometryEquiv.trans_apply,
    ← LinearIsometry.equivRange_apply_coe, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.coe_ofEq_apply]

/-- The identification of $`[L^{p_0}(\mu; \mathbb{R}), L^{p_1}(\mu; \mathbb{R})]_{\theta}` with
$`L^p(\mu; \mathbb{R})` agrees with Calderón's identification of
$`[L^{p_0}(\mu; \mathbb{C}), L^{p_1}(\mu; \mathbb{C})]_{\theta}` with $`L^p(\mu; \mathbb{C})`: the
real function an element is sent to, viewed as a complex one, is the function Calderón's
identification gives. -/
@[simp]
theorem ofRealLI_realLebesgueComplexMethodEquiv (u : realLebesgueComplexMethod μ p₀ p₁ θ) :
    Lp.ofRealLI ℂ p μ (realLebesgueComplexMethodEquiv hθ hp u) =
      lebesgueComplexMethodEquiv hθ hp u := by
  rw [← lebesgueComplexMethodEquiv_lpToComplexMethod hθ hp,
    lpToComplexMethod_realLebesgueComplexMethodEquiv]

/-- The inverse of {name}`realLebesgueComplexMethodEquiv` views a real function as a complex one and
applies the inverse of Calderón's identification. -/
@[simp]
theorem coe_realLebesgueComplexMethodEquiv_symm_apply (f : Lp ℝ p μ) :
    ((realLebesgueComplexMethodEquiv hθ hp).symm f :
        (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ) =
      (lebesgueComplexMethodEquiv hθ hp).symm (Lp.ofRealLI ℂ p μ f) := by
  rw [LinearIsometryEquiv.eq_symm_apply, ← ofRealLI_realLebesgueComplexMethodEquiv,
    LinearIsometryEquiv.apply_symm_apply]

/-- *Elements of the complex interpolation space of the real Lebesgue couple.* An element of
$`[L^{p_0}(\mu; \mathbb{C}), L^{p_1}(\mu; \mathbb{C})]_{\theta}` lies in
$`[L^{p_0}(\mu; \mathbb{R}), L^{p_1}(\mu; \mathbb{R})]_{\theta}` exactly when the function of
$`L^p(\mu; \mathbb{C})` that Calderón's identification gives is almost everywhere real. -/
theorem mem_realLebesgueComplexMethod_iff {u : (lebesgue ℂ ℂ μ p₀ p₁).ComplexMethodSpace θ} :
    u ∈ realLebesgueComplexMethod μ p₀ p₁ θ ↔
      ∀ᵐ s ∂μ, (lebesgueComplexMethodEquiv hθ hp u s).im = 0 := by
  rw [realLebesgueComplexMethod_eq_range hθ hp, mem_range_lpToComplexMethod_iff]

/-- On $`L^{p_0}(\mu; \mathbb{R}) \cap L^{p_1}(\mu; \mathbb{R})`, the identification of
$`[L^{p_0}(\mu; \mathbb{R}), L^{p_1}(\mu; \mathbb{R})]_{\theta}` with $`L^p(\mu; \mathbb{R})` is the
identity on functions. -/
theorem coeFn_realLebesgueComplexMethodEquiv_interToRealInterClosure
    (x : (lebesgue ℝ ℝ μ p₀ p₁).inter) :
    ⇑(realLebesgueComplexMethodEquiv hθ hp
        (ComplexMethodSpace.interToRealInterClosure θ _ _ _ x)) =ᵐ[μ]
      (lebesgue ℝ ℝ μ p₀ p₁).interFst x := by
  have h := coeFn_lebesgueComplexMethodEquiv_ofInter hθ hp x
  rw [← ComplexMethodSpace.coe_interToRealInterClosure θ _ _ lebesgue_embed₀_ofRealCLM_interFst,
    ← ofRealLI_realLebesgueComplexMethodEquiv] at h
  filter_upwards [Lp.coeFn_ofRealLI (𝕜 := ℂ) (realLebesgueComplexMethodEquiv hθ hp
    (ComplexMethodSpace.interToRealInterClosure θ _ _ _ x)), h] with s h₁ h₂
  exact (RCLike.ofReal_inj (K := ℂ)).1 (h₁.symm.trans h₂)

end TauCeti.CompatibleCouple
