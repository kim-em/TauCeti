/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.W1p
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.Compact
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Composition with a nonlinear map in the Sobolev spaces $`W^{1,p}` of the strip, for $`p > 2`

Let $`f : V \to W` be a $`C^1` map between real normed spaces, with $`V` finite-dimensional and
$`f(0) = 0`. The jet of the composition $`f \circ \xi` of a section $`\xi` over the strip
$`\mathbb{R} \times [0, 1]` is given by the chain rule ({name}`TauCeti.StripSobolev.jet_comp`): in
terms of the jet $`a = (\xi, \xi_s, \xi_t)` it is

$`\operatorname{jetComp}(f, a) = (f(\xi), Df(\xi)\,\xi_s, Df(\xi)\,\xi_t)`.

Applied pointwise to an $`L^p` jet $`x`, this gives {name}`TauCeti.StripSobolev.jetCompLp` applied
to $`f` and $`x`. Each component of the chain rule is a derivative of $`f`, evaluated at the value
$`\xi`, applied to a component of the jet; so a bound on the values in the supremum norm bounds the
composition in $`W^{1,p}`. For a space $`S` of sections whose elements are bounded on the strip by a
constant times the $`L^p` norms of their jets, the values of every element of the closure
$`\operatorname{jetClosure}(p, S)` obey the same bound
({name}`TauCeti.StripSobolev.ae_norm_fst_le_of_mem_jetClosure`), so they lie in a fixed closed ball
of $`V`, on which $`Df` is bounded and uniformly continuous. Hence, on
$`\operatorname{jetClosure}(p, S)`:

* {name (full := TauCeti.StripSobolev.jetCompLp)}`jetCompLp` applied to $`f` and $`x` is the chain
  rule applied to $`x` almost everywhere ({forward}`TauCeti.StripSobolev.coeFn_jetCompLp`);
* for every radius $`r` there is one constant $`L` with
  $`\|\operatorname{jetCompLp}(f, x)\| \le L \|x\|` whenever $`\|x\| \le r`
  ({forward}`TauCeti.StripSobolev.exists_norm_jetCompLp_le`); since the norm of
  $`\operatorname{jetClosure}(p, S)` is translation invariant, this constant is uniform along the
  strip;
* $`x \mapsto \operatorname{jetCompLp}(f, x)` is continuous
  ({forward}`TauCeti.StripSobolev.continuous_jetCompLp`);
* on the jet of an element $`\xi` of $`S` it is the jet of $`f \circ \xi`
  ({forward}`TauCeti.StripSobolev.jetCompLp_jetLp`), so when $`f` maps $`S` into a space $`T` of
  sections, it maps $`\operatorname{jetClosure}(p, S)` into $`\operatorname{jetClosure}(p, T)`
  ({forward}`TauCeti.StripSobolev.jetCompLp_mem_jetClosure`);
* it commutes with translation along the strip
  ({forward}`TauCeti.StripSobolev.translateLp_jetCompLp`).

For the strip with boundary conditions, a $`C^2` map $`f` with $`f(0) = 0` mapping the subspaces
$`F_0` and $`F_1` of $`V` into the subspaces $`G_0` and $`G_1` of $`W` maps the test sections with
boundary values in $`F_0`, $`F_1` to test sections with boundary values in $`G_0`, $`G_1`
({forward}`TauCeti.StripSobolev.comp_mem_testSection`); the subspaces are not required to be
preserved linearly, only as sets. For $`2 < p < \infty`, Morrey's estimate
({name}`TauCeti.StripSobolev.exists_ae_norm_le_mul_norm_toW1p`) supplies the bound on the values, so
composition with $`f` is a continuous map

$`\operatorname{compW1p}(f, \ldots) : W^{1,p}_F(\mathbb{R} \times [0, 1], V) \to W^{1,p}_G(\mathbb{R} \times [0, 1], W)`.

It extends $`\xi \mapsto f \circ \xi` on test sections
({forward}`TauCeti.StripSobolev.compW1p_toW1p`), the continuous representative of
{name (full := TauCeti.StripSobolev.compW1p)}`compW1p` applied to $`f`, …, $`x` is $`f` composed
with that of $`x` ({forward}`TauCeti.StripSobolev.continuousValue_compW1p`), it commutes with
translation along the strip ({forward}`TauCeti.StripSobolev.translate_compW1p`), and composition
with $`g` after $`f` is composition with $`g \circ f`
({forward}`TauCeti.StripSobolev.compW1p_compW1p`), composition with the identity being the identity
({forward}`TauCeti.StripSobolev.compW1p_id`). So for a $`C^2` diffeomorphism $`f` of $`V` fixing
$`0`, with $`f` and its inverse both preserving the boundary subspaces, composition with $`f` and
with its inverse are mutually inverse continuous maps of $`W^{1,p}_F(\mathbb{R} \times [0, 1], V)`.

The regularity $`C^2` is what makes $`f \circ \xi` a test section; on the closures the proofs only
use that $`f` is $`C^1`. The local Sobolev classes of planar sets have the corresponding qualitative
chain rule
({name (scope := "TauCeti.Analysis.Sobolev.Local.ChainRule")}`TauCeti.MemWkpLoc.contDiff_comp`);
here composition is a continuous map between the global spaces of the strip, with their boundary
conditions and translation-invariant norms.

## References

* D. Gilbarg and N. S. Trudinger, _Elliptic partial differential equations of second order_,
  Lemma 7.5, on the chain rule in $`W^{1,p}`.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Appendix B.1,
  on the Sobolev embedding $`W^{1,p} \subset C^0` for $`p > 2` on surfaces and composition with
  smooth maps.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric unitInterval
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {f : V → W} {p : ℝ≥0∞}

/-! ### The chain rule on $`L^p` jets -/

open scoped Classical in
variable (f) in
/-- The chain rule {lean}`TauCeti.StripSobolev.jetComp f` applied pointwise to an $`L^p` jet
$`x = (\xi, \xi_s, \xi_t)` of the strip: the class of $`(f(\xi), Df(\xi)\,\xi_s, Df(\xi)\,\xi_t)` in
$`L^p(\mathbb{R} \times [0, 1], W \times W \times W)` when it lies in $`L^p`, and $`0` otherwise. On
the closure of the jets of a space of sections bounded on the strip by their $`L^p` jets, it is
always the chain rule applied to the jet ({forward}`TauCeti.StripSobolev.coeFn_jetCompLp`), and on
the jet of a section $`\xi` it is the jet of $`f \circ \xi`
({forward}`TauCeti.StripSobolev.jetCompLp_jetLp`). -/
def jetCompLp (x : Lp (V × V × V) p stripMeasure) : Lp (W × W × W) p stripMeasure :=
  if h : MemLp (fun z ↦ jetComp f (x z)) p stripMeasure then h.toLp _ else 0

/-- When the chain rule applied to an $`L^p` jet lies in $`L^p`, {lean}`jetCompLp f` is its class.
-/
theorem coeFn_jetCompLp_of_memLp {x : Lp (V × V × V) p stripMeasure}
    (h : MemLp (fun z ↦ jetComp f (x z)) p stripMeasure) :
    jetCompLp f x =ᵐ[stripMeasure] fun z ↦ jetComp f (x z) := by
  rw [jetCompLp, dite_eq_left h]
  exact h.coeFn_toLp

section JetClosure

variable [Fact (1 ≤ p)] {S : Submodule ℝ (ℝ × ℝ → V)} {T : Submodule ℝ (ℝ × ℝ → W)}
  [HasLpJets p S] [HasLpJets p T]

omit [Fact (1 ≤ p)] in
/-- *The chain rule for $`L^p` jets.* For a differentiable {lean}`f` mapping {lean}`S` into
{lean}`T`, the chain rule applied to the $`L^p` jet of an element {lean}`ξ` of {lean}`S` is the
$`L^p` jet of $`f \circ \xi`. -/
theorem jetCompLp_jetLp (hf : Differentiable ℝ f) (hT : ∀ ξ ∈ S, f ∘ ξ ∈ T) (ξ : S) :
    jetCompLp f (jetLp p S ξ) = jetLp p T ⟨_, hT _ ξ.property⟩ := by
  have hj : (fun z ↦ jetComp f (jetLp p S ξ z)) =ᵐ[stripMeasure]
      jet (f ∘ (ξ : ℝ × ℝ → V)) := by
    filter_upwards [coeFn_jetLp p ξ] with z hz
    rw [hz, jet_comp (hf _) (HasLpJets.differentiable p _ ξ.property z)]
  have hm : MemLp (fun z ↦ jetComp f (jetLp p S ξ z)) p stripMeasure :=
    (HasLpJets.memLp_jet _ (hT _ ξ.property)).ae_eq hj.symm
  exact Lp.ext ((coeFn_jetCompLp_of_memLp hm).trans
    (hj.trans (coeFn_jetLp p (⟨_, hT _ ξ.property⟩ : T)).symm))

/-- The pointwise difference estimate for the chain rule at two jets whose values lie in a closed
ball on which $`Df` is bounded by {lean}`L`, by the mean value inequality on the ball. -/
private theorem norm_jetComp_sub_le_of_mem_closedBall (hf : ContDiff ℝ 1 f) {R L : ℝ}
    (hL : ∀ a ∈ closedBall (0 : V) R, ‖fderiv ℝ f a‖ ≤ L) {a b : V × V × V}
    (ha : a.1 ∈ closedBall (0 : V) R) (hb : b.1 ∈ closedBall (0 : V) R) :
    ‖jetComp f a - jetComp f b‖ ≤ L * ‖a - b‖ + ‖fderiv ℝ f a.1 - fderiv ℝ f b.1‖ * ‖b‖ :=
  norm_jetComp_sub_jetComp_le (hL _ ha) <|
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hf.differentiable one_ne_zero y) hL
      (convex_closedBall 0 R) hb ha

/-- The pointwise bound $`\|\operatorname{jetComp}(f, x(z))\| \le L \|x(z)\|` on an element
{lean}`x` of {lean}`jetClosure p S` whose values lie in a closed ball on which $`Df` is bounded by
{lean}`L`. -/
private theorem ae_norm_jetComp_le (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) {C : ℝ≥0}
    (hC : ∀ ξ : S, ∀ᵐ z ∂stripMeasure, ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    {R L : ℝ} (hL : ∀ a ∈ closedBall (0 : V) R, ‖fderiv ℝ f a‖ ≤ L) {x : jetClosure p S}
    (hx : C * ‖x‖ ≤ R) :
    ∀ᵐ z ∂stripMeasure, ‖jetComp f ((x : Lp (V × V × V) p stripMeasure) z)‖ ≤
      L * ‖(x : Lp (V × V × V) p stripMeasure) z‖ := by
  have hR : 0 ≤ R := (by positivity : (0 : ℝ) ≤ C * ‖x‖).trans hx
  filter_upwards [ae_norm_fst_le_of_mem_jetClosure hC x] with z hz
  have h := norm_jetComp_sub_le_of_mem_closedBall hf hL (b := 0)
    (mem_closedBall_zero_iff.2 (hz.trans hx)) (by simpa using hR)
  simpa [jetComp_zero hf0] using h

/-- On {lean}`jetClosure p S`, the chain rule applied to an $`L^p` jet lies in $`L^p`, when the
elements of {lean}`S` are bounded on the strip by their $`L^p` jets. -/
theorem memLp_jetComp [FiniteDimensional ℝ V] (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (x : jetClosure p S) :
    MemLp (fun z ↦ jetComp f ((x : Lp (V × V × V) p stripMeasure) z)) p stripMeasure := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : V) (C * ‖x‖)).exists_norm_fderiv_le le_rfl
    fun a _ ↦ hf.contDiffAt
  exact (Lp.memLp (x : Lp (V × V × V) p stripMeasure)).of_le_mul
    ((continuous_jetComp hf).comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
    (ae_norm_jetComp_le hf hf0 hC hL le_rfl)

/-- *The chain rule in $`W^{1,p}`.* Almost everywhere on the strip,
{name (full := TauCeti.StripSobolev.jetCompLp)}`jetCompLp` applied to $`f` and $`x` is the chain
rule {lean}`TauCeti.StripSobolev.jetComp f` applied to the $`L^p` jet of an element {lean}`x` of
{lean}`jetClosure p S`. -/
theorem coeFn_jetCompLp [FiniteDimensional ℝ V] (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (x : jetClosure p S) :
    jetCompLp f (x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ jetComp f ((x : Lp (V × V × V) p stripMeasure) z) :=
  coeFn_jetCompLp_of_memLp (memLp_jetComp hf hf0 hS x)

/-- *The composition estimate.* For every radius {lean}`r` there is a constant $`L` such that
$`\|\operatorname{jetCompLp}(f, x)\| \le L \|x\|` for every element $`x` of {lean}`jetClosure p S`
of norm at most {lean}`r`. -/
theorem exists_norm_jetCompLp_le [FiniteDimensional ℝ V] (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (r : ℝ) :
    ∃ L, ∀ x : jetClosure p S, ‖x‖ ≤ r →
      ‖jetCompLp f (x : Lp (V × V × V) p stripMeasure)‖ ≤ L * ‖x‖ := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : V) (C * r)).exists_norm_fderiv_le le_rfl
    fun a _ ↦ hf.contDiffAt
  refine ⟨L, fun x hx ↦ ?_⟩
  rw [← Submodule.norm_coe x]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_jetCompLp hf hf0 ⟨C, hC⟩ x,
    ae_norm_jetComp_le hf hf0 hC hL (by gcongr)] with z h₁ h₂
  rwa [h₁]

/-- The difference estimate behind the continuity of {lean}`jetCompLp f`: if $`Df` is bounded by
{lean}`L` on a closed ball containing the values of {lean}`x` and {lean}`x₀`, and its values at
points of the ball closer than {lean}`δ` differ by less than {lean}`η`, then
$`\|\operatorname{jetCompLp}(f, x) - \operatorname{jetCompLp}(f, x_0)\| \le L \|x - x_0\| + \eta \|x_0\|`
as soon as $`C \|x - x_0\| < \delta`. -/
private theorem norm_jetCompLp_sub_le [FiniteDimensional ℝ V] (hf : ContDiff ℝ 1 f)
    (hf0 : f 0 = 0) {C : ℝ≥0}
    (hC : ∀ ξ : S, ∀ᵐ z ∂stripMeasure, ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    {R L δ η : ℝ} (hL0 : 0 ≤ L) (hL : ∀ a ∈ closedBall (0 : V) R, ‖fderiv ℝ f a‖ ≤ L)
    (hη : 0 ≤ η) (hDf : ∀ a ∈ closedBall (0 : V) R, ∀ b ∈ closedBall (0 : V) R,
      dist a b < δ → dist (fderiv ℝ f a) (fderiv ℝ f b) < η)
    {x x₀ : jetClosure p S} (hx : C * ‖x‖ ≤ R) (hx₀ : C * ‖x₀‖ ≤ R) (hxx₀ : C * ‖x - x₀‖ < δ) :
    ‖jetCompLp f (x : Lp (V × V × V) p stripMeasure) - jetCompLp f x₀‖ ≤
      L * ‖x - x₀‖ + η * ‖x₀‖ := by
  have hd := ae_norm_fst_le_of_mem_jetClosure hC (x - x₀)
  rw [Submodule.coe_sub] at hd
  have h := Lp.norm_le_add_of_ae_norm_le
    (f := jetCompLp f (x : Lp (V × V × V) p stripMeasure) - jetCompLp f x₀)
    (g := (x : Lp (V × V × V) p stripMeasure) - (x₀ : Lp (V × V × V) p stripMeasure))
    (h := (x₀ : Lp (V × V × V) p stripMeasure))
    hL0 hη ?_
  · rwa [← Submodule.coe_sub, Submodule.norm_coe, Submodule.norm_coe] at h
  filter_upwards [ae_norm_fst_le_of_mem_jetClosure hC x, ae_norm_fst_le_of_mem_jetClosure hC x₀,
    hd, Lp.coeFn_sub (x : Lp (V × V × V) p stripMeasure) (x₀ : Lp (V × V × V) p stripMeasure),
    Lp.coeFn_sub (jetCompLp f (x : Lp (V × V × V) p stripMeasure)) (jetCompLp f x₀),
    coeFn_jetCompLp hf hf0 ⟨C, hC⟩ x, coeFn_jetCompLp hf hf0 ⟨C, hC⟩ x₀]
    with z hz hz₀ hzd e₁ e₂ e₃ e₄
  rw [e₂, Pi.sub_apply, e₃, e₄]
  rw [e₁, Pi.sub_apply] at hzd ⊢
  have ha := mem_closedBall_zero_iff.2 (hz.trans hx)
  have hb := mem_closedBall_zero_iff.2 (hz₀.trans hx₀)
  refine (norm_jetComp_sub_le_of_mem_closedBall hf hL ha hb).trans ?_
  gcongr
  rw [← dist_eq_norm]
  refine (hDf _ ha _ hb ?_).le
  rw [dist_eq_norm, ← Prod.fst_sub]
  exact hzd.trans_lt hxx₀

/-- *Composition is continuous* on {lean}`jetClosure p S`, when the elements of {lean}`S` are
bounded on the strip by their $`L^p` jets. -/
theorem continuous_jetCompLp [FiniteDimensional ℝ V] (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖) :
    Continuous fun x : jetClosure p S ↦ jetCompLp f (x : Lp (V × V × V) p stripMeasure) := by
  obtain ⟨C, hC⟩ := hS
  refine continuous_iff_continuousAt.2 fun x₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Every `x` within distance `1` of `x₀` has its values in the closed ball of radius
  -- `C (‖x₀‖ + 1)`, on which `Df` is bounded by `L` and uniformly continuous.
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : V) (C * (‖x₀‖ + 1))).exists_norm_fderiv_le le_rfl
    fun a _ ↦ hf.contDiffAt
  have hη : 0 < ε / (2 * (‖x₀‖ + 1)) := by positivity
  obtain ⟨δ, hδ, hDf⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : V) (C * (‖x₀‖ + 1))).uniformContinuousOn_of_continuous
      (hf.continuous_fderiv one_ne_zero).continuousOn) _ hη
  have hd : Tendsto (fun x : jetClosure p S ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := tendsto_norm_sub_self x₀
  filter_upwards [hd.eventually (gt_mem_nhds one_pos),
    (hd.const_mul (C : ℝ)).eventually (gt_mem_nhds (show (C : ℝ) * 0 < δ by simpa using hδ)),
    (hd.const_mul (L : ℝ)).eventually
      (gt_mem_nhds (show (L : ℝ) * 0 < ε / 2 by simpa using half_pos hε))]
    with x h₁ h₂ h₃
  have hx : C * ‖x‖ ≤ C * (‖x₀‖ + 1) := by
    have := norm_sub_norm_le x x₀
    gcongr
    linarith
  have hx₀ : C * ‖x₀‖ ≤ C * (‖x₀‖ + 1) := by gcongr; linarith
  rw [dist_eq_norm]
  refine (norm_jetCompLp_sub_le hf hf0 hC L.coe_nonneg hL hη.le hDf hx hx₀ h₂).trans_lt ?_
  have : ε / (2 * (‖x₀‖ + 1)) * ‖x₀‖ < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [norm_nonneg x₀]
  linarith

/-- *Composition maps the closures into each other.* If {lean}`f` maps {lean}`S` into {lean}`T`,
then {lean}`jetCompLp f` maps {lean}`jetClosure p S` into {lean}`jetClosure p T`. -/
theorem jetCompLp_mem_jetClosure [FiniteDimensional ℝ V] (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hT : ∀ ξ ∈ S, f ∘ ξ ∈ T)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (x : jetClosure p S) : jetCompLp f (x : Lp (V × V × V) p stripMeasure) ∈ jetClosure p T := by
  refine jetClosure_induction ((isClosed_jetClosure p T).preimage
    (continuous_jetCompLp hf hf0 hS)) (fun ξ ↦ ?_) x
  rw [coe_toJetClosure, jetCompLp_jetLp (hf.differentiable one_ne_zero) hT]
  exact jetLp_mem_jetClosure _

/-- *Composition commutes with translation* in the $`s` direction, when {lean}`S` is invariant under
it. -/
theorem translateLp_jetCompLp [FiniteDimensional ℝ V] [IsTranslationInvariant S]
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hS : ∃ C : ℝ≥0, ∀ ξ : S, ∀ᵐ z ∂stripMeasure,
      ‖(ξ : ℝ × ℝ → V) z‖ ≤ C * ‖toJetClosure p S ξ‖)
    (a : ℝ) (x : jetClosure p S) :
    translateLp a (jetCompLp f (x : Lp (V × V × V) p stripMeasure)) =
      jetCompLp f (translate p S a x : Lp (V × V × V) p stripMeasure) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateLp a (jetCompLp f (x : Lp (V × V × V) p stripMeasure)),
    (measurePreserving_add_strip a).quasiMeasurePreserving.ae_eq_comp
      (coeFn_jetCompLp hf hf0 hS x),
    coeFn_jetCompLp hf hf0 hS (translate p S a x),
    coeFn_translateLp a (x : Lp (V × V × V) p stripMeasure)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₃, coe_translate, h₄]
  exact h₂

end JetClosure

/-! ### Composition in the Sobolev spaces $`W^{1,p}` of the strip with boundary conditions -/

section Strip

variable {F₀ F₁ : Submodule ℝ V} {G₀ G₁ : Submodule ℝ W}

/-- *Composition respects the boundary conditions.* A $`C^2` map {lean}`f` with {lean}`f 0 = 0`
mapping {lean}`F₀` into {lean}`G₀` and {lean}`F₁` into {lean}`G₁` maps test sections with boundary
values in {lean}`F₀`, {lean}`F₁` to a test section with boundary values in {lean}`G₀`, {lean}`G₁`.
-/
theorem comp_mem_testSection (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (h₀ : MapsTo f F₀ G₀)
    (h₁ : MapsTo f F₁ G₁) {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection F₀ F₁) :
    f ∘ ξ ∈ testSection G₀ G₁ := by
  obtain ⟨hξ2, hξ₀, hξ₁, R, hR⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨hf.comp hξ2, fun s ↦ h₀ (hξ₀ s), fun s ↦ h₁ (hξ₁ s), R,
    fun s t hs ↦ by simp [hR s t hs, hf0]⟩

variable [FiniteDimensional ℝ V] [Fact (1 ≤ p)]

variable (f) in
/-- *Composition with {lean}`f` in $`W^{1,p}` of the strip*, for $`2 < p < \infty`: for a $`C^2` map
{lean}`f` with {lean}`f 0 = 0` mapping {lean}`F₀` into {lean}`G₀` and {lean}`F₁` into {lean}`G₁`,
the continuous map
$`W^{1,p}_F(\mathbb{R} \times [0, 1], V) \to W^{1,p}_G(\mathbb{R} \times [0, 1], W)` extending
$`\xi \mapsto f \circ \xi` on test sections ({forward}`TauCeti.StripSobolev.compW1p_toW1p`,
{forward}`TauCeti.StripSobolev.continuous_compW1p`). It is the chain rule applied to the $`L^p` jet
almost everywhere ({forward}`TauCeti.StripSobolev.coeFn_compW1p`). -/
def compW1p (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (h₀ : MapsTo f F₀ G₀) (h₁ : MapsTo f F₁ G₁)
    (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p F₀ F₁ p) : W1p G₀ G₁ p :=
  ⟨jetCompLp f x, jetCompLp_mem_jetClosure (hf.of_le (by norm_num)) hf0
    (fun _ ↦ comp_mem_testSection hf hf0 h₀ h₁) (exists_ae_norm_le_mul_norm_toW1p hp hpt) x⟩

variable (hf : ContDiff ℝ 2 f) (hf0 : f 0 = 0) (h₀ : MapsTo f F₀ G₀) (h₁ : MapsTo f F₁ G₁)
  (hp : 2 < p) (hpt : p ≠ ∞)

/-- As an $`L^p` jet, {name (full := TauCeti.StripSobolev.compW1p)}`compW1p` applied to $`f`, …,
$`x` is {name (full := TauCeti.StripSobolev.jetCompLp)}`jetCompLp` applied to $`f` and $`x`. -/
@[simp]
theorem coe_compW1p (x : W1p F₀ F₁ p) :
    (compW1p f hf hf0 h₀ h₁ hp hpt x : Lp (W × W × W) p stripMeasure) = jetCompLp f x :=
  (rfl)

/-- Composition with {lean}`f` sends the jet of a test section {lean}`ξ` to the jet of
$`f \circ \xi`. -/
@[simp]
theorem compW1p_toW1p (ξ : testSection F₀ F₁) :
    compW1p f hf hf0 h₀ h₁ hp hpt (toW1p F₀ F₁ p ξ) =
      toW1p G₀ G₁ p ⟨_, comp_mem_testSection hf hf0 h₀ h₁ ξ.property⟩ :=
  Subtype.ext <| by
    rw [coe_compW1p, coe_toJetClosure, coe_toJetClosure,
      jetCompLp_jetLp (hf.differentiable (by norm_num))
        (fun _ ↦ comp_mem_testSection hf hf0 h₀ h₁)]

/-- *The chain rule in $`W^{1,p}` of the strip.* Almost everywhere on the strip, the $`L^p` jet of
{name (full := TauCeti.StripSobolev.compW1p)}`compW1p` applied to $`f`, …, $`x` is
$`(f(\xi), Df(\xi)\,\xi_s, Df(\xi)\,\xi_t)` for the $`L^p` jet $`(\xi, \xi_s, \xi_t)` of {lean}`x`.
-/
theorem coeFn_compW1p (x : W1p F₀ F₁ p) :
    (compW1p f hf hf0 h₀ h₁ hp hpt x : Lp (W × W × W) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ jetComp f ((x : Lp (V × V × V) p stripMeasure) z) :=
  coeFn_jetCompLp (hf.of_le (by norm_num)) hf0 (exists_ae_norm_le_mul_norm_toW1p hp hpt) x

/-- Composition with {lean}`f` is continuous on $`W^{1,p}` of the strip. -/
theorem continuous_compW1p : Continuous (compW1p f hf hf0 h₀ h₁ hp hpt) :=
  (continuous_jetCompLp (hf.of_le (by norm_num)) hf0
    (exists_ae_norm_le_mul_norm_toW1p hp hpt)).subtype_mk _

/-- *The composition estimate, uniform along the strip.* For every radius {lean}`r` there is a
constant $`L` with $`\|\operatorname{compW1p}(f, \ldots, x)\| \le L \|x\|` for every $`x` of norm at
most {lean}`r`. -/
theorem exists_norm_compW1p_le (r : ℝ) :
    ∃ L, ∀ x : W1p F₀ F₁ p, ‖x‖ ≤ r → ‖compW1p f hf hf0 h₀ h₁ hp hpt x‖ ≤ L * ‖x‖ := by
  obtain ⟨L, hL⟩ := exists_norm_jetCompLp_le (hf.of_le (by norm_num)) hf0
    (exists_ae_norm_le_mul_norm_toW1p (F₀ := F₀) (F₁ := F₁) hp hpt) r
  refine ⟨L, fun x hx ↦ ?_⟩
  have h := hL x hx
  have e : ‖compW1p f hf hf0 h₀ h₁ hp hpt x‖ =
      ‖jetCompLp f (x : Lp (V × V × V) p stripMeasure)‖ := by
    rw [← coe_compW1p hf hf0 h₀ h₁ hp hpt x, Submodule.norm_coe]
  exact e.trans_le h

/-- Composition with {lean}`f` sends $`0` to $`0`. -/
@[simp]
theorem compW1p_zero : compW1p f hf hf0 h₀ h₁ hp hpt 0 = 0 := by
  rw [← map_zero (toW1p F₀ F₁ p), compW1p_toW1p, ← map_zero (toW1p G₀ G₁ p)]
  congr 1
  ext z
  simp [hf0]

/-- *The continuous representative of a composition* is {lean}`f` composed with the continuous
representative, at every point of the closed strip. -/
theorem continuousValue_compW1p [CompleteSpace W] (x : W1p F₀ F₁ p) (z : ℝ × I) :
    continuousValue G₀ G₁ p (compW1p f hf hf0 h₀ h₁ hp hpt x) z =
      f (continuousValue F₀ F₁ p x z) := by
  refine jetClosure_induction (isClosed_eq ((continuous_eval_const_continuousValue z).comp
    (continuous_compW1p hf hf0 h₀ h₁ hp hpt))
      (hf.continuous.comp (continuous_eval_const_continuousValue z))) (fun ξ ↦ ?_) x
  rw [compW1p_toW1p, continuousValue_toW1p_apply hp hpt, continuousValue_toW1p_apply hp hpt]
  rfl

/-- *Composition commutes with translation* in the $`s` direction. -/
theorem translate_compW1p (a : ℝ) (x : W1p F₀ F₁ p) :
    translate p (testSection G₀ G₁) a (compW1p f hf hf0 h₀ h₁ hp hpt x) =
      compW1p f hf hf0 h₀ h₁ hp hpt (translate p (testSection F₀ F₁) a x) :=
  Subtype.ext <| by
    rw [coe_translate, coe_compW1p, coe_compW1p]
    exact translateLp_jetCompLp (hf.of_le (by norm_num)) hf0
      (exists_ae_norm_le_mul_norm_toW1p hp hpt) a x

/-- *Composition with the identity* is the identity. -/
@[simp]
theorem compW1p_id (x : W1p F₀ F₁ p) :
    compW1p id contDiff_id rfl (mapsTo_id _) (mapsTo_id _) hp hpt x = x := by
  refine jetClosure_induction (isClosed_eq (continuous_compW1p contDiff_id rfl (mapsTo_id _)
    (mapsTo_id _) hp hpt) continuous_id) (fun ξ ↦ ?_) x
  rw [compW1p_toW1p]
  rfl

/-- *Composition is functorial*: composition with {lean}`g` after composition with {lean}`f` is
composition with $`g \circ f`. -/
@[simp]
theorem compW1p_compW1p {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ W] {H₀ H₁ : Submodule ℝ X} {g : W → X} (hg : ContDiff ℝ 2 g)
    (hg0 : g 0 = 0) (hg₀ : MapsTo g G₀ H₀) (hg₁ : MapsTo g G₁ H₁) (x : W1p F₀ F₁ p) :
    compW1p g hg hg0 hg₀ hg₁ hp hpt (compW1p f hf hf0 h₀ h₁ hp hpt x) =
      compW1p (g ∘ f) (hg.comp hf) ((congrArg g hf0).trans hg0) (hg₀.comp h₀) (hg₁.comp h₁) hp
        hpt x := by
  refine jetClosure_induction (isClosed_eq ((continuous_compW1p hg hg0 hg₀ hg₁ hp hpt).comp
    (continuous_compW1p hf hf0 h₀ h₁ hp hpt)) (continuous_compW1p _ _ _ _ hp hpt))
    (fun ξ ↦ ?_) x
  simp only [compW1p_toW1p]
  rfl

end Strip

end TauCeti.StripSobolev
