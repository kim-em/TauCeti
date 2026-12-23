/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.HilbertSchmidt
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The heat semigroup on $`L^p`

On a finite-dimensional real inner product space $`E` of dimension $`n`, convolution with the heat
kernel $`K_t(x) = (4\pi t)^{-n/2} \exp(-\|x\|^2 / (4t))` defines, for $`1 \le p < \infty`, the *heat
semigroup* $`e^{t\Delta}` on $`L^p(E; F)` with values in a real Banach space $`F`:

$`e^{t\Delta} f = K_t \star f = \int K_t(y) \cdot f(\cdot - y) \, dy` for $`t > 0`, and
$`e^{0\Delta} f = f`.

This file proves that it is a *strongly continuous contraction semigroup*:

* each $`e^{t\Delta}` is a contraction of $`L^p`, by Young's inequality, because $`K_t \ge 0` has
  mass one;
* $`e^{(s+t)\Delta} = e^{s\Delta} e^{t\Delta}`, from the Chapman–Kolmogorov identity
  $`K_s \star K_t = K_{s+t}` and associativity of convolution on $`L^p`;
* $`e^{t\Delta} f \to f` in $`L^p` as $`t \to 0^+`: the heat kernel is an approximate identity,
  applied to the continuous bounded $`L^p`-valued orbit $`y \mapsto f(\cdot + y)` of translations.

It also proves that the semigroup is *positivity preserving* on real $`L^p`, since $`K_t > 0`, and
*mass preserving* on $`L^1`, $`\int e^{t\Delta} f = \int f`, since $`K_t` has mass one; so on
nonnegative functions it preserves the $`L^1` norm.

For $`t > 0` the class $`e^{t\Delta} f` is represented almost everywhere by the classical
convolution $`K_t \star f`; for essentially bounded $`f`,
{name (scope := "TauCeti.Analysis.PDE.HeatKernel.HeatEquation")}`TauCeti.hasDerivAt_heatKernel_convolution`
shows that this convolution is smooth and solves the heat equation pointwise. The generator of the
semigroup, the Laplacian on $`L^p` with its natural domain, is not identified in this file.

The restriction $`p < \infty` is essential: on $`L^{\infty}` the operators are still contractions,
but the semigroup is not strongly continuous at $`0`.

## Main declarations

* {forward}`TauCeti.tendsto_convolutionLp_heatKernel`: $`K_t \star f \to f` in $`L^p` as
  $`t \to 0^+`.
* {forward}`TauCeti.heatSemigroup`: the heat semigroup on $`L^p`, as a
  {name}`TauCeti.Semigroups.ContractionSemigroup`.
* {forward}`TauCeti.heatSemigroup_apply`, {forward}`TauCeti.heatSemigroup_apply_apply`: for
  $`t \ne 0`, the operator at time $`t` is convolution with $`K_t`.
* {forward}`TauCeti.heatSemigroup_realOperator`: the same for the real-time extension at $`t > 0`.
* {forward}`TauCeti.heatSemigroup_zero`: the operator at time $`0` is the identity.
* {forward}`TauCeti.heatSemigroup_ae_eq_convolution`: for $`t \ne 0`, $`e^{t\Delta} f` is
  represented almost everywhere by the classical convolution $`K_t \star f`.
* {forward}`TauCeti.compLpL_heatSemigroup`: the semigroup commutes with postcomposition by
  continuous linear maps.
* {forward}`TauCeti.compLpₗᵢ_heatSemigroup`: the same for postcomposition by linear isometries.
* {forward}`TauCeti.isSelfAdjoint_heatSemigroup`: on $`L^2`, the semigroup is self-adjoint;
  {forward}`TauCeti.integral_hilbertSchmidtInner_heatSemigroup`: so is its action on matrix fields,
  for the Hilbert–Schmidt pairing.
* {forward}`TauCeti.heatSemigroup_nonneg`, {forward}`TauCeti.heatSemigroup_mono`: the semigroup
  preserves positivity and order.
* {forward}`TauCeti.integral_heatSemigroup`: the semigroup preserves the integral on $`L^1`.
* {forward}`TauCeti.norm_heatSemigroup_of_nonneg`: it preserves the $`L^1` norm of nonnegative
  functions.
* {forward}`TauCeti.heatSemigroup_realOperator_heatKernel`: the semigroup sends the heat
  kernel $`K_s` to $`K_{t+s}`.

## References

* L. C. Evans, _Partial Differential Equations_, Section 2.3.1.
* K.-J. Engel and R. Nagel, _One-Parameter Semigroups for Linear Evolution Equations_,
  Chapter II, 2.12 (the diffusion semigroup).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Semigroups Topology
open scoped Convolution ENNReal NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The heat kernel is an approximate identity on $`L^p`.* For $`1 \le p < \infty` and
$`f \in L^p`, $`K_t \star f \to f` in $`L^p` as $`t \to 0^+`. -/
theorem tendsto_convolutionLp_heatKernel [CompleteSpace F] (hp : p ≠ ∞)
    (f : Lp F p (volume : Measure E)) :
    Tendsto (fun t : ℝ ↦ convolutionLp hp (heatKernel t) volume f) (𝓝[>] 0) (𝓝 f) := by
  -- Apply the pointwise approximate-identity theorem to the orbit of translations of `f`, a
  -- continuous `Lᵖ`-valued function of constant norm `‖f‖`, at the point `0`.
  set g : E → Lp F p (volume : Measure E) := fun y ↦ volume.translateLp p y f
  have hg : Continuous g := Measure.continuous_translateLp hp f
  have h := tendsto_heatKernel_convolution hg.aestronglyMeasurable
    (ae_of_all _ fun y ↦ (LinearIsometryEquiv.norm_map (volume.translateLp p y) f).le)
    (x₀ := 0) hg.continuousAt
  simp only [g, Measure.translateLp_zero] at h
  refine (h.comp (tendsto_id.prodMk tendsto_const_nhds)).congr'
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  simp only [Function.comp_apply, id_eq, convolution_lsmul, zero_sub,
    convolutionLp_apply hp (integrable_heatKernel ht)]

/-- *The heat semigroup* $`e^{t\Delta}` on $`L^p(E; F)` for $`1 \le p < \infty`: the identity at
time $`0`, and convolution with the heat kernel $`K_t` at time $`t > 0`
({forward}`TauCeti.heatSemigroup_apply`). It is a strongly continuous contraction semigroup. -/
def heatSemigroup [CompleteSpace F] (hp : p ≠ ∞) :
    ContractionSemigroup (Lp F p (volume : Measure E)) where
  toFun t := if t = 0 then .id ℝ _ else convolutionLp hp (heatKernel (t : ℝ)) volume
  map_zero' := ite_eq_left rfl
  map_add' s t := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have hs' : 0 < (s : ℝ) := by positivity
    have ht' : 0 < (t : ℝ) := by positivity
    rw [ite_eq_right (add_pos (pos_iff_ne_zero.2 hs) (pos_iff_ne_zero.2 ht)).ne',
      ite_eq_right hs, ite_eq_right ht, NNReal.coe_add, ← heatKernel_convolution_heatKernel hs' ht',
      convolutionLp_convolution hp (integrable_heatKernel hs') (integrable_heatKernel ht')]
  continuousAt_zero' f := by
    rw [ContinuousAt, ite_eq_left rfl, ContinuousLinearMap.id_apply,
      ← nhdsNE_sup_pure]
    refine Tendsto.sup ?_ (tendsto_pure_left.2 fun s hs ↦ by simpa using mem_of_mem_nhds hs)
    -- Away from `t = 0` the operator is convolution with `K_t`, and `(t : ℝ) → 0⁺`.
    have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[≠] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousWithinAt.tendsto.mono_right
        (by rw [NNReal.coe_zero]),
        eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ Set.mem_Ioi.2 (by positivity)⟩
    refine ((tendsto_convolutionLp_heatKernel hp f).comp hcoe).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [ite_eq_right ht]
  contracting t := by
    split_ifs with ht
    · exact ContinuousLinearMap.norm_id_le
    · refine (norm_convolutionLp_le hp _).trans_eq ?_
      have ht' : 0 < (t : ℝ) := by positivity
      simp_rw [Real.norm_of_nonneg (heatKernel_pos ht' _).le, integral_heatKernel ht']

variable [CompleteSpace F]

/-- At time $`0` the heat semigroup is the identity. -/
@[simp]
theorem heatSemigroup_zero (hp : p ≠ ∞) :
    heatSemigroup (E := E) (F := F) hp 0 = .id ℝ _ :=
  ite_eq_left rfl

/-- At a positive time {lean}`t` the heat semigroup is convolution with the heat kernel $`K_t`. -/
theorem heatSemigroup_apply (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0) :
    heatSemigroup (E := E) (F := F) hp t = convolutionLp hp (heatKernel t) volume :=
  ite_eq_right ht

/-- At a positive real time {lean}`t` the real-time extension of the heat semigroup is convolution
with the heat kernel $`K_t`. -/
theorem heatSemigroup_realOperator (hp : p ≠ ∞) {t : ℝ} (ht : 0 < t) :
    (heatSemigroup (E := E) (F := F) hp).realOperator t =
      convolutionLp hp (heatKernel t) volume := by
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    heatSemigroup_apply hp (Real.toNNReal_pos.2 ht).ne', Real.coe_toNNReal _ ht.le]

/-- At a positive time {lean}`t` the heat semigroup sends {lean}`f` to the $`L^p`-valued integral
$`\int K_t(y) \cdot f(\cdot - y) \, dy`. -/
theorem heatSemigroup_apply_apply (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0)
    (f : Lp F p (volume : Measure E)) :
    heatSemigroup hp t f = ∫ y, heatKernel t y • volume.translateLp p (-y) f := by
  rw [heatSemigroup_apply hp ht,
    convolutionLp_apply hp (integrable_heatKernel (by positivity))]

/-- At a positive time {lean}`t`, the heat semigroup applied to the class of $`f \in L^p` is
represented almost everywhere by the classical heat convolution
$`(K_t \star f)(x) = \int K_t(y) \cdot f(x - y) \, dy`. -/
theorem heatSemigroup_ae_eq_convolution (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0) {f : E → F}
    (hf : MemLp f p volume) : heatSemigroup hp t (hf.toLp f) =ᵐ[volume] heatKernel t ⋆ f := by
  rw [heatSemigroup_apply hp ht]
  exact convolutionLp_ae_eq_convolution hp
    (integrable_heatKernel (by positivity)) hf

/-- At a positive time {lean}`t`, the heat semigroup applied to {lean}`f` in
{name}`MeasureTheory.Lp` is represented almost everywhere by convolution of the heat kernel with the
chosen representative of {lean}`f`. -/
theorem heatSemigroup_ae_eq_convolution_coeFn (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0)
    (f : Lp F p (volume : Measure E)) :
    heatSemigroup hp t f =ᵐ[volume] heatKernel t ⋆ (f : E → F) := by
  simpa only [Lp.toLp_coeFn] using heatSemigroup_ae_eq_convolution hp ht (Lp.memLp f)

/-- Splitting the evolution in two half-steps writes the heat semigroup at a positive time as the
heat convolution of an essentially bounded function:
$`e^{t\Delta} f = K_{t/2} \star e^{(t/2)\Delta} f`. -/
theorem heatSemigroup_ae_eq_convolution_heatSemigroup_half {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {t : ℝ≥0} (ht : t ≠ 0) (f : Lp F p (volume : Measure E)) :
    (heatSemigroup hp t f : E → F) =ᵐ[volume]
      heatKernel ((t / 2 : ℝ≥0) : ℝ) ⋆ (heatSemigroup hp (t / 2) f : E → F) := by
  have he : heatSemigroup hp t f = heatSemigroup hp (t / 2) (heatSemigroup hp (t / 2) f) := by
    simpa only [add_halves, Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
      using (heatSemigroup hp).toStronglyContinuousSemigroup.map_add_apply (t / 2) (t / 2) f
  rw [he]
  exact heatSemigroup_ae_eq_convolution_coeFn hp (by positivity) _

/-- The heat semigroup commutes with postcomposition by a continuous linear map between Banach
spaces: $`L \circ e^{t\Delta} f = e^{t\Delta} (L \circ f)`. -/
theorem compLpL_heatSemigroup {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hp : p ≠ ∞) (t : ℝ≥0) (L : F →L[ℝ] G) (f : Lp F p (volume : Measure E)) :
    L.compLpL p volume (heatSemigroup hp t f) = heatSemigroup hp t (L.compLpL p volume f) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [heatSemigroup_apply hp ht, heatSemigroup_apply hp ht, compLpL_convolutionLp]

/-- *The heat semigroup is self-adjoint* on $`L^2(E; H)`, for every real Hilbert space {lean}`H`:
the heat kernel is even. -/
theorem isSelfAdjoint_heatSemigroup {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t : ℝ≥0) :
    IsSelfAdjoint (heatSemigroup (E := E) (F := H) (p := 2) ENNReal.ofNat_ne_top t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [heatSemigroup_zero]
    exact IsSelfAdjoint.one _
  rw [ContinuousLinearMap.isSelfAdjoint_iff', heatSemigroup_apply _ ht, adjoint_convolutionLp]
  simp only [heatKernel_neg]

/-- The heat semigroup commutes with postcomposition by a linear isometry:
$`L \circ e^{t\Delta} f = e^{t\Delta} (L \circ f)`. -/
@[simp]
theorem compLpₗᵢ_heatSemigroup {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (hp : p ≠ ∞) (t : ℝ≥0) (L : F →ₗᵢ[ℝ] G) (f : Lp F p (volume : Measure E)) :
    L.compLpₗᵢ p volume (heatSemigroup hp t f) = heatSemigroup hp t (L.compLpₗᵢ p volume f) := by
  simpa only [← LinearIsometry.toContinuousLinearMap_compLpₗᵢ,
    LinearIsometry.coe_toContinuousLinearMap] using
    compLpL_heatSemigroup hp t L.toContinuousLinearMap f

/-- The heat flow does not increase the norm: $`0 \le \|f\|^2 - \|e^{t\Delta} f\|^2`. -/
theorem norm_sq_sub_norm_heatSemigroup_sq_nonneg (hp : p ≠ ∞) (t : ℝ≥0)
    (f : Lp F p (volume : Measure E)) : 0 ≤ ‖f‖ ^ 2 - ‖heatSemigroup hp t f‖ ^ 2 :=
  sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _)
    (((heatSemigroup hp t).le_of_opNorm_le ((heatSemigroup hp).contracting t) f).trans_eq
      (one_mul _)) 2)

/-- *The heat semigroup is self-adjoint for the Hilbert–Schmidt pairing* of $`L^2` matrix fields:
$`\int \langle e^{t\Delta} G_1, G_2 \rangle_{HS} = \int \langle G_1, e^{t\Delta} G_2 \rangle_{HS}`.
-/
theorem integral_hilbertSchmidtInner_heatSemigroup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (t : ℝ≥0)
    (G₁ G₂ : Lp (E →L[ℝ] H) 2 (volume : Measure E)) :
    ∫ x, (heatSemigroup ENNReal.ofNat_ne_top t G₁ x).hilbertSchmidtInner (G₂ x) =
      ∫ x, (G₁ x).hilbertSchmidtInner (heatSemigroup ENNReal.ofNat_ne_top t G₂ x) :=
  Lp.integral_hilbertSchmidtInner_of_isSymmetric (isSelfAdjoint_heatSemigroup t).isSymmetric
    (fun _ _ ↦ compLpL_heatSemigroup _ _ _ _) G₁ G₂

/-- *The heat semigroup preserves positivity.* If $`f \in L^p` is nonnegative almost everywhere,
so is $`e^{t\Delta} f`. -/
theorem heatSemigroup_nonneg (hp : p ≠ ∞) (t : ℝ≥0) {f : Lp ℝ p (volume : Measure E)}
    (hf : 0 ≤ f) : 0 ≤ heatSemigroup hp t f := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hf
  rw [heatSemigroup_apply hp ht]
  exact convolutionLp_nonneg hp (ae_of_all _ fun x ↦ (heatKernel_pos (by positivity) x).le) hf

/-- *The heat semigroup is monotone*: $`f \le g` almost everywhere implies
$`e^{t\Delta} f \le e^{t\Delta} g` almost everywhere. -/
theorem heatSemigroup_mono (hp : p ≠ ∞) (t : ℝ≥0) :
    Monotone (heatSemigroup (E := E) (F := ℝ) hp t) := fun f g hfg ↦ by
  simpa using heatSemigroup_nonneg hp t (sub_nonneg.2 hfg)

/-- *The heat semigroup preserves mass on $`L^1`*: $`\int e^{t\Delta} f = \int f` for $`f \in L^1`.
-/
@[simp]
theorem integral_heatSemigroup (t : ℝ≥0) (f : Lp F 1 (volume : Measure E)) :
    ∫ x, heatSemigroup ENNReal.one_ne_top t f x = ∫ x, f x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ht' : 0 < (t : ℝ) := by positivity
  rw [heatSemigroup_apply ENNReal.one_ne_top ht, integral_convolutionLp,
    integral_heatKernel ht', one_smul]

/-- On nonnegative functions the heat semigroup preserves the $`L^1` norm: for $`0 \le f \in L^1`,
$`\|e^{t\Delta} f\|_1 = \|f\|_1`. -/
theorem norm_heatSemigroup_of_nonneg (t : ℝ≥0) {f : Lp ℝ 1 (volume : Measure E)} (hf : 0 ≤ f) :
    ‖heatSemigroup ENNReal.one_ne_top t f‖ = ‖f‖ := by
  rw [L1.norm_eq_integral_of_nonneg (heatSemigroup_nonneg ENNReal.one_ne_top t hf),
    L1.norm_eq_integral_of_nonneg hf, integral_heatSemigroup]

/-- *The heat semigroup moves the heat kernel forward in time.* For $`s > 0` and $`t \ge 0`, if
$`f, g \in L^p` are the classes of $`K_s` and $`K_{t+s}`, then $`e^{t\Delta} f = g`: this is the
Chapman–Kolmogorov identity $`K_t \star K_s = K_{t+s}` read in $`L^p`. -/
theorem heatSemigroup_realOperator_heatKernel (hp : p ≠ ∞) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) {f g : Lp ℝ p (volume : Measure E)} (hf : f =ᵐ[volume] heatKernel s)
    (hg : g =ᵐ[volume] heatKernel (t + s)) : (heatSemigroup hp).realOperator t f = g := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_add] at hg
    rw [StronglyContinuousSemigroup.realOperator_zero_apply]
    exact Lp.ext (hf.trans hg.symm)
  rw [heatSemigroup_realOperator hp ht]
  refine Lp.ext ((convolutionLp_ae_eq_convolution_coeFn hp (integrable_heatKernel ht) f).trans ?_)
  rw [convolution_congr _ (ae_eq_refl _) hf,
    heatKernel_convolution_heatKernel ht hs]
  exact hg.symm

end TauCeti
