/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Matrix.Grothendieck
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Gelfand
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Topology.ContinuousMap.Grothendieck
import TauCeti.Topology.ContinuousMap.WeakLpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Grothendieck's theorems on absolutely summing operators

Let $`\mu` be any measure and $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` (an {name}`RCLike` field).
This file proves the two classic operator-theoretic forms of Grothendieck's inequality, with
constants $`\kappa_{\mathbb{R}} = 8` and $`\kappa_{\mathbb{k}} = 16` coming from
{name}`Matrix.abs_sum_sum_mul_inner_le_eight_mul` and
{name}`Matrix.norm_sum_sum_mul_inner_le_sixteen_mul` (not claimed optimal):

1. Every bounded operator $`T : L^1(\mu) \to H` into an inner product space $`H` (not assumed
   complete) is absolutely $`1`-summing, with $`\pi_1(T) \le \kappa_{\mathbb{k}} \|T\|`.
2. Every bounded operator $`T : C(K, \mathbb{k}) \to L^1(\mu)` from continuous functions on a
   compact space $`K` into $`L^1(\mu)` is absolutely $`2`-summing, with
   $`\pi_2(T) \le \kappa_{\mathbb{k}} \|T\|`.

For $`T : L^1(\mu) \to H`, the proof first treats finite families in the span of the indicator
functions $`1_{A j}` of finitely many disjoint sets of finite measure. This span is a weighted
finite $`\mathcal{l}^1` space:
$`\left\|\sum_j d(j) \cdot 1_{A j}\right\| = \sum_j \mu(A(j)) \cdot \|d(j)\|`
({name}`TauCeti.norm_sum_indicatorConstLp_one`). For $`y(i) = \sum_j c(i, j) \cdot 1_{A j}`, let
$`u(i)` be unit vectors norming $`T(y(i))` and $`v j = T 1_{A j} / (\mu(A j) \|T\|)` the normalized
columns of $`T`. Then
$`\sum_i \|T(y(i))\| = \|T\| \cdot \sum_i \sum_j c(i, j) \cdot \mu(A(j)) \cdot \langle u(i), v(j) \rangle`.
The matrix $`c(i, j) \cdot \mu(A(j))` has scalar bound the weak $`L^1` norm of $`y`
({name}`TauCeti.norm_sum_smul_le_weakLpNorm_one`), and Grothendieck's matrix inequality applies.
Simple-function density in $`L^1` gives the general case.

For $`T : C(K, \mathbb{k}) \to L^1(\mu)`, we pair $`T` with $`L^\infty(\mu)` via
$`(f, g) \mapsto \int T(f) \cdot g \, d\mu` and identify $`L^\infty(\mu)` isometrically with
$`C(K_{\mu}, \mathbb{k})` on the Gelfand character space $`K_{\mu}` of $`L^\infty(\mu, \mathbb{C})`
({name}`MeasureTheory.Lp.gelfandLinearIsometryEquiv`). A finite family $`f` of weak $`L^2` norm at
most $`1` in $`C(K, \mathbb{k})` has pointwise square function bounded by $`1`
({name}`ContinuousMap.sum_norm_apply_sq_le_one_of_weakLpNorm_two_le_one`), while norming each
$`T(f(i))` in $`L^1(\mu)` by a unit $`L^\infty` function weighted by
$`\|T(f(i))\| / \left(\sum_j \|T(f(j))\|^2\right)^{1/2}` yields a family $`g` in $`L^\infty(\mu)`
with $`\sum_i \|g(i)\|^2 \le 1` almost everywhere, hence everywhere on $`K_{\mu}` after the Gelfand
transform ({name}`MeasureTheory.Lp.sum_norm_gelfandLinearIsometryEquiv_sq_le_one`). Applying the
compact-space bilinear Grothendieck inequality
({name}`LinearMap.norm_sum_apply_apply_le_sixteen_mul` and
{name}`LinearMap.abs_sum_apply_apply_le_eight_mul`) yields
$`\pi_2(T) \le \kappa_{\mathbb{k}} \|T\|`.

## Main results

* {forward}`ContinuousLinearMap.summingENorm_one_le_ofReal_sixteen_mul_norm`:
  $`\pi_1(T) \le 16 \|T\|` for every bounded operator $`T : L^1(\mu, \mathbb{k}) \to H` over an
  {name}`RCLike` field.
* {forward}`ContinuousLinearMap.summingENorm_one_le_ofReal_eight_mul_norm`: $`\pi_1(T) \le 8 \|T\|`
  over $`\mathbb{R}`.
* {forward}`ContinuousLinearMap.summingENorm_two_le_ofReal_sixteen_mul_norm`:
  $`\pi_2(T) \le 16 \|T\|` for every bounded operator
  $`T : C(K, \mathbb{k}) \to L^1(\mu, \mathbb{k})` over an {name}`RCLike` field.
* {forward}`ContinuousLinearMap.summingENorm_two_le_ofReal_eight_mul_norm`: $`\pi_2(T) \le 8 \|T\|`
  for every bounded operator $`T : C(K, \mathbb{R}) \to L^1(\mu, \mathbb{R})`.

## References

* F. Albiac and N. J. Kalton, _Topics in Banach Space Theory_, Chapter 8.
* J. Diestel, H. Jarchow and A. Tonge, _Absolutely Summing Operators_, Chapter 3.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

section Hilbert

variable {α 𝕜 H : Type*} [RCLike 𝕜] {m : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜 H) in
/-- Grothendieck's inequality for $`\iota \times \kappa` matrices over {lean}`𝕜` with constant
{lean}`K` and vectors in {lean}`H`: a matrix with scalar bound $`C` has bilinear bound $`K \cdot C`
on unit vectors of {lean}`H`. -/
private def MatrixInequality (ι κ : Type*) [Fintype ι] [Fintype κ] (K : ℝ) : Prop :=
  ∀ (a : Matrix ι κ 𝕜) {C : ℝ} (u : ι → H) (v : κ → H),
    (∀ (s : ι → 𝕜) (t : κ → 𝕜), (∀ i, ‖s i‖ ≤ 1) → (∀ j, ‖t j‖ ≤ 1) →
      ‖∑ i, ∑ j, a i j * s i * t j‖ ≤ C) → (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
    ‖∑ i, ∑ j, a i j * ⟪u i, v j⟫_𝕜‖ ≤ K * C

section Atoms

variable {κ : Type*} [Fintype κ] {A : κ → Set α} (hA : ∀ j, MeasurableSet (A j))
  (hAμ : ∀ j, μ (A j) ≠ ∞)

include hA hAμ in
/-- For $`y(i) = \sum_j c(i, j) \cdot 1_{A j}` over disjoint sets $`A(j)` of finite measure, the
matrix $`c(i, j) \cdot \mu(A(j))` has scalar bound the weak $`L^1` norm of $`y`. -/
private theorem norm_sum_sum_mul_measureReal_mul_mul_le {ι : Type*} [Fintype ι]
    (hd : Pairwise (Function.onFun Disjoint A)) (c : ι → κ → 𝕜) {s : ι → 𝕜} {t : κ → 𝕜}
    (hs : ∀ i, ‖s i‖ ≤ 1) (ht : ∀ j, ‖t j‖ ≤ 1) :
    ‖∑ i, ∑ j, c i j * μ.real (A j) * s i * t j‖ ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 1
      (fun i ↦ ∑ j, c i j • indicatorConstLp 1 (hA j) (hAμ j) (1 : 𝕜)) := by
  refine le_trans ?_ (TauCeti.norm_sum_smul_le_weakLpNorm_one _ hs)
  -- Regroup `∑ i, s i • y i` along the atoms and use the weighted `ℓ¹` norm.
  have hsy : ∑ i, s i • ∑ j, c i j • indicatorConstLp 1 (hA j) (hAμ j) (1 : 𝕜) =
      ∑ j, (∑ i, s i * c i j) • indicatorConstLp 1 (hA j) (hAμ j) (1 : 𝕜) := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hsy]
  simp only [← TauCeti.indicatorConstLp_smul, smul_eq_mul, mul_one]
  rw [TauCeti.norm_sum_indicatorConstLp_one hA hAμ hd, Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hj : ∑ i, c i j * μ.real (A j) * s i * t j = μ.real (A j) * (∑ i, s i * c i j) * t j := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hj, norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_right (by positivity) (ht j)

include hA hAμ in
/-- The finite-atom case of Grothendieck's theorem, for any constant {lean}`K` in the matrix
inequality: families in the span of the indicator functions of finitely many disjoint sets of
finite measure satisfy the defining inequality of $`1`-summing operators with constant
$`K \cdot \|T\|`. -/
private theorem sum_norm_apply_sum_smul_indicatorConstLp_le {ι : Type*} [Fintype ι] {K : ℝ}
    (hK : MatrixInequality 𝕜 H ι κ K)
    (hd : Pairwise (Function.onFun Disjoint A)) (T : Lp 𝕜 1 μ →L[𝕜] H) (c : ι → κ → 𝕜) :
    ∑ i, ‖T (∑ j, c i j • indicatorConstLp 1 (hA j) (hAμ j) (1 : 𝕜))‖ ≤
      K * ‖T‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 1
        (fun i ↦ ∑ j, c i j • indicatorConstLp 1 (hA j) (hAμ j) (1 : 𝕜)) := by
  set e : κ → Lp 𝕜 1 μ := fun j ↦ indicatorConstLp 1 (hA j) (hAμ j) (1 : 𝕜)
  set y : ι → Lp 𝕜 1 μ := fun i ↦ ∑ j, c i j • e j with hy_def
  rcases (norm_nonneg T).eq_or_lt with hT | hT
  · simp [norm_eq_zero.1 hT.symm]
  have hne (j : κ) : ‖e j‖ = μ.real (A j) := by
    simp [e, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  -- The normalized columns `v j` of `T`.
  set v : κ → H := fun j ↦ ((μ.real (A j) * ‖T‖ : ℝ) : 𝕜)⁻¹ • T (e j) with hv_def
  have hTe (j : κ) : T (e j) = ((μ.real (A j) * ‖T‖ : ℝ) : 𝕜) • v j := by
    rcases eq_or_ne (μ.real (A j)) 0 with h | h
    · simp [h, norm_eq_zero.1 ((hne j).trans h)]
    · have hpos : (0 : ℝ) < μ.real (A j) * ‖T‖ := mul_pos (measureReal_nonneg.lt_of_ne' h) hT
      rw [hv_def, smul_inv_smul₀ (RCLike.ofReal_ne_zero.2 hpos.ne')]
  have hv (j : κ) : ‖v j‖ ≤ 1 := by
    rw [hv_def, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    refine inv_mul_le_one_of_le₀ ?_ (by positivity)
    exact (T.le_opNorm _).trans_eq (by rw [hne, mul_comm])
  -- The unit vectors `u i` norming the images `T (y i)`.
  set u : ι → H := fun i ↦ ((‖T (y i)‖ : ℝ) : 𝕜)⁻¹ • T (y i) with hu_def
  have hu (i : ι) : ‖u i‖ ≤ 1 := by
    rw [hu_def, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  have hTy (i : ι) : ((‖T (y i)‖ : ℝ) : 𝕜) =
      (‖T‖ : 𝕜) * ∑ j, (c i j * μ.real (A j)) * ⟪u i, v j⟫_𝕜 := by
    have hnorm : ((‖T (y i)‖ : ℝ) : 𝕜) = ⟪u i, T (y i)⟫_𝕜 := by
      rw [hu_def, inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, RCLike.conj_ofReal]
      rcases eq_or_ne ‖T (y i)‖ 0 with h | _
      · simp [h]
      · field_simp
    rw [hnorm, hy_def]
    simp only [map_sum, map_smul, hTe, inner_sum, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  calc
    ∑ i, ‖T (y i)‖ = ‖((∑ i, ‖T (y i)‖ : ℝ) : 𝕜)‖ := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)]
    _ = ‖T‖ * ‖∑ i, ∑ j, (c i j * μ.real (A j)) * ⟪u i, v j⟫_𝕜‖ := by
      rw [RCLike.ofReal_sum]
      simp only [hTy, ← Finset.mul_sum, norm_mul, RCLike.norm_ofReal, abs_norm]
    _ ≤ ‖T‖ * (K * TauCeti.weakLpNorm (𝕜 := 𝕜) 1 y) := by
      gcongr
      exact hK (fun i j ↦ c i j * μ.real (A j)) u v
        (fun s t hs ht ↦ norm_sum_sum_mul_measureReal_mul_mul_le hA hAμ hd c hs ht) hu hv
    _ = K * ‖T‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 1 y := by ring

end Atoms

/-- The case of families of simple functions, for any constant {lean}`K` in the matrix inequality:
if each $`x(i)` is the $`i`-th coordinate of an integrable simple function {lean}`G`, then the
families lie in the span of the indicator functions of the nonzero fibres of {lean}`G`. -/
private theorem sum_norm_apply_le_of_simpleFunc {ι : Type*} [Fintype ι] {K : ℝ}
    (hK : ∀ S : Finset (ι → 𝕜), MatrixInequality 𝕜 H ι S K)
    (T : Lp 𝕜 1 μ →L[𝕜] H) (G : SimpleFunc α (ι → 𝕜)) (hG : Integrable G μ)
    (x : ι → Lp 𝕜 1 μ) (hx : ∀ i, x i =ᵐ[μ] fun a ↦ G a i) :
    ∑ i, ‖T (x i)‖ ≤ K * ‖T‖ * TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x := by
  set S : Finset (ι → 𝕜) := G.range.filter fun w ↦ w ≠ 0
  have hA (w : S) : MeasurableSet (G ⁻¹' {w.val}) := G.measurableSet_fiber _
  have hAμ (w : S) : μ (G ⁻¹' {w.val}) ≠ ∞ :=
    (G.measure_preimage_lt_top_of_integrable hG (Finset.mem_filter.1 w.property).2).ne
  have hd : Pairwise (Function.onFun Disjoint fun w : S ↦ G ⁻¹' {w.val}) := fun w w' hww' ↦
    (Set.disjoint_singleton.2 (Subtype.coe_injective.ne hww')).preimage G
  -- Each `x i` is the combination of the indicator functions of the fibres with coefficients
  -- the `i`-th coordinates of the values.
  have hrepr (i : ι) : x i = ∑ w : S, w.val i • indicatorConstLp 1 (hA w) (hAμ w) (1 : 𝕜) := by
    rw [TauCeti.eq_sum_indicatorConstLp_fiber (φ := fun w ↦ w i)
      (fun a ha ↦ by simp [S, G.mem_range_self a] at ha; simp [ha]) hAμ (hx i)]
    simp only [← TauCeti.indicatorConstLp_smul, smul_eq_mul, mul_one]
  obtain rfl : x = _ := funext hrepr
  exact sum_norm_apply_sum_smul_indicatorConstLp_le hA hAμ (hK S) hd T fun i w ↦ w.val i

/-- Grothendieck's theorem for $`L^1` follows from any matrix inequality with a constant {lean}`K`,
by density of simple functions. -/
private theorem summingENorm_one_le_ofReal_mul_norm {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (n : ℕ) (S : Finset (Fin n → 𝕜)), MatrixInequality 𝕜 H (Fin n) S K)
    (T : Lp 𝕜 1 μ →L[𝕜] H) :
    T.summingENorm 1 ≤ ENNReal.ofReal (K * ‖T‖) := by
  rw [summingENorm_le_ofReal_iff (mul_nonneg hK0 (norm_nonneg T))]
  intro n
  -- Both sides are continuous in the family, so it suffices to treat families of simple functions.
  refine (dense_pi Set.univ fun i _ ↦
    Lp.simpleFunc.dense (E := 𝕜) (μ := μ) ENNReal.one_ne_top).induction (fun x hx ↦ ?_)
    (isClosed_le ?_ (continuous_const.mul (TauCeti.continuous_weakLpNorm 1)))
  swap
  · exact continuous_norm.comp ((PiLp.continuous_toLp 1 _).comp
      (continuous_pi fun i ↦ T.continuous.comp (continuous_apply i)))
  -- The family `x` is given by the simple functions `g i`, jointly by `SimpleFunc.pi g`.
  set g : Fin n → SimpleFunc α 𝕜 := fun i ↦ Lp.simpleFunc.toSimpleFunc ⟨x i, hx i trivial⟩
  -- `g i` represents `x i`, the underlying `Lp` class of the subtype element `⟨x i, _⟩`.
  have hg (i : Fin n) : x i =ᵐ[μ] g i :=
    (Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨x i, hx i trivial⟩).symm
  have hG : Integrable (SimpleFunc.pi g) μ := by
    rw [SimpleFunc.coe_pi]
    exact integrable_pi_iff.2 fun i ↦ memLp_one_iff_integrable.1 (Lp.simpleFunc.memLp _)
  rw [PiLp.norm_eq_of_L1]
  exact sum_norm_apply_le_of_simpleFunc (hK n) T (SimpleFunc.pi g) hG x fun i ↦ by
    simpa only [SimpleFunc.pi_apply] using hg i

/-- *Grothendieck's theorem.* Every bounded operator {lean}`T` from $`L^1(\mu)` into an inner
product space over an {name}`RCLike` field is absolutely $`1`-summing, with
$`\pi_1(T) \le 16 \|T\|`. Over $`\mathbb{R}`,
{forward}`ContinuousLinearMap.summingENorm_one_le_ofReal_eight_mul_norm` gives the constant $`8`. -/
theorem summingENorm_one_le_ofReal_sixteen_mul_norm (T : Lp 𝕜 1 μ →L[𝕜] H) :
    T.summingENorm 1 ≤ ENNReal.ofReal (16 * ‖T‖) :=
  summingENorm_one_le_ofReal_mul_norm (by norm_num)
    (fun _ _ a _ _ _ ha hu hv ↦ a.norm_sum_sum_mul_inner_le_sixteen_mul ha hu hv) T

/-- *Grothendieck's theorem* over $`\mathbb{R}`. Every bounded operator {lean}`T` from real
$`L^1(\mu)` into a real inner product space is absolutely $`1`-summing, with
$`\pi_1(T) \le 8 \|T\|`. -/
theorem summingENorm_one_le_ofReal_eight_mul_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : Lp ℝ 1 μ →L[ℝ] H) :
    T.summingENorm 1 ≤ ENNReal.ofReal (8 * ‖T‖) :=
  summingENorm_one_le_ofReal_mul_norm (by norm_num) (fun _ _ a _ _ _ ha hu hv ↦ by
    simpa only [Real.norm_eq_abs] using a.abs_sum_sum_mul_inner_le_eight_mul
      (fun s t hs ht ↦ by
        simpa only [Real.norm_eq_abs] using ha s t (by simpa using hs) (by simpa using ht))
      hu hv) T

end Hilbert

section ContinuousMap

variable {K α 𝕜 : Type*} [TopologicalSpace K] [RCLike 𝕜]
  {m : MeasurableSpace α} {μ : Measure α}

/-- The integral pairing $`(f, h) \mapsto \int T(f)(x) \cdot \Phi^{-1}(h)(x) \, d\mu(x)` induced by
{lean}`T : C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ` and the inverse Gelfand isomorphism $`\Phi^{-1}` =
{lean}`((Lp.gelfandLinearIsometryEquiv 𝕜 μ).symm : C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), 𝕜) ≃ₗᵢ[𝕜] Lp 𝕜 ∞ μ)`.
-/
private noncomputable def integralGelfandBilin (T : C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ) :
    C(K, 𝕜) →ₗ[𝕜] C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), 𝕜) →ₗ[𝕜] 𝕜 :=
  ((mul 𝕜 𝕜).lpPairing μ 1 ∞).toLinearMap₁₂.compl₁₂
    T.toLinearMap (Lp.gelfandLinearIsometryEquiv 𝕜 μ).symm.toLinearEquiv.toLinearMap

/-- Evaluating {lean}`integralGelfandBilin T` integrates {lean}`T f` against
{lean}`(Lp.gelfandLinearIsometryEquiv 𝕜 μ).symm h`. -/
private theorem integralGelfandBilin_apply (T : C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ) (f : C(K, 𝕜))
    (h : C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), 𝕜)) :
    integralGelfandBilin T f h =
      ∫ x, T f x * ((Lp.gelfandLinearIsometryEquiv 𝕜 μ).symm h) x ∂μ := by
  rw [integralGelfandBilin, LinearMap.compl₁₂_apply, toLinearMap₁₂_apply_apply_apply]
  exact lpPairing_mul_eq_integral (𝕜 := 𝕜) (T f) ((Lp.gelfandLinearIsometryEquiv 𝕜 μ).symm h)

variable [CompactSpace K]

/-- {lean}`integralGelfandBilin T` is bounded on
{lean}`C(K, 𝕜) × C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), 𝕜)` with constant $`\|T\|`. -/
private theorem norm_integralGelfandBilin_le (T : C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ) (f : C(K, 𝕜))
    (h : C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), 𝕜)) :
    ‖integralGelfandBilin T f h‖ ≤ ‖T‖ * ‖f‖ * ‖h‖ := by
  set g := (Lp.gelfandLinearIsometryEquiv 𝕜 μ).symm h
  have henorm : ‖integralGelfandBilin T f h‖ₑ ≤ ‖T f‖ₑ * ‖g‖ₑ := by
    rw [integralGelfandBilin_apply, Lp.eNorm_def, Lp.eNorm_def]
    exact TauCeti.enorm_integral_mul_le
  have hreal : ‖integralGelfandBilin T f h‖ ≤ ‖T f‖ * ‖g‖ := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) henorm
    rwa [ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm, toReal_eNorm] at this
  calc
    ‖integralGelfandBilin T f h‖ ≤ ‖T f‖ * ‖g‖ := hreal
    _ ≤ (‖T‖ * ‖f‖) * ‖h‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (T.le_opNorm f) (norm_nonneg h)
    _ = ‖T‖ * ‖f‖ * ‖h‖ := by ring

/-- Grothendieck's $`2`-summing theorem for {lean}`T : C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ` follows from any
compact bilinear Grothendieck inequality with constant $`c \ge 0` on
{lean}`C(K, 𝕜) × C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), 𝕜)`. -/
private theorem summingENorm_two_le_ofReal_mul_norm {c : ℝ} (hc0 : 0 ≤ c)
    (T : C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ)
    (hc : ∀ (n : ℕ)
      (B : C(K, 𝕜) →ₗ[𝕜] C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), 𝕜) →ₗ[𝕜] 𝕜),
      (∀ f h, ‖B f h‖ ≤ ‖T‖ * ‖f‖ * ‖h‖) →
      ∀ (f : Fin n → C(K, 𝕜))
        (h : Fin n → C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), 𝕜)),
        (∀ k, ∑ i, ‖f i k‖ ^ 2 ≤ 1) → (∀ y, ∑ i, ‖h i y‖ ^ 2 ≤ 1) →
        ‖∑ i, B (f i) (h i)‖ ≤ c * ‖T‖) :
    T.summingENorm 2 ≤ ENNReal.ofReal (c * ‖T‖) := by
  rw [summingENorm_le_ofReal_iff (mul_nonneg hc0 (norm_nonneg T))]
  intro n x
  set w : ℝ := TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x
  have hw_nonneg : 0 ≤ w := apply_nonneg (TauCeti.weakLpNorm (𝕜 := 𝕜) (ι := Fin n) 2) x
  rcases hw_nonneg.eq_or_lt with hw0 | hw
  · have hx0 (i : Fin n) : x i = 0 :=
      norm_le_zero_iff.1 ((TauCeti.norm_le_weakLpNorm 2 x i).trans hw0.symm.le)
    have hTx : WithLp.toLp 2 (fun i ↦ T (x i)) = 0 := by
      ext i
      simp [hx0 i]
    simp [hTx, ← hw0]
  · set f : Fin n → C(K, 𝕜) := ((w⁻¹ : ℝ) : 𝕜) • x
    have hwf : TauCeti.weakLpNorm (𝕜 := 𝕜) 2 f ≤ 1 := by
      rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hw.le)]
      exact (inv_mul_cancel₀ hw.ne').le
    have hf (k : K) : ∑ i, ‖f i k‖ ^ 2 ≤ 1 :=
      ContinuousMap.sum_norm_apply_sq_le_one_of_weakLpNorm_two_le_one hwf k
    obtain ⟨g, hg_ae, hg_int⟩ :=
      Lp.exists_ae_sum_norm_sq_le_one_sum_integral_mul_eq (fun i ↦ T (f i))
    set h : Fin n → C(WeakDual.characterSpace ℂ (Lp ℂ ∞ μ), 𝕜) :=
      fun i ↦ Lp.gelfandLinearIsometryEquiv 𝕜 μ (g i)
    have hh (y : WeakDual.characterSpace ℂ (Lp ℂ ∞ μ)) : ∑ i, ‖h i y‖ ^ 2 ≤ 1 :=
      Lp.sum_norm_gelfandLinearIsometryEquiv_sq_le_one hg_ae y
    have hTf : ‖WithLp.toLp 2 (fun i ↦ T (f i))‖ ≤ c * ‖T‖ := by
      calc
        ‖WithLp.toLp 2 (fun i ↦ T (f i))‖ =
            ‖((‖WithLp.toLp 2 (fun i ↦ T (f i))‖ : ℝ) : 𝕜)‖ := by
          rw [RCLike.norm_ofReal, abs_norm]
        _ = ‖∑ i, integralGelfandBilin T (f i) (h i)‖ := by
          rw [← hg_int]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integralGelfandBilin_apply, LinearIsometryEquiv.symm_apply_apply]
        _ ≤ c * ‖T‖ := hc n (integralGelfandBilin T) (norm_integralGelfandBilin_le T) f h hf hh
    have hTx : WithLp.toLp 2 (fun i ↦ T (x i)) =
        ((w : ℝ) : 𝕜) • WithLp.toLp 2 (fun i ↦ T (f i)) := by
      rw [← WithLp.toLp_smul]
      congr 1
      funext i
      simp only [Pi.smul_apply, f, map_smul, smul_smul, ← RCLike.ofReal_mul,
        mul_inv_cancel₀ hw.ne', RCLike.ofReal_one, one_smul]
    calc
      ‖WithLp.toLp 2 (fun i ↦ T (x i))‖ =
          w * ‖WithLp.toLp 2 (fun i ↦ T (f i))‖ := by
        rw [hTx, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hw.le]
      _ ≤ w * (c * ‖T‖) := mul_le_mul_of_nonneg_left hTf hw.le
      _ = c * ‖T‖ * w := by ring

/-- *Grothendieck's theorem* for $`C(K) \to L^1(\mu)`. Every bounded operator {lean}`T` from
$`C(K, \mathbb{k})` on a compact space {lean}`K` into $`L^1(\mu)` over an {name}`RCLike` field is
absolutely $`2`-summing, with $`\pi_2(T) \le 16 \|T\|`. Over $`\mathbb{R}`,
{forward}`ContinuousLinearMap.summingENorm_two_le_ofReal_eight_mul_norm` gives the constant $`8`. -/
theorem summingENorm_two_le_ofReal_sixteen_mul_norm (T : C(K, 𝕜) →L[𝕜] Lp 𝕜 1 μ) :
    T.summingENorm 2 ≤ ENNReal.ofReal (16 * ‖T‖) :=
  summingENorm_two_le_ofReal_mul_norm (by norm_num) T
    fun _ B hB _ _ hf hh ↦ B.norm_sum_apply_apply_le_sixteen_mul (norm_nonneg T) hB hf hh

/-- *Grothendieck's theorem* for $`C(K, \mathbb{R}) \to L^1(\mu, \mathbb{R})`. Every bounded real
linear operator {lean}`T` from $`C(K, \mathbb{R})` on a compact space {lean}`K` into real
$`L^1(\mu)` is absolutely $`2`-summing, with $`\pi_2(T) \le 8 \|T\|`. -/
theorem summingENorm_two_le_ofReal_eight_mul_norm (T : C(K, ℝ) →L[ℝ] Lp ℝ 1 μ) :
    T.summingENorm 2 ≤ ENNReal.ofReal (8 * ‖T‖) :=
  summingENorm_two_le_ofReal_mul_norm (by norm_num) T fun _ B hB _ _ hf hh ↦ by
    simpa only [Real.norm_eq_abs] using B.abs_sum_apply_apply_le_eight_mul (norm_nonneg T)
      (fun f h ↦ by simpa only [Real.norm_eq_abs] using hB f h)
      (by simpa using hf) (by simpa using hh)

end ContinuousMap

end ContinuousLinearMap
