/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Kernel.Dimension
public import TauCeti.Analysis.PDE.Vortex.Sobolev.Scale
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts
import TauCeti.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak $`L^2` kernel of the gauge-fixed vortex operator

At a field $`x`, the gauge-fixed vortex operator $`L_x = d_0^* \oplus d_1`
({forward_lean (ns := TauCeti.Vortex)}`gaugeFixedOperator`) has formal adjoint $`L_x^*`
({forward_lean (ns := TauCeti.Vortex)}`gaugeFixedAdjoint`). Its *weak $`L^2` kernel*
({forward}`TauCeti.Vortex.weakGaugeFixedKernel`) is the orthogonal complement in
$`L^2(\mathbb{C}; \mathbb{R}^4)` of the fields $`L_x^* \eta`, $`\eta` smooth and compactly
supported. As an orthogonal complement in a Hilbert space, it is a closed complete subspace of
$`L^2(\mathbb{C}; \mathbb{R}^4)` with no regularity hypothesis on $`x`
({forward (full := TauCeti.Vortex.isClosed_weakGaugeFixedKernel)}`isClosed_weakGaugeFixedKernel`,
{forward_lean (ns := TauCeti.Vortex)}`CompleteSpace (weakGaugeFixedKernel x)`).

At a continuous field $`x`:

* {forward_lean (ns := TauCeti.Vortex)}`u ∈ weakGaugeFixedKernel x` if and only if
  $`\int \langle u, L_x^* \eta \rangle = 0` for every smooth compactly supported test field $`\eta`
  ({forward}`TauCeti.Vortex.mem_weakGaugeFixedKernel_iff`), and by uniform $`C^1` mollification of
  compactly supported fields the same holds against compactly supported $`C^1` or $`C^2` test fields
  ({forward (full := TauCeti.Vortex.mem_weakGaugeFixedKernel_iff_contDiff_one)}`mem_weakGaugeFixedKernel_iff_contDiff_one`,
  {forward (full := TauCeti.Vortex.mem_weakGaugeFixedKernel_iff_contDiff_two)}`mem_weakGaugeFixedKernel_iff_contDiff_two`).
  Thus the weak kernel consists of the weak solutions
  {name}`TauCeti.Vortex.IsGaugeFixedWeakSolution` of $`L_x w = 0`
  ({forward}`TauCeti.Vortex.isGaugeFixedWeakSolution_zero_iff_mem_weakGaugeFixedKernel`), and the
  minimal weak solutions of $`L_x y = f` are the weak solutions orthogonal to the weak kernel
  ({forward}`TauCeti.Vortex.isMinimalGaugeFixedWeakSolution_iff_mem_orthogonal`). In particular, the
  weak right inverse takes values orthogonal to
  {forward_lean (ns := TauCeti.Vortex)}`weakGaugeFixedKernel x`
  ({forward (full := TauCeti.Vortex.exists_continuousLinearMap_mem_orthogonal_weakGaugeFixedKernel)}`exists_continuousLinearMap_mem_orthogonal_weakGaugeFixedKernel`).
* A $`C^1` square-integrable solution of $`L_x y = 0` lies in
  {forward_lean (ns := TauCeti.Vortex)}`weakGaugeFixedKernel x` by integration by parts
  ({forward (full := TauCeti.Vortex.toLp_mem_weakGaugeFixedKernel_of_gaugeFixedOperator_eq_zero)}`toLp_mem_weakGaugeFixedKernel_of_gaugeFixedOperator_eq_zero`),
  so taking $`L^2` classes maps {forward_lean (ns := TauCeti.Vortex)}`gaugeFixedKernel x`
  injectively into {forward_lean (ns := TauCeti.Vortex)}`weakGaugeFixedKernel x`
  ({forward (full := TauCeti.Vortex.gaugeFixedKernelToLp_mem_weakGaugeFixedKernel)}`gaugeFixedKernelToLp_mem_weakGaugeFixedKernel`,
  {forward (full := TauCeti.Vortex.gaugeFixedKernelToWeak)}`gaugeFixedKernelToWeak`).

At an essentially bounded field these weak solutions lie in $`H^1`
({name}`TauCeti.Vortex.mem_sobolevFields_one_of_integral_inner_gaugeFixedAdjoint_eq`), so this is
also the kernel of $`L_x` acting weakly on $`H^1(\mathbb{C})^4`, the kernel in the Fredholm theory
of $`L_x : H^1 \to L^2`.

At a smooth field whose coordinates have bounded derivatives through order $`3`, the elliptic
bootstrap places every {forward_lean (ns := TauCeti.Vortex)}`u ∈ weakGaugeFixedKernel x` in $`H^4`
and produces a unique $`C^2` classical representative
{forward_lean (ns := TauCeti.Vortex)}`y ∈ gaugeFixedKernel x`, so the weak kernel is the range of
{forward_lean (ns := TauCeti.Vortex)}`gaugeFixedKernelToLp x`
({forward (full := TauCeti.Vortex.range_gaugeFixedKernelToLp)}`range_gaugeFixedKernelToLp`) and
{forward (full := TauCeti.Vortex.gaugeFixedKernelToWeak)}`gaugeFixedKernelToWeak` is a real-linear
isomorphism
({forward (full := TauCeti.Vortex.gaugeFixedKernelEquivWeak)}`gaugeFixedKernelEquivWeak`, an
equivalence {forward_lean (ns := TauCeti.Vortex)}`gaugeFixedKernel x ≃ₗ[ℝ] weakGaugeFixedKernel x`),
equating their dimensions
({forward (full := TauCeti.Vortex.finrank_weakGaugeFixedKernel_eq_finrank_gaugeFixedKernel)}`finrank_weakGaugeFixedKernel_eq_finrank_gaugeFixedKernel`).
When the coordinates have bounded derivatives of every order:

* the elliptic bootstrap places every
  {forward_lean (ns := TauCeti.Vortex)}`u ∈ weakGaugeFixedKernel x` in
  {forward_lean (ns := TauCeti.Vortex)}`sobolevFields s` for all $`s : \mathbb{R}`
  ({forward (full := TauCeti.Vortex.coeFn_mem_sobolevFields_of_mem_weakGaugeFixedKernel)}`coeFn_mem_sobolevFields_of_mem_weakGaugeFixedKernel`)
  and produces a unique smooth classical representative
  {forward_lean (ns := TauCeti.Vortex)}`y ∈ gaugeFixedKernel x`
  ({forward (full := TauCeti.Vortex.exists_contDiff_and_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel)}`exists_contDiff_and_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel`);
* every classical kernel element is smooth and lies in
  {forward_lean (ns := TauCeti.Vortex)}`sobolevFields s` for all $`s : \mathbb{R}`
  ({forward (full := TauCeti.Vortex.contDiff_and_mem_sobolevFields_of_mem_gaugeFixedKernel)}`contDiff_and_mem_sobolevFields_of_mem_gaugeFixedKernel`),
  and the classical kernel on $`C^1 \cap H^s` is independent of the Sobolev order $`s : \mathbb{R}`
  ({forward (full := TauCeti.Vortex.mem_gaugeFixedKernel_iff_mem_sobolevFields)}`mem_gaugeFixedKernel_iff_mem_sobolevFields`).

A continuous field lying in the affine field space $`A_m^k` for every $`k` is such a field, with the
degree-$`m` end framing
({forward (full := TauCeti.Vortex.framedGaugeFixedKernelEquivWeak)}`framedGaugeFixedKernelEquivWeak`).
If its section also satisfies the holomorphicity rows $`\bar\partial_a \alpha = 0`, as at a plane
vortex, its weak $`L^2` kernel is finite-dimensional of real dimension $`2m`
({forward}`TauCeti.Vortex.finiteDimensional_weakGaugeFixedKernel`,
{forward}`TauCeti.Vortex.finrank_weakGaugeFixedKernel_eq_two_mul`). This is the kernel in Taubes's
computation of the real index $`2m` of the linearized vortex operator. At a plane vortex, a field
satisfying the full vortex equation, the cokernel of that operator also vanishes
({name}`TauCeti.Vortex.exists_mem_sobolevFields_one_integral_inner_gaugeFixedAdjoint_eq`).

## Main definitions

* {forward_lean}`TauCeti.Vortex.weakGaugeFixedKernel x`: the weak $`L^2` kernel of $`L_x`.
* {forward}`TauCeti.Vortex.gaugeFixedKernelToWeak`: the injective linear map from
  {forward_lean (ns := TauCeti.Vortex)}`gaugeFixedKernel x` to
  {forward_lean (ns := TauCeti.Vortex)}`weakGaugeFixedKernel x`.
* {forward}`TauCeti.Vortex.gaugeFixedKernelEquivWeak` and
  {forward}`TauCeti.Vortex.framedGaugeFixedKernelEquivWeak`: the elliptic linear equivalence
  {forward_lean (ns := TauCeti.Vortex)}`gaugeFixedKernel x ≃ₗ[ℝ] weakGaugeFixedKernel x`.

## Main results

* {forward}`TauCeti.Vortex.mem_weakGaugeFixedKernel_iff`,
  {forward}`TauCeti.Vortex.mem_weakGaugeFixedKernel_iff_contDiff_one`,
  {forward}`TauCeti.Vortex.mem_weakGaugeFixedKernel_iff_contDiff_two`: at a continuous field, the
  weak kernel consists of the weak solutions of $`L_x u = 0` against compactly supported
  $`C^{\infty}`, $`C^1`, and $`C^2` test fields.
* {forward}`TauCeti.Vortex.isMinimalGaugeFixedWeakSolution_iff_mem_orthogonal`: at a continuous
  field, minimal weak solutions are the weak solutions orthogonal to the weak kernel.
* {forward}`TauCeti.Vortex.range_gaugeFixedKernelToLp`: at a smooth field with bounded derivatives,
  the weak kernel is the space of $`L^2` classes of the classical kernel.
* {forward}`TauCeti.Vortex.mem_gaugeFixedKernel_iff_mem_sobolevFields`: order-independence of the
  kernel on $`C^1 \cap H^s` across all $`s : \mathbb{R}`.
* {forward}`TauCeti.Vortex.finrank_weakGaugeFixedKernel_eq_two_mul_card`,
  {forward}`TauCeti.Vortex.finrank_weakGaugeFixedKernel_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow`,
  {forward}`TauCeti.Vortex.finrank_weakGaugeFixedKernel_eq_two_mul`: exact real dimension $`2 |D|`
  and $`2m` of the weak kernel.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* T. M. Samols, _Vortex scattering_, Comm. Math. Phys. 145 (1992), 149–179, §3.
* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex Filter MeasureTheory Module Set TopologicalSpace
open scoped RealInnerProductSpace ContDiff Topology ENNReal

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### The weak $`L^2` kernel and its testing characterizations -/

/-- *The weak $`L^2` kernel of the gauge-fixed operator* $`L_x = d_0^* \oplus d_1`: the orthogonal
complement in $`L^2(\mathbb{C}; \mathbb{R}^4)` of the $`L^2` classes of the fields $`L_x^* \eta`,
for smooth compactly supported test fields $`\eta`. At a continuous field it consists of the weak
solutions of $`L_x u = 0` ({forward}`mem_weakGaugeFixedKernel_iff`). -/
def weakGaugeFixedKernel (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) :=
  (Submodule.span ℝ {g | ∃ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η ∧
    HasCompactSupport η ∧ (g : ℂ → EuclideanSpace ℝ (Fin 4)) =ᵐ[volume] gaugeFixedAdjoint x η})ᗮ

/-- The defining formula of the weak kernel. -/
theorem weakGaugeFixedKernel_def (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    weakGaugeFixedKernel x =
      (Submodule.span ℝ {g : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) |
        ∃ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
          (g : ℂ → EuclideanSpace ℝ (Fin 4)) =ᵐ[volume] gaugeFixedAdjoint x η})ᗮ :=
  (rfl)

/-- The weak kernel of $`L_x` is a closed subspace of $`L^2(\mathbb{C}; \mathbb{R}^4)`. -/
theorem isClosed_weakGaugeFixedKernel (x : ℂ → EuclideanSpace ℝ (Fin 4)) :
    IsClosed
      (weakGaugeFixedKernel x : Set (Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ))) :=
  Submodule.isClosed_orthogonal _

-- `weakGaugeFixedKernel` is an unexposed semireducible `def` in a `module`, so downstream
-- modules cannot unfold it and typeclass synthesis cannot reach
-- `Submodule.instOrthogonalCompleteSpace`. Because `CompleteSpace` is `Prop`-valued, this
-- instance is definitionally equal to `Submodule.instOrthogonalCompleteSpace` once unfolded
-- (no diamond) and makes `HasOrthogonalProjection` / `orthogonalProjectionOnto` available.
/-- The weak kernel of $`L_x` is a complete subspace of $`L^2(\mathbb{C}; \mathbb{R}^4)`. -/
instance (x : ℂ → EuclideanSpace ℝ (Fin 4)) : CompleteSpace (weakGaugeFixedKernel x) :=
  (isClosed_weakGaugeFixedKernel x).completeSpace_coe

/-- *The weak kernel consists of the weak solutions of $`L_x u = 0`.* At a continuous field
{lean}`x`, a square-integrable field {lean}`u` lies in the weak kernel of $`L_x` exactly when
$`\int \langle u, L_x^* \eta \rangle = 0` for every smooth compactly supported test field $`\eta`.
-/
theorem mem_weakGaugeFixedKernel_iff (hx : Continuous x)
    {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} :
    u ∈ weakGaugeFixedKernel x ↔
      ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ η → HasCompactSupport η →
        ∫ z, ⟪u z, gaugeFixedAdjoint x η z⟫ = 0 := by
  rw [weakGaugeFixedKernel, Submodule.mem_orthogonal]
  refine ⟨fun h η hη hηc ↦ ?_, fun h g hg ↦ ?_⟩
  · -- The field `L_x* η` is continuous with compact support, so it has an `L²` class.
    have hm : MemLp (gaugeFixedAdjoint x η) 2 volume :=
      memLp_gaugeFixedAdjoint hx (hη.of_le (by simp)) hηc
    rw [← L2.inner_toLp u hm, real_inner_comm]
    exact h _ (Submodule.subset_span ⟨η, hη, hηc, hm.coeFn_toLp⟩)
  · induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨η, hη, hηc, hgη⟩ := hg
      rw [L2.inner_def, ← h η hη hηc]
      exact integral_congr_ae (hgη.mono fun z hz ↦ by dsimp only; rw [hz, real_inner_comm])
    | zero => exact inner_zero_left u
    | add g g' _ _ hg hg' => rw [inner_add_left, hg, hg', add_zero]
    | smul c g _ hg => rw [real_inner_smul_left, hg, mul_zero]

/-- Pointwise bound on $`L_x^* \delta` in terms of $`\|\operatorname{fderiv}_{\mathbb{R}} \delta\|`
and $`\|x\| \cdot \|\delta\|`. -/
private theorem norm_gaugeFixedAdjoint_le {δ : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hδ : DifferentiableAt ℝ δ z) :
    ‖gaugeFixedAdjoint x δ z‖ ≤ 4 * ‖fderiv ℝ δ z‖ + 8 * ‖x z‖ * ‖δ z‖ := by
  have hcoord (i : Fin 4) (v : ℂ) (hv : ‖v‖ = 1) :
      |fderiv ℝ (fun w ↦ δ w i) z v| ≤ ‖fderiv ℝ δ z‖ := by
    have hd : fderiv ℝ (fun w ↦ δ w i) z = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ δ z) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z hδ.hasFDerivAt).fderiv
    rw [hd, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (by simpa [hv] using (fderiv ℝ δ z).le_opNorm v)
  have hmul (a b : Fin 4) : |x z a * δ z b| ≤ ‖x z‖ * ‖δ z‖ := by
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul (PiLp.norm_apply_le (x z) a) (PiLp.norm_apply_le (δ z) b)
      (norm_nonneg _) (norm_nonneg _)
  set B : ℝ := 2 * ‖fderiv ℝ δ z‖ + 4 * ‖x z‖ * ‖δ z‖
  have hB : 0 ≤ B := by positivity
  have hj (j : Fin 4) : |gaugeFixedAdjoint x δ z j| ≤ B := by
    have h₁ := fun i ↦ hcoord i 1 norm_one
    have hI := fun i ↦ hcoord i I norm_I
    match j with
    | 0 =>
      rw [gaugeFixedAdjoint_apply_zero, abs_le]
      constructor <;>
        linarith [abs_le.1 (h₁ 0), abs_le.1 (hI 1), abs_le.1 (hmul 2 3), abs_le.1 (hmul 3 2)]
    | 1 =>
      rw [gaugeFixedAdjoint_apply_one, abs_le]
      constructor <;>
        linarith [abs_le.1 (hI 0), abs_le.1 (h₁ 1), abs_le.1 (hmul 2 2), abs_le.1 (hmul 3 3)]
    | 2 =>
      rw [gaugeFixedAdjoint_apply_two, abs_le]
      constructor <;>
        linarith [abs_le.1 (h₁ 2), abs_le.1 (hI 3), abs_le.1 (hmul 1 2), abs_le.1 (hmul 0 3),
          abs_le.1 (hmul 3 0), abs_le.1 (hmul 2 1)]
    | 3 =>
      rw [gaugeFixedAdjoint_apply_three, abs_le]
      constructor <;>
        linarith [abs_le.1 (h₁ 3), abs_le.1 (hI 2), abs_le.1 (hmul 0 2), abs_le.1 (hmul 1 3),
          abs_le.1 (hmul 2 0), abs_le.1 (hmul 3 1)]
  have hsq : ‖gaugeFixedAdjoint x δ z‖ ^ 2 ≤ (2 * B) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    have hsqj (j : Fin 4) : gaugeFixedAdjoint x δ z j ^ 2 ≤ B ^ 2 := by
      have hj' := hj j
      exact sq_le_sq.2 (by rwa [abs_of_nonneg hB])
    nlinarith [hsqj 0, hsqj 1, hsqj 2, hsqj 3]
  have habs := sq_le_sq.1 hsq
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at habs
  linarith

/-- Integral bound for testing $`u \in L^2` against $`L_x^* \delta` when {lean}`δ` is $`C^1` with
support in a compact set {lean}`K` where $`\|x\| \le M` and
$`\|\delta\|, \|D\delta\| \le \varepsilon`. -/
private theorem norm_integral_inner_gaugeFixedAdjoint_le (hx : Continuous x)
    {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : MemLp u 2 volume)
    {K : Set ℂ} (hK : IsCompact K) {M ε : ℝ} (hM : ∀ z ∈ K, ‖x z‖ ≤ M)
    {δ : ℂ → EuclideanSpace ℝ (Fin 4)} (hδ : ContDiff ℝ 1 δ) (hsupp : tsupport δ ⊆ K)
    (hδb : ∀ z ∈ K, ‖δ z‖ ≤ ε) (hdδb : ∀ z ∈ K, ‖fderiv ℝ δ z‖ ≤ ε) :
    ‖∫ z, ⟪u z, gaugeFixedAdjoint x δ z⟫‖ ≤ (4 + 8 * M) * ε * ∫ z in K, ‖u z‖ := by
  have hδc : HasCompactSupport δ := hK.of_isClosed_subset (isClosed_tsupport δ) hsupp
  have hint : Integrable (fun z ↦ ⟪u z, gaugeFixedAdjoint x δ z⟫) volume :=
    hu.integrable_inner
      ((continuous_gaugeFixedAdjoint hx hδ).memLp_of_hasCompactSupport
        (hasCompactSupport_gaugeFixedAdjoint hδc))
  have huK : IntegrableOn (fun z ↦ ‖u z‖) K volume :=
    ((hu.locallyIntegrable one_le_two).integrableOn_isCompact hK).norm
  have hzero (z : ℂ) (hz : z ∉ K) : ⟪u z, gaugeFixedAdjoint x δ z⟫ = 0 := by
    rw [gaugeFixedAdjoint_eq_zero_of_notMem_tsupport (fun h ↦ hz (hsupp h)), inner_zero_right]
  have hpt (z : ℂ) (hz : z ∈ K) :
      ‖⟪u z, gaugeFixedAdjoint x δ z⟫‖ ≤ ((4 + 8 * M) * ε) * ‖u z‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right
      ((norm_gaugeFixedAdjoint_le (hδ.differentiable one_ne_zero z)).trans ?_) (norm_nonneg _)
    nlinarith [hM z hz, hδb z hz, hdδb z hz, norm_nonneg (x z), norm_nonneg (δ z)]
  calc ‖∫ z, ⟪u z, gaugeFixedAdjoint x δ z⟫‖
      = ‖∫ z in K, ⟪u z, gaugeFixedAdjoint x δ z⟫‖ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    _ ≤ ∫ z in K, ‖⟪u z, gaugeFixedAdjoint x δ z⟫‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z in K, ((4 + 8 * M) * ε) * ‖u z‖ :=
        setIntegral_mono_on hint.integrableOn.norm (huK.const_mul _) hK.isClosed.measurableSet hpt
    _ = (4 + 8 * M) * ε * ∫ z in K, ‖u z‖ := integral_const_mul _ _

/-- Continuity of adjoint testing under uniform $`C^1` approximation on a fixed compact set
{lean}`K`. -/
private theorem norm_integral_inner_gaugeFixedAdjoint_sub_le (hx : Continuous x)
    {u : ℂ → EuclideanSpace ℝ (Fin 4)} (hu : MemLp u 2 volume)
    {K : Set ℂ} (hK : IsCompact K) {M ε : ℝ} (hM : ∀ z ∈ K, ‖x z‖ ≤ M)
    {η₁ η₂ : ℂ → EuclideanSpace ℝ (Fin 4)} (hη₁ : ContDiff ℝ 1 η₁) (hη₂ : ContDiff ℝ 1 η₂)
    (hsupp₁ : tsupport η₁ ⊆ K) (hsupp₂ : tsupport η₂ ⊆ K)
    (hdist : ∀ z ∈ K, dist (η₁ z) (η₂ z) ≤ ε ∧ dist (fderiv ℝ η₁ z) (fderiv ℝ η₂ z) ≤ ε) :
    ‖(∫ z, ⟪u z, gaugeFixedAdjoint x η₁ z⟫) - ∫ z, ⟪u z, gaugeFixedAdjoint x η₂ z⟫‖ ≤
      (4 + 8 * M) * ε * ∫ z in K, ‖u z‖ := by
  have hint {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : ContDiff ℝ 1 η) (hsupp : tsupport η ⊆ K) :
      Integrable (fun z ↦ ⟪u z, gaugeFixedAdjoint x η z⟫) volume :=
    hu.integrable_inner
      ((continuous_gaugeFixedAdjoint hx hη).memLp_of_hasCompactSupport
        (hasCompactSupport_gaugeFixedAdjoint (hK.of_isClosed_subset (isClosed_tsupport η) hsupp)))
  have hsub : (∫ z, ⟪u z, gaugeFixedAdjoint x η₁ z⟫) - ∫ z, ⟪u z, gaugeFixedAdjoint x η₂ z⟫ =
      ∫ z, ⟪u z, gaugeFixedAdjoint x (η₁ - η₂) z⟫ := by
    rw [← integral_sub (hint hη₁ hsupp₁) (hint hη₂ hsupp₂)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hadd := gaugeFixedAdjoint_add x (η := η₁ - η₂) (ν := η₂)
      ((hη₁.sub hη₂).differentiable one_ne_zero z) (hη₂.differentiable one_ne_zero z)
    rw [sub_add_cancel] at hadd
    dsimp only
    rw [hadd, inner_add_right, add_sub_cancel_right]
  rw [hsub]
  have hsupp : tsupport (η₁ - η₂) ⊆ K := by
    rw [sub_eq_add_neg]
    exact (tsupport_add η₁ (-η₂)).trans
      (union_subset hsupp₁ ((tsupport_neg η₂).trans_subset hsupp₂))
  refine norm_integral_inner_gaugeFixedAdjoint_le hx hu hK hM (hη₁.sub hη₂) hsupp
    (fun z hz ↦ by simpa [dist_eq_norm] using (hdist z hz).1)
    (fun z hz ↦ ?_)
  rw [fderiv_sub (hη₁.differentiable one_ne_zero z) (hη₂.differentiable one_ne_zero z)]
  simpa [dist_eq_norm] using (hdist z hz).2

/-- *Testing against $`C^1` fields.* At a continuous field {lean}`x`, a square-integrable field
{lean}`u` lies in {lean}`weakGaugeFixedKernel x` if and only if
$`\int \langle u, L_x^* \eta \rangle = 0` for every compactly supported $`C^1` test field $`\eta`.
-/
theorem mem_weakGaugeFixedKernel_iff_contDiff_one (hx : Continuous x)
    {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} :
    u ∈ weakGaugeFixedKernel x ↔
      ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 1 η → HasCompactSupport η →
        ∫ z, ⟪u z, gaugeFixedAdjoint x η z⟫ = 0 := by
  rw [mem_weakGaugeFixedKernel_iff hx]
  refine ⟨fun hu η hη hηc ↦ ?_, fun hu η hη hηc ↦ hu η (hη.of_le (by simp)) hηc⟩
  set K₁ : Set ℂ := Metric.cthickening 1 (tsupport η)
  have hK₁ : IsCompact K₁ := hηc.isCompact.cthickening
  obtain ⟨M₀, hM₀⟩ := hK₁.exists_bound_of_continuousOn hx.continuousOn
  set M : ℝ := max M₀ 0
  have hM (z : ℂ) (hz : z ∈ K₁) : ‖x z‖ ≤ M := (hM₀ z hz).trans (le_max_left _ _)
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  set U : ℝ := ∫ z in K₁, ‖u z‖
  have : 0 ≤ U := setIntegral_nonneg Metric.isClosed_cthickening.measurableSet fun _ _ ↦
    norm_nonneg _
  refine eq_of_abs_sub_le_all fun r hr ↦ ?_
  set C : ℝ := (4 + 8 * M) * (U + 1)
  have hC : 0 < C := by positivity
  obtain ⟨φ, hφK, hφε⟩ := hη.exists_testFunction_dist_le_and_dist_fderiv_le
    (Ω := (⊤ : Opens ℂ)) hηc.isCompact Subset.rfl zero_lt_one (subset_univ _) (div_pos hr hC)
  have hφ0 : ∫ z, ⟪u z, gaugeFixedAdjoint x φ z⟫ = 0 :=
    hu φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport
  have hbound := norm_integral_inner_gaugeFixedAdjoint_sub_le hx (Lp.memLp u) hK₁ hM
    (φ.contDiff.of_le (by simp)) hη hφK (Metric.self_subset_cthickening (tsupport η))
    fun z _ ↦ hφε z
  rw [hφ0, zero_sub, norm_neg, Real.norm_eq_abs] at hbound
  rw [sub_zero]
  refine hbound.trans ?_
  have hle : (4 + 8 * M) * U ≤ C := by simp only [C]; nlinarith [hM_nonneg]
  calc (4 + 8 * M) * (r / C) * U = r * ((4 + 8 * M) * U / C) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left ((div_le_one hC).2 hle) hr.le
    _ = r := mul_one r

/-- *Testing against $`C^2` fields.* At a continuous field {lean}`x`, a square-integrable field
{lean}`u` lies in {lean}`weakGaugeFixedKernel x` if and only if
$`\int \langle u, L_x^* \eta \rangle = 0` for every compactly supported $`C^2` test field $`\eta`.
This matches the $`C^2` test fields of the weak solutions
{name}`TauCeti.Vortex.IsGaugeFixedWeakSolution` of the weak right inverse. -/
theorem mem_weakGaugeFixedKernel_iff_contDiff_two (hx : Continuous x)
    {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} :
    u ∈ weakGaugeFixedKernel x ↔
      ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
        ∫ z, ⟪u z, gaugeFixedAdjoint x η z⟫ = 0 :=
  ⟨fun hu η hη hηc ↦ (mem_weakGaugeFixedKernel_iff_contDiff_one hx).1 hu η
    (hη.of_le (by norm_num)) hηc,
   fun hu ↦ (mem_weakGaugeFixedKernel_iff hx).2 fun η hη hηc ↦ hu η (hη.of_le (by simp)) hηc⟩

/-- *The weak kernel consists of the weak solutions of $`L_x w = 0`.* At a continuous field, a
square-integrable field lies in the weak kernel of $`L_x` exactly when it is a weak solution of
$`L_x w = 0` in the sense of {name}`TauCeti.Vortex.IsGaugeFixedWeakSolution`. -/
theorem isGaugeFixedWeakSolution_zero_iff_mem_weakGaugeFixedKernel (hx : Continuous x)
    {w : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} :
    IsGaugeFixedWeakSolution volume x 0 w ↔ w ∈ weakGaugeFixedKernel x := by
  rw [isGaugeFixedWeakSolution_zero_iff, mem_weakGaugeFixedKernel_iff_contDiff_two hx]

/-- *Minimal weak solutions are the weak solutions orthogonal to the weak kernel.* At a
continuous field, a minimal weak solution of $`L_x y = f` is a weak solution lying in the
orthogonal complement of {lean}`weakGaugeFixedKernel x`. -/
theorem isMinimalGaugeFixedWeakSolution_iff_mem_orthogonal (hx : Continuous x)
    {f y : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} :
    IsMinimalGaugeFixedWeakSolution volume x f y ↔
      IsGaugeFixedWeakSolution volume x f y ∧ y ∈ (weakGaugeFixedKernel x)ᗮ := by
  rw [isMinimalGaugeFixedWeakSolution_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.mem_orthogonal']
  refine forall_congr' fun w ↦ ?_
  rw [isGaugeFixedWeakSolution_zero_iff_mem_weakGaugeFixedKernel hx, L2.inner_def]

/-- *The weak right inverse takes values orthogonal to {lean}`weakGaugeFixedKernel x`.* At a $`C^1`
solution {lean}`x` of the plane vortex equation with $`|\alpha|^2 \to 1` at infinity, there is a
bounded right inverse $`Q` on $`L^2(\mathbb{C}; \mathbb{R}^4)` such that $`Q(f)` is a weak solution
of $`L_x y = f` lying in {lean}`(weakGaugeFixedKernel x)ᗮ` for every $`f \in L^2`. -/
theorem exists_continuousLinearMap_mem_orthogonal_weakGaugeFixedKernel (hx : ContDiff ℝ 1 x)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ Q : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) →L[ℝ]
        Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ),
      ∀ f, IsGaugeFixedWeakSolution volume x f (Q f) ∧ Q f ∈ (weakGaugeFixedKernel x)ᗮ := by
  obtain ⟨Q, hQ⟩ := exists_continuousLinearMap_isMinimalGaugeFixedWeakSolution
    (μ := volume) hx hsol hlim
  exact ⟨Q, fun f ↦ (isMinimalGaugeFixedWeakSolution_iff_mem_orthogonal hx.continuous).1 (hQ f)⟩

/-! ### From the classical kernel to the weak kernel -/

/-- A square-integrable $`C^1` solution of $`L_x y = 0` represents an element of
{lean}`weakGaugeFixedKernel x`. -/
theorem toLp_mem_weakGaugeFixedKernel_of_gaugeFixedOperator_eq_zero (hx : Continuous x)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ 1 y) (hy₂ : MemLp y 2 volume)
    (hker : ∀ z, gaugeFixedOperator x y z = 0) :
    hy₂.toLp y ∈ weakGaugeFixedKernel x := by
  rw [mem_weakGaugeFixedKernel_iff hx]
  intro η hη hηc
  have hae : ∫ z, ⟪(hy₂.toLp y : ℂ → EuclideanSpace ℝ (Fin 4)) z, gaugeFixedAdjoint x η z⟫ =
      ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ :=
    integral_congr_ae (hy₂.coeFn_toLp.mono fun _ hz ↦ by simp only [hz])
  rw [hae, ← integral_inner_gaugeFixedOperator hy (hη.of_le (by simp)) (.inr hηc)]
  simp [hker]

/-- *Classical kernel elements are weak solutions.* At a continuous field, the $`L^2` class of a
$`C^2` square-integrable solution of $`L_x y = 0` lies in the weak kernel of $`L_x`. -/
theorem gaugeFixedKernelToLp_mem_weakGaugeFixedKernel (hx : Continuous x)
    (y : gaugeFixedKernel x) : gaugeFixedKernelToLp x y ∈ weakGaugeFixedKernel x := by
  rw [gaugeFixedKernelToLp_apply]
  exact toLp_mem_weakGaugeFixedKernel_of_gaugeFixedOperator_eq_zero hx
    ((mem_gaugeFixedKernel.1 y.property).1.of_le one_le_two)
    (memLp_of_mem_gaugeFixedKernel y.property) (mem_gaugeFixedKernel.1 y.property).2.2

/-- The real-linear map sending a classical solution {forward_lean}`y ∈ gaugeFixedKernel x` to its
$`L^2` equivalence class in {lean}`weakGaugeFixedKernel x`. -/
def gaugeFixedKernelToWeak (hx : Continuous x) :
    gaugeFixedKernel x →ₗ[ℝ] weakGaugeFixedKernel x :=
  (gaugeFixedKernelToLp x).codRestrict (weakGaugeFixedKernel x)
    (gaugeFixedKernelToLp_mem_weakGaugeFixedKernel hx)

/-- The underlying $`L^2` class of {lean}`gaugeFixedKernelToWeak hx y` is
{lean}`gaugeFixedKernelToLp x y`. -/
@[simp]
theorem coe_gaugeFixedKernelToWeak (hx : Continuous x) (y : gaugeFixedKernel x) :
    (gaugeFixedKernelToWeak hx y : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) =
      gaugeFixedKernelToLp x y := by
  rfl

/-- {name}`gaugeFixedKernelToWeak` sends {forward_lean}`y ∈ gaugeFixedKernel x` to an $`L^2` class
agreeing almost everywhere with {lean}`y`. -/
theorem coe_gaugeFixedKernelToWeak_ae_eq (hx : Continuous x) (y : gaugeFixedKernel x) :
    ((gaugeFixedKernelToWeak hx y : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) :
      ℂ → EuclideanSpace ℝ (Fin 4)) =ᵐ[volume] (y : ℂ → EuclideanSpace ℝ (Fin 4)) := by
  rw [coe_gaugeFixedKernelToWeak]
  exact coeFn_gaugeFixedKernelToLp y

/-- {name}`gaugeFixedKernelToWeak` is injective: continuous functions agreeing almost everywhere on
$`\mathbb{C}` are equal everywhere. -/
theorem gaugeFixedKernelToWeak_injective (hx : Continuous x) :
    Function.Injective (gaugeFixedKernelToWeak hx) := by
  rw [gaugeFixedKernelToWeak, LinearMap.injective_codRestrict_iff]
  exact gaugeFixedKernelToLp_injective x

/-! ### Elliptic bootstrap and equivalence of weak and classical kernels -/

/-- Finite-order elliptic bootstrap for the weak kernel: at a smooth field {lean}`x` whose
coordinates have bounded derivatives through order {lean}`k`, every
{lean}`u ∈ weakGaugeFixedKernel x` lies in {lean}`sobolevFields (k + 1)`. -/
private theorem coeFn_mem_sobolevFields_natCast_add_one_of_mem_weakGaugeFixedKernel (k : ℕ)
    (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ k, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} (hu : u ∈ weakGaugeFixedKernel x) :
    (u : ℂ → EuclideanSpace ℝ (Fin 4)) ∈ sobolevFields ((k : ℝ) + 1) :=
  mem_sobolevFields_natCast_add_one_of_integral_inner_gaugeFixedAdjoint_eq k hx hbound
    (Lp.memLp u) (zero_mem _) fun η hη hηc ↦ by
      simpa using (mem_weakGaugeFixedKernel_iff hx.continuous).1 hu η hη hηc

/-- *Sobolev regularity of the weak kernel.* At a smooth field {lean}`x` whose coordinates have
bounded iterated derivatives of each order, every {lean}`u ∈ weakGaugeFixedKernel x` lies in
{lean}`sobolevFields s` for every real order {lean}`s`. -/
theorem coeFn_mem_sobolevFields_of_mem_weakGaugeFixedKernel (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} (hu : u ∈ weakGaugeFixedKernel x)
    (s : ℝ) :
    (u : ℂ → EuclideanSpace ℝ (Fin 4)) ∈ sobolevFields s :=
  sobolevFields_mono (by linarith [Nat.le_ceil s])
    (coeFn_mem_sobolevFields_natCast_add_one_of_mem_weakGaugeFixedKernel ⌈s⌉₊ hx
      (fun i n _ ↦ hbound i n) hu)

/-- *Smooth classical representative of a weak kernel element.* At a smooth field {lean}`x` whose
coordinates have bounded iterated derivatives of each order, every
{lean}`u ∈ weakGaugeFixedKernel x` agrees almost everywhere with a smooth field
{forward_lean}`y ∈ gaugeFixedKernel x` lying in {forward_lean}`sobolevFields s` for all
$`s : \mathbb{R}`. -/
theorem exists_contDiff_and_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel
    (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} (hu : u ∈ weakGaugeFixedKernel x) :
    ∃ y : ℂ → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ ∞ y ∧ (∀ s, y ∈ sobolevFields s) ∧ y ∈ gaugeFixedKernel x ∧ u =ᵐ[volume] y := by
  obtain ⟨y, hys, huy, hyk, hker⟩ :=
    exists_contDiff_ae_eq_of_integral_inner_gaugeFixedAdjoint_eq hx hbound (Lp.memLp u)
      (fun _ ↦ zero_mem _) continuous_zero fun η hη hηc ↦ by
        simpa using (mem_weakGaugeFixedKernel_iff hx.continuous).1 hu η hη hηc
  have hyS (s : ℝ) : y ∈ sobolevFields s := sobolevFields_mono (Nat.le_ceil s) (hyk ⌈s⌉₊)
  exact ⟨y, hys, hyS,
    mem_gaugeFixedKernel.2 ⟨hys.of_le (by simp), memLp_of_mem_sobolevFields (hyS 0), hker⟩, huy⟩

/-- At a smooth field {lean}`x` whose coordinates have bounded derivatives through order $`3`, every
{lean}`u ∈ weakGaugeFixedKernel x` agrees almost everywhere with a $`C^2` square-integrable
classical solution {forward_lean}`y ∈ gaugeFixedKernel x`. -/
private theorem exists_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel
    (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} (hu : u ∈ weakGaugeFixedKernel x) :
    ∃ y ∈ gaugeFixedKernel x, (u : ℂ → EuclideanSpace ℝ (Fin 4)) =ᵐ[volume] y := by
  have h4 : (u : ℂ → EuclideanSpace ℝ (Fin 4)) ∈ sobolevFields 4 := by
    have h31 : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
    rw [← h31]
    exact coeFn_mem_sobolevFields_natCast_add_one_of_mem_weakGaugeFixedKernel 3 hx hbound hu
  obtain ⟨y, hycd, hae⟩ := exists_contDiff_ae_eq_of_mem_sobolevFields (n := 2) (by norm_num) h4
  have hyker : ∀ z, gaugeFixedOperator x y z = 0 :=
    (forall_integral_inner_gaugeFixedAdjoint_eq_iff (μ := volume) hx.continuous
      (hycd.of_le one_le_two) continuous_const).1 fun η hη hηc ↦ by
        have hEq : ∫ z, ⟪(u : ℂ → EuclideanSpace ℝ (Fin 4)) z, gaugeFixedAdjoint x η z⟫ =
            ∫ z, ⟪y z, gaugeFixedAdjoint x η z⟫ :=
          integral_congr_ae (hae.mono fun z hz ↦ congrArg (⟪·, gaugeFixedAdjoint x η z⟫) hz)
        rw [← hEq, (mem_weakGaugeFixedKernel_iff hx.continuous).1 hu η hη hηc]
        simp only [inner_zero_left, integral_zero]
  exact ⟨y, mem_gaugeFixedKernel.2 ⟨hycd, (Lp.memLp u).ae_eq hae, hyker⟩, hae⟩

/-- *Weak and classical $`L^2` kernels coincide.* Let {lean}`x` be a smooth field whose coordinates
have bounded derivatives through order $`3`. Then every weak $`L^2` solution of $`L_x u = 0` is the
$`L^2` class of a $`C^2` square-integrable classical solution: the weak kernel of $`L_x` is the
image of its classical kernel {lean}`gaugeFixedKernel x`. -/
theorem range_gaugeFixedKernelToLp (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) :
    LinearMap.range (gaugeFixedKernelToLp x) = weakGaugeFixedKernel x := by
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rintro _ ⟨y, rfl⟩
    exact gaugeFixedKernelToLp_mem_weakGaugeFixedKernel hx.continuous y
  obtain ⟨y, hyK, huy⟩ :=
    exists_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel hx hbound hu
  exact ⟨⟨y, hyK⟩, Lp.ext ((coeFn_gaugeFixedKernelToLp ⟨y, hyK⟩).trans huy.symm)⟩

/-- At a smooth field {lean}`x` with bounded derivatives through order $`3`,
{name}`gaugeFixedKernelToWeak` is surjective. -/
theorem gaugeFixedKernelToWeak_surjective (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) :
    Function.Surjective (gaugeFixedKernelToWeak hx.continuous) := by
  intro u
  have hu : (u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) ∈
      LinearMap.range (gaugeFixedKernelToLp x) :=
    (range_gaugeFixedKernelToLp hx hbound).symm ▸ u.property
  obtain ⟨y, hy⟩ := hu
  exact ⟨y, Subtype.ext hy⟩

/-- *Elliptic identification of classical and weak kernels.* At a smooth field {lean}`x` whose
coordinates have bounded iterated derivatives through order $`3`, {name}`gaugeFixedKernelToWeak` is
a real-linear isomorphism {lean}`gaugeFixedKernel x ≃ₗ[ℝ] weakGaugeFixedKernel x`. -/
def gaugeFixedKernelEquivWeak (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) :
    gaugeFixedKernel x ≃ₗ[ℝ] weakGaugeFixedKernel x :=
  LinearEquiv.ofBijective (gaugeFixedKernelToWeak hx.continuous)
    ⟨gaugeFixedKernelToWeak_injective hx.continuous, gaugeFixedKernelToWeak_surjective hx hbound⟩

/-- {name}`gaugeFixedKernelEquivWeak` agrees with {name}`gaugeFixedKernelToWeak` on every element.
-/
@[simp]
theorem gaugeFixedKernelEquivWeak_apply (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (y : gaugeFixedKernel x) :
    gaugeFixedKernelEquivWeak hx hbound y = gaugeFixedKernelToWeak hx.continuous y :=
  LinearEquiv.ofBijective_apply _ y

/-- {name}`gaugeFixedKernelEquivWeak` sends {forward_lean}`y ∈ gaugeFixedKernel x` to its $`L^2`
equivalence class. -/
theorem coe_gaugeFixedKernelEquivWeak_ae_eq (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (y : gaugeFixedKernel x) :
    ((gaugeFixedKernelEquivWeak hx hbound y :
      Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) :
        ℂ → EuclideanSpace ℝ (Fin 4)) =ᵐ[volume] (y : ℂ → EuclideanSpace ℝ (Fin 4)) := by
  rw [gaugeFixedKernelEquivWeak_apply]
  exact coe_gaugeFixedKernelToWeak_ae_eq hx.continuous y

/-- At a smooth field with bounded derivatives through order $`3`, the weak kernel of $`L_x` has
the dimension of its classical kernel. -/
theorem finrank_weakGaugeFixedKernel_eq_finrank_gaugeFixedKernel (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C) :
    finrank ℝ (weakGaugeFixedKernel x) = finrank ℝ (gaugeFixedKernel x) :=
  (gaugeFixedKernelEquivWeak hx hbound).finrank_eq.symm

/-- *Smoothness and all-order Sobolev regularity of the classical kernel.* At a smooth field
{lean}`x` with bounded derivatives, every {lean}`y ∈ gaugeFixedKernel x` is smooth and lies in
{forward_lean}`sobolevFields s` for every real order $`s`. -/
theorem contDiff_and_mem_sobolevFields_of_mem_gaugeFixedKernel (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    {y : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : y ∈ gaugeFixedKernel x) :
    ContDiff ℝ ∞ y ∧ ∀ s, y ∈ sobolevFields s := by
  set u := gaugeFixedKernelToWeak hx.continuous ⟨y, hy⟩
  obtain ⟨y', hy's, hy'S, -, huy'⟩ :=
    exists_contDiff_and_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel hx hbound u.property
  have hae : y' =ᵐ[volume] y :=
    huy'.symm.trans (coe_gaugeFixedKernelToWeak_ae_eq hx.continuous ⟨y, hy⟩)
  have heq : y' = y :=
    (hy's.continuous.ae_eq_iff_eq volume (continuous_of_mem_gaugeFixedKernel hy)).1 hae
  exact heq ▸ ⟨hy's, hy'S⟩

/-- *Order-independence of the Sobolev kernel.* At a smooth field {lean}`x` with bounded
derivatives, a field {lean}`y` lies in {lean}`gaugeFixedKernel x` if and only if {lean}`y` is
$`C^1`, lies in {lean}`sobolevFields s`, and satisfies $`L_x y = 0` pointwise, independently of the
Sobolev order $`s : \mathbb{R}`. -/
theorem mem_gaugeFixedKernel_iff_mem_sobolevFields (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (s : ℝ) {y : ℂ → EuclideanSpace ℝ (Fin 4)} :
    y ∈ gaugeFixedKernel x ↔
      ContDiff ℝ 1 y ∧ y ∈ sobolevFields s ∧ ∀ z, gaugeFixedOperator x y z = 0 := by
  refine ⟨fun hy ↦ ?_, fun ⟨hy₁, hyS, hker⟩ ↦ ?_⟩
  · obtain ⟨hys, hyall⟩ := contDiff_and_mem_sobolevFields_of_mem_gaugeFixedKernel hx hbound hy
    exact ⟨hys.of_le (by simp), hyall s, (mem_gaugeFixedKernel.1 hy).2.2⟩
  · have hy₂ : MemLp y 2 volume := memLp_of_mem_sobolevFields hyS
    have hu : hy₂.toLp y ∈ weakGaugeFixedKernel x :=
      toLp_mem_weakGaugeFixedKernel_of_gaugeFixedOperator_eq_zero hx.continuous hy₁ hy₂ hker
    obtain ⟨y', hy's, -, hy'k, huy'⟩ :=
      exists_contDiff_and_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel hx hbound hu
    have heq : y' = y :=
      (hy's.continuous.ae_eq_iff_eq volume hy₁.continuous).1 (huy'.symm.trans hy₂.coeFn_toLp)
    exact heq ▸ hy'k

/-! ### Dimension of the weak kernel under asymptotic conditions -/

/-- *Finite-dimensionality of the weak gauge-fixed kernel under $`|\alpha|^2 \to 1`.* Let {lean}`x`
be a smooth field with bounded derivatives satisfying $`\bar\partial_a \alpha = 0` and
$`|\alpha|^2 \to 1` at infinity. Then {lean}`weakGaugeFixedKernel x` is finite-dimensional over
$`\mathbb{R}`. -/
theorem finiteDimensional_weakGaugeFixedKernel_of_tendsto_normSq (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hlim : Tendsto (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    FiniteDimensional ℝ (weakGaugeFixedKernel x) := by
  have := finiteDimensional_of_gaugeFixedOperator_eq_zero (μ := volume) (hx.of_le (by simp)) hhol
    hlim fun _ ↦ mem_gaugeFixedKernel.1
  exact (gaugeFixedKernelEquivWeak hx fun i n _ ↦ hbound i n).finiteDimensional

/-- *The exact real dimension $`2 |D|` of the weak gauge-fixed kernel.* Let {lean}`x` be a smooth
field with bounded derivatives, satisfying $`\bar\partial_a \alpha = 0`, $`|\alpha|^2 \to 1` at
infinity, and section zero divisor {lean}`D`. Then {lean}`weakGaugeFixedKernel x` has real dimension
$`2 |D|`. -/
theorem finrank_weakGaugeFixedKernel_eq_two_mul_card (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hlim : Tendsto (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z) :
    finrank ℝ (weakGaugeFixedKernel x) = 2 * Multiset.card D := by
  rw [finrank_weakGaugeFixedKernel_eq_finrank_gaugeFixedKernel hx fun i n _ ↦ hbound i n,
    finrank_gaugeFixedKernel_eq_two_mul_card hx hhol hlim hD]

/-- *The exact real dimension $`2m` of the weak kernel under the degree-{lean}`m` end framing.* Let
{lean}`x` be a smooth field with bounded derivatives satisfying $`\bar\partial_a \alpha = 0` and the
degree-{lean}`m` end framing $`\alpha(z) (z / |z|)^{-m} \to 1`. Then {lean}`weakGaugeFixedKernel x`
has real dimension $`2m`. -/
theorem finrank_weakGaugeFixedKernel_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow {m : ℕ}
    (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1)) :
    finrank ℝ (weakGaugeFixedKernel x) = 2 * m := by
  rw [finrank_weakGaugeFixedKernel_eq_finrank_gaugeFixedKernel hx fun i n _ ↦ hbound i n,
    finrank_gaugeFixedKernel_eq_two_mul hx hhol hframe]

/-! ### The weak kernel at a plane vortex -/

variable {f : ContDiffBump (0 : ℝ)} {m : ℕ}

/-- *Dimension $`2m` of {lean}`gaugeFixedKernel x` on {name}`framedFieldSpace`.* For $`s > 1`, at
any smooth field {lean}`x ∈ framedFieldSpace f m s` satisfying $`\bar\partial_a \alpha = 0`,
{lean}`gaugeFixedKernel x` has real dimension $`2m`. -/
theorem finrank_gaugeFixedKernel_eq_two_mul_of_mem_framedFieldSpace
    {s : ℝ} (hs : 1 < s) (hx : x ∈ framedFieldSpace f m s) (hxs : ContDiff ℝ ∞ x)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0) :
    finrank ℝ (gaugeFixedKernel x) = 2 * m :=
  finrank_gaugeFixedKernel_eq_two_mul hxs hhol
    (tendsto_sectionValue_mul_inv_pow hs hx hxs.continuous)

/-- *Equivalence of classical and weak kernels for fields in every $`A_m^k`.* A continuous field
{lean}`x` lying in {forward_lean}`framedFieldSpace f m k` for every natural order $`k` (such as a
Coulomb-gauge plane vortex, by
{name (scope := "TauCeti.Analysis.PDE.Vortex.Bootstrap")}`TauCeti.Vortex.mem_framedFieldSpace_of_equation_eq_zero`)
is smooth with bounded derivatives of all orders, so
{lean}`gaugeFixedKernel x ≃ₗ[ℝ] weakGaugeFixedKernel x`. -/
def framedGaugeFixedKernelEquivWeak (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k) :
    gaugeFixedKernel x ≃ₗ[ℝ] weakGaugeFixedKernel x :=
  gaugeFixedKernelEquivWeak (contDiff_of_forall_mem_framedFieldSpace hx hmem) fun i n _ ↦
    exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace hx hmem i n

/-- {name}`framedGaugeFixedKernelEquivWeak` agrees with {name}`gaugeFixedKernelToWeak` on every
element. -/
@[simp]
theorem framedGaugeFixedKernelEquivWeak_apply (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k) (y : gaugeFixedKernel x) :
    framedGaugeFixedKernelEquivWeak hx hmem y = gaugeFixedKernelToWeak hx y := by
  simp [framedGaugeFixedKernelEquivWeak]

/-- *The weak kernel at a plane vortex is finite-dimensional.* Let {lean}`x` be a continuous field
lying in the affine field space $`A_m^k` for every $`k` whose section satisfies the holomorphicity
rows $`\bar\partial_a \alpha = 0`, for instance a continuous plane vortex lying in every $`A_m^k`.
Then the weak $`L^2` kernel of $`L_x` is finite-dimensional. -/
theorem finiteDimensional_weakGaugeFixedKernel (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0) :
    FiniteDimensional ℝ (weakGaugeFixedKernel x) := by
  have hxs := contDiff_of_forall_mem_framedFieldSpace hx hmem
  have := finiteDimensional_gaugeFixedKernel (hxs.of_le (by simp)) hhol
    (tendsto_sectionValue_mul_inv_pow one_lt_two (by exact_mod_cast hmem 2) hx)
  exact (framedGaugeFixedKernelEquivWeak hx hmem).finiteDimensional

/-- *The weak kernel at a plane vortex has dimension $`2m`* (Taubes). Let {lean}`x` be a continuous
field lying in the affine field space $`A_m^k` for every $`k` whose section satisfies the
holomorphicity rows $`\bar\partial_a \alpha = 0`, for instance a continuous plane vortex lying in
every $`A_m^k`. Then the weak $`L^2` kernel of $`L_x` has real dimension $`2m`, the dimension of the
divisor space $`\operatorname{Sym}^m \mathbb{C}`. -/
theorem finrank_weakGaugeFixedKernel_eq_two_mul (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0) :
    finrank ℝ (weakGaugeFixedKernel x) = 2 * m := by
  rw [← (framedGaugeFixedKernelEquivWeak hx hmem).finrank_eq]
  exact finrank_gaugeFixedKernel_eq_two_mul_of_mem_framedFieldSpace (s := (2 : ℝ)) one_lt_two
    (by exact_mod_cast hmem 2) (contDiff_of_forall_mem_framedFieldSpace hx hmem) hhol

end TauCeti.Vortex
