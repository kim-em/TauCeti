/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Parametric.Basic
import TauCeti.Analysis.Pseudodifferential.FourierSchur
import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
import TauCeti.Analysis.Sobolev.BesselPotential.Extension
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev mapping of pseudodifferential operators with compact spatial support

Let $`a` be a symbol of order $`m` on $`\mathbb{R}^n` ({name}`TauCeti.Symbol` with parameters $`n`,
$`V`, $`W` and $`m`) that vanishes for positions outside a compact set, with values in operators
between complex Hilbert spaces $`V` and $`W`. Its left quantization $`\operatorname{Op}(a)`, defined
on Schwartz functions by {name}`TauCeti.quantizeSchwartzValue`, extends to a bounded operator
$`H^s(\mathbb{R}^n; V) \to H^{s - m}(\mathbb{R}^n; W)` between Mathlib's Bessel-potential spaces,
for every real $`s` ({forward}`TauCeti.Symbol.quantizeSobolev`). The order $`m` of the symbol is
thus the number of derivatives $`\operatorname{Op}(a)` loses.

The same holds for finite-dimensional complex normed $`V` and $`W`, whose norms need not come from
inner products ({forward}`TauCeti.Symbol.exists_quantizeSobolev`): isomorphisms with $`\mathbb{C}^k`
and $`\mathbb{C}^l` induce isomorphisms of the Bessel-potential spaces
({name}`BesselPotentialSpace.postcomp`) and conjugate $`a` to a symbol between Hilbert spaces
({name}`TauCeti.Symbol.map`).

## The Fourier argument

For a fixed frequency $`\xi`, the position slice $`x \mapsto a(x, \xi)` is smooth with support in a
fixed compact set, so its Fourier transform $`\hat{a}(\eta, \xi)` decays rapidly in $`\eta`; the
symbol estimates in the position give, for every $`N`,
$`(1 + \|\eta\|)^N \|\hat{a}(\eta, \xi)\| \le C_N \langle\xi\rangle^m`
({forward}`TauCeti.Symbol.HasCompactSpatialSupport.exists_one_add_norm_pow_mul_norm_fourier_le`),
where $`\langle\xi\rangle = (1 + \|\xi\|^2)^{1 / 2}`. Taking the Fourier transform of
$`\operatorname{Op}(a) u(x) = \int \exp(2\pi i \langle \zeta, x \rangle) a(x, 2\pi\zeta) (\mathcal{F} u(\zeta)) \, d\zeta`
in $`x` gives the convolution-type formula
$`\mathcal{F}(\operatorname{Op}(a) u)(\xi) = \int \hat{a}(\xi - \zeta, 2\pi\zeta) (\mathcal{F} u(\zeta)) \, d\zeta`
({forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_quantizeSchwartzValue`). Peetre's
inequality
$`\langle\xi\rangle^{s - m} \le 2^{|s - m| / 2} \langle\xi - \zeta\rangle^{|s - m|} \langle\zeta\rangle^{s - m}`
turns this into the bound
$`\langle\xi\rangle^{s - m} \|\mathcal{F}(\operatorname{Op}(a) u)(\xi)\| \le C \int k(\xi - \zeta) \langle\zeta\rangle^s \|\mathcal{F} u(\zeta)\| \, d\zeta`
with an integrable kernel $`k(\eta) = (1 + \|\eta\|)^{|s - m| - N}`, $`N > n + |s - m|`, and Schur's
test bounds the right side in $`L^2`
({forward}`TauCeti.Symbol.HasCompactSpatialSupport.exists_eLpNorm_smul_fourier_quantizeSchwartzValue_le`).
These steps use only the continuity of $`a`, its compact spatial support and the decay of
{forward_lean}`â`; they are proved for general coefficients in
{module}`TauCeti.Analysis.Pseudodifferential.FourierSchur`
({name}`TauCeti.exists_eLpNorm_smul_fourier_quantizeSchwartzValue_le_of_decay`). Since the $`H^s`
norm is the $`L^2` norm of $`\langle\xi\rangle^s \mathcal{F} u`, this is the estimate
$`\|\operatorname{Op}(a) u\|_{H^{s-m}} \le C \|u\|_{H^s}` on Schwartz functions, and density of
Schwartz functions in $`H^s` gives the bounded extension.

## Dependence on the symbol

The constants depend on $`a` only through finitely many seminorms $`p_{K,\alpha,[]}(a)` of its
position derivatives on a compact set $`K` outside which $`a` vanishes; no frequency derivatives
enter ({forward}`TauCeti.Symbol.exists_one_add_norm_pow_mul_norm_fourier_le_sum_seminorm`,
{forward}`TauCeti.Symbol.exists_norm_quantizeSobolev_le_sum_seminorm`). Since
$`\operatorname{Op}(a)` is linear in $`a` ({forward}`TauCeti.Symbol.quantizeSobolev_add`,
{forward}`TauCeti.Symbol.quantizeSobolev_smul`), a continuous family of symbols vanishing outside a
fixed compact set has quantizations that depend continuously on the parameter in the operator norm
of $`H^s \to H^{s - m}` ({forward}`TauCeti.Symbol.continuous_quantizeSobolev`). This is the form in
which the estimate is used for symbol homotopies and for parameter-dependent families of operators.

## Main declarations

* {forward}`TauCeti.Symbol.HasCompactSpatialSupport.exists_one_add_norm_pow_mul_norm_fourier_le`,
  {forward}`TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_fourier_slice_le`: rapid decay of
  the Fourier transform in the position.
* Further facts about the Fourier transform $`\hat{a}(\eta, \xi)` of the position slices: linearity
  in $`a` ({forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_slice_add`,
  {forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_slice_smul`), integrability in $`\eta`
  and Fourier inversion
  ({forward}`TauCeti.Symbol.HasCompactSpatialSupport.integrable_fourier_slice`,
  {forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourierInv_fourier_slice`), joint continuity
  ({forward}`TauCeti.Symbol.HasCompactSpatialSupport.continuous_fourier_slice`), differentiability
  in $`\xi` with the Fourier transform of $`\partial_\xi a` as derivative
  ({forward}`TauCeti.Symbol.HasCompactSpatialSupport.hasFDerivAt_fourier_slice`,
  {forward}`TauCeti.Symbol.HasCompactSpatialSupport.coordinateDeriv_fourier_slice`), smoothness in
  $`\xi` with the symbol estimates
  $`\|D_\xi^k \hat{a}(\eta, \xi)\| \le C \langle\xi\rangle^{m - k} \langle\eta\rangle^{-r}`
  ({forward}`TauCeti.Symbol.HasCompactSpatialSupport.contDiff_fourier_slice`,
  {forward}`TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_iteratedFDeriv_fourier_slice_le`),
  the same at the angular frequency $`\xi = 2\pi\zeta`
  ({forward}`TauCeti.Symbol.HasCompactSpatialSupport.contDiff_fourier_slice_smul`,
  {forward}`TauCeti.Symbol.HasCompactSpatialSupport.norm_iteratedFDeriv_fourier_slice_smul_le`,
  {forward}`TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_iteratedFDeriv_fourier_slice_smul_le`),
  with constants given by a continuous seminorm of $`a`, uniformly over the symbols vanishing
  outside a fixed compact set ({forward}`TauCeti.Symbol.exists_norm_fourier_slice_le_seminorm`,
  {forward}`TauCeti.Symbol.exists_norm_coordinateDeriv_fourier_slice_le_seminorm`,
  {forward}`TauCeti.Symbol.exists_norm_iteratedFDeriv_fourier_slice_le_seminorm`), and
  $`\widehat{\partial_{x_j} a}(\eta, \xi) = 2\pi i \eta_j \hat{a}(\eta, \xi)`
  ({forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_spatialDeriv_slice`).
* {forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_quantizeSchwartzValue`: the Fourier
  transform of $`\operatorname{Op}(a) u`, a case of
  {forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_integral_fourierChar_smul_apply` for
  $`x \mapsto \int \exp(2\pi i \langle \zeta, x \rangle) a(x, g(\zeta)) (\mathcal{F} u(\zeta)) \, d\zeta`
  with a general frequency map $`g`.
* {forward}`TauCeti.Symbol.HasCompactSpatialSupport.exists_eLpNorm_smul_fourier_quantizeSchwartzValue_le`:
  the Sobolev estimate on Schwartz functions, on the Fourier side.
* {forward}`TauCeti.Symbol.quantizeSobolev`: the bounded operator $`H^s \to H^{s - m}`, with
  {forward}`TauCeti.Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply` and
  {forward}`TauCeti.Symbol.HasCompactSpatialSupport.quantizeSobolev_toBesselPotentialSpaceCLM`
  identifying its values on Schwartz functions.
* {forward}`TauCeti.Symbol.toDistr_postcomp_comp_comp_postcomp_toBesselPotentialSpaceCLM_apply`:
  Sobolev extensions of quantizations are compatible with isomorphisms of the fibres.
* {forward}`TauCeti.Symbol.quantizeSobolev_map`: the symbol $`L \circ a \circ K`, for constant maps
  $`L` and $`K` of the fibres, quantizes to $`L \circ \operatorname{Op}(a) \circ K`.
* {forward}`TauCeti.Symbol.postcomp_comp_quantizeSobolev`: the component
  $`\mathcal{l} \circ \operatorname{Op}(a)` of a matrix-valued quantization is
  $`\sum_j \operatorname{Op}(\ell \circ a \circ e_j) \circ c_j`.
* {forward}`TauCeti.Symbol.postcomp_comp_quantizeSobolev_map_smulRight_id`: for a scalar symbol
  $`c`, the symbol $`c \operatorname{Id}_V` acts componentwise,
  $`\ell \circ \operatorname{Op}(c \operatorname{Id}_V) = \operatorname{Op}(c) \circ \ell`, and
  {forward}`TauCeti.Symbol.postcomp_quantizeSobolev_map_smulRight_id` is its applied form.
* {forward}`TauCeti.Symbol.exists_quantizeSobolev`: the mapping property for finite-dimensional
  normed $`V` and $`W`.
* {forward}`TauCeti.Symbol.exists_one_add_norm_pow_mul_norm_fourier_le_sum_seminorm`,
  {forward}`TauCeti.Symbol.exists_norm_fourier_slice_le_sum_seminorm` and
  {forward}`TauCeti.Symbol.exists_norm_quantizeSobolev_le_sum_seminorm`: the decay of
  {forward_lean}`â` and the operator norm of $`\operatorname{Op}(a)` are bounded by finitely many
  seminorms of the position derivatives of $`a`, uniformly over the symbols vanishing outside a
  fixed compact set. {forward}`TauCeti.Symbol.exists_forall_norm_quantizeSobolev_le` turns uniform
  seminorm bounds on a family of such symbols into a uniform operator-norm bound, and
  {forward}`TauCeti.Symbol.exists_norm_quantizeSobolev_ofSpatial_comp_le` does the same for a family
  of symbols with uniformly bounded seminorms localized by a compactly supported $`\psi`.
* {forward}`TauCeti.Symbol.quantizeSobolev_add`, {forward}`TauCeti.Symbol.quantizeSobolev_smul`,
  {forward}`TauCeti.Symbol.quantizeSobolev_sub`,
  {forward}`TauCeti.Symbol.toDistr_quantizeSobolev_sub_apply`: linearity of $`\operatorname{Op}(a)`
  in the symbol.
* {forward}`TauCeti.Symbol.toDistr_apply_eq_toDistr_quantizeSobolev`: every bounded operator
  $`H^s \to H^r` agreeing with $`\operatorname{Op}(a)` on Schwartz functions gives the same tempered
  distributions as $`\operatorname{Op}(a) : H^s \to H^{s - m}`.
* {forward}`TauCeti.Symbol.quantizeSobolev_inclusion`,
  {forward}`TauCeti.Symbol.quantizeSobolev_comp_inclusion`: compatibility with the inclusions of
  symbol classes and of Bessel-potential spaces, so that the tempered distribution
  $`\operatorname{Op}(a) u` depends neither on the order of the symbol nor on the space in which
  $`u` is considered ({forward}`TauCeti.Symbol.toDistr_quantizeSobolev_congr`).
* {forward}`TauCeti.Symbol.quantizeSobolev_ofSpatial_smul`: the symbol $`\psi(x)` quantizes to the
  multiplication by $`\psi`.
* {forward}`TauCeti.Symbol.continuous_quantizeSobolev`: continuity in operator norm along continuous
  families of symbols vanishing outside a fixed compact set.
* {forward}`TauCeti.Symbol.toDistr_quantizeSobolev_congr`: the operators for different Sobolev
  orders $`s` and different symbol orders $`m` agree, as maps of tempered distributions, on symbols
  with the same coefficient.
* {forward}`TauCeti.Symbol.toDistr_quantizeSobolev_ofSpatial_smul_id`: for a Schwartz function
  $`\varphi` such that the symbol $`\varphi(x) id` has compact spatial support, for instance a
  compactly supported $`\varphi`
  ({forward}`TauCeti.Symbol.hasCompactSpatialSupport_ofSpatial_smul_id`), this symbol quantizes to
  multiplication by $`\varphi` ({name}`BesselPotentialSpace.smulLeftCLM`).
* {forward}`TauCeti.Symbol.IsSmoothing.exists_continuousLinearMap_toDistr_quantizeSobolev_eq`: a
  smoothing symbol with compact spatial support quantizes, on every $`H^t`, to a bounded operator
  $`H^r \to H^s` for arbitrary orders $`r` and $`s`.
* {forward}`TauCeti.Symbol.IsSmoothing.memSobolev_toDistr_quantizeSobolev`: such a symbol quantizes
  every element of $`H^s` into $`H^t` for all real $`s` and $`t`.
* {forward}`TauCeti.Symbol.memSobolev_toDistr_quantizeSobolev`: $`\operatorname{Op}(a)` sends a
  tempered distribution in $`H^s` into $`H^{s - m}`, whichever Bessel-potential space it is applied
  on.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (3.31).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Theorem 18.1.13.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform TemperedDistribution TopologicalSpace
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace ContDiff Topology
  LineDeriv

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

section Decay

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {a : Symbol n V W m}

/-! ### Rapid decay of the Fourier transform in the position -/

/-- The position slice $`y \mapsto a(y, \xi)` of a symbol with compact spatial support, as a
Schwartz function. -/
def HasCompactSpatialSupport.sliceSchwartz (ha : a.HasCompactSpatialSupport)
    (ξ : CoordinateSpace n) : 𝓢(CoordinateSpace n, V →L[ℂ] W) :=
  (ha.hasCompactSupport_slice ξ).toSchwartzMap (a.contDiff_coefficient_slice ξ)

@[simp]
theorem HasCompactSpatialSupport.coe_sliceSchwartz (ha : a.HasCompactSpatialSupport)
    (ξ : CoordinateSpace n) : ⇑(ha.sliceSchwartz ξ) = fun y ↦ a.coefficient (y, ξ) :=
  funext (HasCompactSupport.toSchwartzMap_toFun _ _)

/-- The Fourier transform of the Schwartz slice is the Fourier transform of the position slice. -/
theorem HasCompactSpatialSupport.fourier_sliceSchwartz (ha : a.HasCompactSpatialSupport)
    (ξ η : CoordinateSpace n) :
    𝓕 (ha.sliceSchwartz ξ) η = 𝓕 (fun y ↦ a.coefficient (y, ξ)) η := by
  rw [SchwartzMap.fourier_coe, ha.coe_sliceSchwartz]

/-- The Fourier transform of the position slice is additive in the symbol. -/
theorem HasCompactSpatialSupport.fourier_slice_add {b : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (ξ η : CoordinateSpace n) :
    𝓕 (fun y ↦ (a + b).coefficient (y, ξ)) η =
      𝓕 (fun y ↦ a.coefficient (y, ξ)) η + 𝓕 (fun y ↦ b.coefficient (y, ξ)) η := by
  have h : (ha.add hb).sliceSchwartz ξ = ha.sliceSchwartz ξ + hb.sliceSchwartz ξ := by
    ext y
    simp
  rw [← (ha.add hb).fourier_sliceSchwartz, h, FourierTransform.fourier_add, add_apply,
    ha.fourier_sliceSchwartz, hb.fourier_sliceSchwartz]

/-- The Fourier transform of the position slice is homogeneous in the symbol. -/
theorem HasCompactSpatialSupport.fourier_slice_smul (ha : a.HasCompactSpatialSupport) (c : ℂ)
    (ξ η : CoordinateSpace n) :
    𝓕 (fun y ↦ (c • a).coefficient (y, ξ)) η = c • 𝓕 (fun y ↦ a.coefficient (y, ξ)) η := by
  have h : (ha.smul c).sliceSchwartz ξ = c • ha.sliceSchwartz ξ := by
    ext y
    simp
  rw [← (ha.smul c).fourier_sliceSchwartz, h, FourierTransform.fourier_smul,
    ← ha.fourier_sliceSchwartz]
  rfl

/-- The Fourier transform $`\eta \mapsto \hat{a}(\eta, \xi)` of each position slice is integrable.
-/
theorem HasCompactSpatialSupport.integrable_fourier_slice (ha : a.HasCompactSpatialSupport)
    (ξ : CoordinateSpace n) : Integrable (𝓕 fun y ↦ a.coefficient (y, ξ)) := by
  rw [← ha.coe_sliceSchwartz, ← SchwartzMap.fourier_coe]
  exact (𝓕 (ha.sliceSchwartz ξ)).integrable

/-- *Fourier inversion for the position slices*:
$`a(x, \xi) = \int \exp(2\pi i \langle \eta, x \rangle) \hat{a}(\eta, \xi) \, d\eta`. -/
theorem HasCompactSpatialSupport.fourierInv_fourier_slice [CompleteSpace W]
    (ha : a.HasCompactSpatialSupport) (ξ : CoordinateSpace n) :
    𝓕⁻ (𝓕 fun y ↦ a.coefficient (y, ξ)) = fun y ↦ a.coefficient (y, ξ) := by
  rw [← ha.coe_sliceSchwartz, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    fourierInv_fourier_eq]

/-- The Schwartz seminorms of the position slices of a symbol vanishing outside a compact set
{lean}`K` grow at most like $`\langle\xi\rangle^m`, with a constant given by the seminorms
$`p_{K,\alpha,[]}(a)` of its position derivatives. -/
private theorem HasCompactSpatialSupport.seminorm_slice_le (ha : a.HasCompactSpatialSupport)
    {K : Compacts (CoordinateSpace n)} (haK : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) {R : ℝ}
    (hR : 0 ≤ R) (hKR : ∀ x ∈ K, ‖x‖ ≤ R) (k l : ℕ) (ξ : CoordinateSpace n) :
    SchwartzMap.seminorm ℂ k l (ha.sliceSchwartz ξ) ≤
        R ^ k * (∑ r : Fin l → Fin n, Symbol.seminorm K (List.ofFn r) [] a) *
          (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  refine SchwartzMap.seminorm_le_bound ℂ k l _ (by positivity) fun x ↦ ?_
  rw [ha.coe_sliceSchwartz]
  by_cases hx : x ∈ K
  · have hD : ‖iteratedFDeriv ℝ l (fun y ↦ a.coefficient (y, ξ)) x‖ ≤
        ∑ r : Fin l → Fin n, Symbol.seminorm K (List.ofFn r) [] a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
        ((a.contDiff_coefficient_slice ξ).of_le (mod_cast le_top)) x).trans
          (Finset.sum_le_sum fun r _ ↦ ?_)
      simpa [mixedDeriv_def, coordinateDeriv_nil] using le_seminorm K (List.ofFn r) [] a hx ξ
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (fun y ↦ a.coefficient (y, ξ)) x‖
        ≤ R ^ k * ∑ r : Fin l → Fin n, Symbol.seminorm K (List.ofFn r) [] a *
            (1 + ‖ξ‖ ^ 2) ^ (m / 2) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (hKR x hx) k) hD (norm_nonneg _)
            (pow_nonneg hR k)
      _ = _ := by rw [← Finset.sum_mul, mul_assoc]
  · -- Outside `K` the slice vanishes near `x`, so all its derivatives vanish at `x`.
    have hsupp : Function.support (fun y ↦ a.coefficient (y, ξ)) ⊆ K := fun y hy ↦
      by_contra fun h ↦ hy (haK y h ξ)
    have hzero : iteratedFDeriv ℝ l (fun y ↦ a.coefficient (y, ξ)) x = 0 :=
      Function.notMem_support.mp fun hmem ↦
        hx (closure_minimal hsupp K.isCompact.isClosed (support_iteratedFDeriv_subset l hmem))
    rw [hzero, norm_zero, mul_zero]
    positivity

/-- A sum of seminorms $`p_{K,\alpha,[]}` over the words $`\alpha` of a fixed length {lean}`l` is at
most the sum over any finite set of words containing all of them. -/
private theorem sum_seminorm_ofFn_le (K : Compacts (CoordinateSpace n)) (a : Symbol n V W m)
    {l : ℕ} {t : Finset (List (Fin n))} (ht : ∀ r : Fin l → Fin n, List.ofFn r ∈ t) :
    ∑ r : Fin l → Fin n, Symbol.seminorm K (List.ofFn r) [] a ≤
      ∑ α ∈ t, Symbol.seminorm K α [] a :=
  Finset.sum_le_sum_of_injOn List.ofFn List.ofFn_injective.injOn
    (fun α hα ↦ by obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hα; exact ht r)
    (fun _ _ ↦ le_rfl) fun _ _ _ ↦ apply_nonneg _ _

/-- *Rapid decay of the Fourier transform in the position, uniformly in the symbol.* For a compact
set {lean}`K` and every {lean}`N` there are finitely many words $`\alpha` and a constant $`C` such
that every symbol $`a` of order {lean}`m` vanishing at positions outside {lean}`K` satisfies
$`(1 + \|\eta\|)^N \|\hat{a}(\eta, \xi)\| \le C \left(\sum_\alpha p_{K,\alpha,[]}(a)\right) \langle\xi\rangle^m`,
where $`\hat{a}(\eta, \xi)` is the Fourier transform of the position slice $`x \mapsto a(x, \xi)` at
$`\eta`. Only position derivatives of $`a` enter the constant. -/
theorem exists_one_add_norm_pow_mul_norm_fourier_le_sum_seminorm
    (K : Compacts (CoordinateSpace n)) (N : ℕ) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧ ∀ a : Symbol n V W m,
      (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → ∀ η ξ : CoordinateSpace n,
        (1 + ‖η‖) ^ N * ‖𝓕 (fun x ↦ a.coefficient (x, ξ)) η‖ ≤
          C * (∑ α ∈ t, Symbol.seminorm K α [] a) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  have hKR : ∀ x ∈ K, ‖x‖ ≤ max R 0 := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left _ _)
  obtain ⟨s₀, c₀, hc₀, h₀⟩ :=
    SchwartzMap.exists_seminorm_fourier_le_sum_seminorm (E := CoordinateSpace n)
      (F := V →L[ℂ] W) 0
  obtain ⟨s₁, c₁, hc₁, h₁⟩ :=
    SchwartzMap.exists_seminorm_fourier_le_sum_seminorm (E := CoordinateSpace n)
      (F := V →L[ℂ] W) N
  set t := (s₀ ∪ s₁).biUnion fun i ↦ Finset.univ.image fun r : Fin i.2 → Fin n ↦ List.ofFn r
  set D := c₀ * ∑ i ∈ s₀, max R 0 ^ i.1 + c₁ * ∑ i ∈ s₁, max R 0 ^ i.1
  refine ⟨t, 2 ^ N * D, by positivity, fun a haK η ξ ↦ ?_⟩
  have ha : a.HasCompactSpatialSupport := hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK⟩
  set g := ha.sliceSchwartz ξ
  set P := ∑ α ∈ t, Symbol.seminorm K α [] a
  set w := (1 + ‖ξ‖ ^ 2) ^ (m / 2)
  -- Each seminorm of `g` occurring in `key` is bounded by `max R 0 ^ k * P * w`.
  have hs {k : ℕ} {s : Finset (ℕ × ℕ)} {c : ℝ} (hc : 0 ≤ c) (hss : s ⊆ s₀ ∪ s₁)
      (h : ∀ g : 𝓢(CoordinateSpace n, V →L[ℂ] W),
        SchwartzMap.seminorm ℂ k 0 (𝓕 g) ≤ c * ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 g) :
      SchwartzMap.seminorm ℂ k 0 (𝓕 g) ≤ c * (∑ i ∈ s, max R 0 ^ i.1) * P * w := by
    refine (h g).trans ?_
    calc c * ∑ i ∈ s, SchwartzMap.seminorm ℂ i.1 i.2 g
        ≤ c * ∑ i ∈ s, max R 0 ^ i.1 * P * w := by
          gcongr with i hi
          refine (ha.seminorm_slice_le haK (le_max_right R 0) hKR i.1 i.2 ξ).trans ?_
          gcongr
          exact sum_seminorm_ofFn_le K a fun r ↦ Finset.mem_biUnion.2
            ⟨i, hss hi, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
      _ = c * (∑ i ∈ s, max R 0 ^ i.1) * P * w := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          ring
  have hF : 𝓕 (fun x ↦ a.coefficient (x, ξ)) η = 𝓕 g η :=
    (ha.fourier_sliceSchwartz ξ η).symm
  have e₀ : ‖𝓕 g η‖ ≤ c₀ * (∑ i ∈ s₀, max R 0 ^ i.1) * P * w :=
    (SchwartzMap.norm_le_seminorm ℂ _ η).trans (hs hc₀ Finset.subset_union_left h₀)
  have e₁ : ‖η‖ ^ N * ‖𝓕 g η‖ ≤ c₁ * (∑ i ∈ s₁, max R 0 ^ i.1) * P * w := by
    simpa using (SchwartzMap.le_seminorm ℂ N 0 (𝓕 g) η).trans
      (hs hc₁ Finset.subset_union_right h₁)
  have hpow : (1 + ‖η‖) ^ N ≤ 2 ^ N * (1 + ‖η‖ ^ N) := by
    refine (add_pow_le zero_le_one (norm_nonneg η) N).trans ?_
    rw [one_pow]
    gcongr
    · norm_num
    · exact Nat.sub_le N 1
  rw [hF]
  calc (1 + ‖η‖) ^ N * ‖𝓕 g η‖ ≤ 2 ^ N * (1 + ‖η‖ ^ N) * ‖𝓕 g η‖ := by gcongr
    _ = 2 ^ N * (‖𝓕 g η‖ + ‖η‖ ^ N * ‖𝓕 g η‖) := by ring
    _ ≤ 2 ^ N * (c₀ * (∑ i ∈ s₀, max R 0 ^ i.1) * P * w +
          c₁ * (∑ i ∈ s₁, max R 0 ^ i.1) * P * w) := by gcongr
    _ = 2 ^ N * D * P * w := by ring

/-- *Rapid decay of the Fourier transform in the position.* For a symbol {lean}`a` of order
{lean}`m` with compact spatial support and every {lean}`N`, the Fourier transform
$`\hat{a}(\eta, \xi)` of the position slice $`x \mapsto a(x, \xi)` satisfies
$`(1 + \|\eta\|)^N \|\hat{a}(\eta, \xi)\| \le C \langle\xi\rangle^m`, uniformly in $`\eta` and
$`\xi`. -/
theorem HasCompactSpatialSupport.exists_one_add_norm_pow_mul_norm_fourier_le
    (ha : a.HasCompactSpatialSupport) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ η ξ : CoordinateSpace n,
      (1 + ‖η‖) ^ N * ‖𝓕 (fun x ↦ a.coefficient (x, ξ)) η‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  obtain ⟨t, C, hC, h⟩ :=
    exists_one_add_norm_pow_mul_norm_fourier_le_sum_seminorm (V := V) (W := W) (m := m) ⟨K, hK⟩ N
  exact ⟨C * ∑ α ∈ t, Symbol.seminorm ⟨K, hK⟩ α [] a,
    mul_nonneg hC (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _), h a hKa⟩

/-- *Rapid decay with seminorm constants.* For a compact set {lean}`K` and every {lean}`r` there are
finitely many words $`\alpha` and a constant $`C` such that every symbol $`a` of order {lean}`m`
vanishing at positions outside {lean}`K` satisfies
$`\|\hat{a}(\eta, \xi)\| \le C \left(\sum_\alpha p_{K,\alpha,[]}(a)\right) \langle\xi\rangle^m \langle\eta\rangle^{-r}`.
-/
theorem exists_norm_fourier_slice_le_sum_seminorm (K : Compacts (CoordinateSpace n)) (r : ℝ) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧ ∀ a : Symbol n V W m,
      (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → ∀ η ξ : CoordinateSpace n,
        ‖𝓕 (fun y ↦ a.coefficient (y, ξ)) η‖ ≤
          C * (∑ α ∈ t, Symbol.seminorm K α [] a) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) *
            (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  obtain ⟨t, C, hC0, hC⟩ :=
    exists_one_add_norm_pow_mul_norm_fourier_le_sum_seminorm (V := V) (W := W) (m := m) K ⌈r⌉₊
  refine ⟨t, C, hC0, fun a haK η ξ ↦ ?_⟩
  -- `⟨η⟩ ^ r ≤ (1 + ‖η‖) ^ ⌈r⌉₊`
  have hw : (1 + ‖η‖ ^ 2) ^ (r / 2) ≤ (1 + ‖η‖) ^ ⌈r⌉₊ :=
    one_add_norm_sq_rpow_le_one_add_norm_pow_of_le η (Nat.le_ceil r)
  have hpos : 0 < (1 + ‖η‖ ^ 2) ^ (r / 2) := by positivity
  rw [show -r / 2 = -(r / 2) by ring, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ hpos]
  calc ‖𝓕 (fun y ↦ a.coefficient (y, ξ)) η‖ * (1 + ‖η‖ ^ 2) ^ (r / 2)
      ≤ ‖𝓕 (fun y ↦ a.coefficient (y, ξ)) η‖ * (1 + ‖η‖) ^ ⌈r⌉₊ := by gcongr
    _ ≤ C * (∑ α ∈ t, Symbol.seminorm K α [] a) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
      rw [mul_comm]; exact hC a haK η ξ

/-- *Rapid decay, uniformly in the symbol.* For a compact set {lean}`K` and every {lean}`r` there is
a continuous seminorm $`q` on the symbols of order {lean}`m` such that every symbol $`a` vanishing
at positions outside {lean}`K` satisfies
$`\|\hat{a}(\eta, \xi)\| \le q(a) \langle\xi\rangle^m \langle\eta\rangle^{-r}`. -/
theorem exists_norm_fourier_slice_le_seminorm (K : Compacts (CoordinateSpace n)) (r : ℝ) :
    ∃ q : Seminorm ℂ (Symbol n V W m), Continuous q ∧ ∀ a : Symbol n V W m,
      (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → ∀ η ξ : CoordinateSpace n,
        ‖𝓕 (fun y ↦ a.coefficient (y, ξ)) η‖ ≤
          q a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  obtain ⟨t, C, hC0, hC⟩ := exists_norm_fourier_slice_le_sum_seminorm
    (V := V) (W := W) (m := m) K r
  refine ⟨C.toNNReal • ∑ α ∈ t, Symbol.seminorm K α [], ?_, fun a haK η ξ ↦ ?_⟩
  · have hcont : Continuous (∑ α ∈ t, Symbol.seminorm K α [] : Seminorm ℂ (Symbol n V W m)) :=
      Seminorm.continuous_finsetSum fun α _ ↦ by
        simpa using (withSeminorms (n := n) (V := V) (W := W) (m := m)).continuous_seminorm
          (K, α, [])
    simpa using hcont.const_smul C.toNNReal
  have hq : (C.toNNReal • ∑ α ∈ t, Symbol.seminorm K α [] : Seminorm ℂ (Symbol n V W m)) a =
      C * ∑ α ∈ t, Symbol.seminorm K α [] a := by
    simp [NNReal.smul_def, hC0]
  rw [hq]
  exact hC a haK η ξ

/-- *Rapid decay.* For every {lean}`r`, the Fourier transform of the position slice satisfies
$`\|\hat{a}(\eta, \xi)\| \le C \langle\xi\rangle^m \langle\eta\rangle^{-r}`. -/
theorem HasCompactSpatialSupport.exists_norm_fourier_slice_le (ha : a.HasCompactSpatialSupport)
    (r : ℝ) : ∃ C, 0 ≤ C ∧ ∀ η ξ : CoordinateSpace n,
      ‖𝓕 (fun y ↦ a.coefficient (y, ξ)) η‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  obtain ⟨q, -, hq⟩ := exists_norm_fourier_slice_le_seminorm (V := V) (W := W) (m := m) ⟨K, hK⟩ r
  exact ⟨q a, apply_nonneg _ _, hq a hKa⟩

/-! ### Regularity of the Fourier transform in the position -/

/-- The Fourier transform $`\hat{a}(\eta, \xi)` of the position slice of a symbol with compact
spatial support is jointly continuous in $`\eta` and $`\xi`. -/
theorem HasCompactSpatialSupport.continuous_fourier_slice (ha : a.HasCompactSpatialSupport) :
    Continuous fun q : CoordinateSpace n × CoordinateSpace n ↦
      𝓕 (fun y ↦ a.coefficient (y, q.2)) q.1 := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  simpa only [Real.fourier_eq, Circle.smul_def] using
    continuous_integral_fourierChar_smul a.contDiff_coefficient.continuous hK hKa

/-- The Fourier transform in the position of the spatial derivative $`\partial_{x_j} a` is
$`2\pi i \eta_j \hat{a}(\eta, \xi)`. -/
theorem HasCompactSpatialSupport.fourier_spatialDeriv_slice (ha : a.HasCompactSpatialSupport)
    (j : Fin n) (η ξ : CoordinateSpace n) :
    𝓕 (fun y ↦ (Symbol.spatialDeriv j a).coefficient (y, ξ)) η =
      ((2 * π * Complex.I) * ⟪η, EuclideanSpace.single j (1 : ℝ)⟫) •
        𝓕 (fun y ↦ a.coefficient (y, ξ)) η := by
  have hd : ⇑(∂_{EuclideanSpace.single j (1 : ℝ)} (ha.sliceSchwartz ξ) :
      𝓢(CoordinateSpace n, V →L[ℂ] W)) = fun y ↦ (Symbol.spatialDeriv j a).coefficient (y, ξ) := by
    funext y
    rw [SchwartzMap.lineDerivOp_apply, (ha.sliceSchwartz ξ).differentiableAt.lineDeriv_eq_fderiv,
      ha.coe_sliceSchwartz, fderiv_coefficient_single]
  rw [← hd, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_lineDerivOp_apply,
    ha.fourier_sliceSchwartz]

/-- *Differentiation in the frequency.* The Fourier transform $`\hat{a}(\eta, \xi)` of the position
slice of a symbol with compact spatial support is differentiable in $`\xi`, with the Fourier
transform of the frequency derivative as derivative. -/
theorem HasCompactSpatialSupport.hasFDerivAt_fourier_slice (ha : a.HasCompactSpatialSupport)
    (η ξ₀ : CoordinateSpace n) :
    HasFDerivAt (fun ξ ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ)) η)
      (∫ y, (𝐞 (-⟪y, η⟫) : ℂ) • fderiv ℝ (fun ξ ↦ a.coefficient (y, ξ)) ξ₀) ξ₀ := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  simpa only [Real.fourier_eq, Circle.smul_def] using
    hasFDerivAt_integral_fourierChar_smul (ξ₀ := ξ₀) (a.contDiff_coefficient.of_le (by simp)) hK
      (.of_forall fun ξ y hy ↦ hKa y hy ξ) η

/-- The coordinate derivative $`\partial_{\xi_j} \hat{a}(\eta, \xi)` is the Fourier transform of the
position slice of the frequency derivative $`\partial_{\xi_j} a`. -/
theorem HasCompactSpatialSupport.coordinateDeriv_fourier_slice (ha : a.HasCompactSpatialSupport)
    (j : Fin n) (η ξ : CoordinateSpace n) :
    coordinateDeriv [j] (fun ξ ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ)) η) ξ =
      𝓕 (fun y ↦ (Symbol.frequencyDeriv j a).coefficient (y, ξ)) η := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  rw [coordinateDeriv_cons, coordinateDeriv_nil, (ha.hasFDerivAt_fourier_slice η ξ).fderiv,
    integral_fourierChar_smul_fderiv_apply (ξ := ξ) (a.contDiff_coefficient.of_le (by simp)) hK
      (.of_forall fun ξ y hy ↦ hKa y hy ξ) η,
    Real.fourier_eq]
  simp only [Circle.smul_def, coefficient_frequencyDeriv, coordinateDeriv_cons,
    coordinateDeriv_nil]

/-- *Smoothness in the frequency.* The Fourier transform $`\hat{a}(\eta, \xi)` of the position slice
of a symbol with compact spatial support is smooth in the frequency $`\xi`. -/
theorem HasCompactSpatialSupport.contDiff_fourier_slice (ha : a.HasCompactSpatialSupport)
    (η : CoordinateSpace n) :
    ContDiff ℝ ∞ fun ξ ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ)) η := by
  refine contDiff_infty.2 fun k ↦ ?_
  induction k generalizing m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    -- Elaborating the composition first, without the expected type, avoids unfolding `𝓕`.
    have hc := ha.continuous_fourier_slice.comp (Continuous.prodMk_right (X := CoordinateSpace n) η)
    exact hc
  | succ k ih =>
    -- The derivative is `v ↦ ∑ⱼ vⱼ (∂_{ξⱼ} a)^(η, ξ)`, built from the slices of the frequency
    -- derivatives, which are `C^k` by induction.
    set D : CoordinateSpace n → CoordinateSpace n →L[ℝ] (V →L[ℂ] W) := fun ξ ↦
      ∑ j, (EuclideanSpace.proj j : CoordinateSpace n →L[ℝ] ℝ).smulRight
        (𝓕 (fun y ↦ (Symbol.frequencyDeriv j a).coefficient (y, ξ)) η)
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨D, ?_, fun ξ ↦ ?_⟩
    · exact ContDiff.sum fun j _ ↦
        contDiff_const.smulRight (ih (ha.frequencyDeriv j))
    · convert ha.hasFDerivAt_fourier_slice η ξ using 1
      refine ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun j ↦ ?_)
      have h := ha.coordinateDeriv_fourier_slice j η ξ
      rw [coordinateDeriv_cons, coordinateDeriv_nil,
        (ha.hasFDerivAt_fourier_slice η ξ).fderiv] at h
      simp [D, h, EuclideanSpace.proj, Finset.sum_apply]

/-- *Frequency derivatives of {forward_lean}`â`, uniformly in the symbol.* For a compact set
{lean}`K`, a word {lean}`w` and every {lean}`r` there is a continuous seminorm $`q` on the symbols
of order {lean}`m` such that every symbol $`a` vanishing at positions outside {lean}`K` satisfies
$`\|\partial_\xi^w \hat{a}(\eta, \xi)\| \le q(a) \langle\xi\rangle^{m - |w|} \langle\eta\rangle^{-r}`.
-/
theorem exists_norm_coordinateDeriv_fourier_slice_le_seminorm (K : Compacts (CoordinateSpace n))
    (w : List (Fin n)) (r : ℝ) :
    ∃ q : Seminorm ℂ (Symbol n V W m), Continuous q ∧ ∀ a : Symbol n V W m,
      (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → ∀ η ξ : CoordinateSpace n,
        ‖coordinateDeriv w (fun ξ ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ)) η) ξ‖ ≤
          q a * (1 + ‖ξ‖ ^ 2) ^ ((m - w.length) / 2) * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  induction w using List.reverseRecOn generalizing m with
  | nil => simpa using exists_norm_fourier_slice_le_seminorm (V := V) (W := W) (m := m) K r
  | append_singleton w j ih =>
    obtain ⟨q, hq, hqa⟩ := ih (m := m - 1)
    refine ⟨q.comp (frequencyDerivCLM j : Symbol n V W m →L[ℂ] Symbol n V W (m - 1)).toLinearMap,
      hq.comp (frequencyDerivCLM j).continuous, fun a haK η ξ ↦ ?_⟩
    have ha : a.HasCompactSpatialSupport := hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK⟩
    have hjK (x : CoordinateSpace n) (hx : x ∉ K) (ξ : CoordinateSpace n) :
        (Symbol.frequencyDeriv j a).coefficient (x, ξ) = 0 := by
      rw [coefficient_frequencyDeriv,
        show (fun η ↦ a.coefficient (x, η)) = 0 from funext (haK x hx), coordinateDeriv_zero,
        Pi.zero_apply]
    have hd : coordinateDeriv [j] (fun ξ ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ)) η) =
        fun ξ ↦ 𝓕 (fun y ↦ (Symbol.frequencyDeriv j a).coefficient (y, ξ)) η :=
      funext (ha.coordinateDeriv_fourier_slice j η)
    rw [coordinateDeriv_append, hd, Seminorm.comp_apply, ContinuousLinearMap.coe_coe,
      frequencyDerivCLM_apply]
    convert hqa _ hjK η ξ using 4
    rw [List.length_append, List.length_singleton]
    push_cast
    ring

/-- *Fréchet derivatives of {forward_lean}`â` in the frequency, uniformly in the symbol.* For a
compact set {lean}`K` and every {lean}`k` and {lean}`r` there is a continuous seminorm $`q` on the
symbols of order {lean}`m` such that every symbol $`a` vanishing at positions outside {lean}`K`
satisfies
$`\|D_\xi^k \hat{a}(\eta, \xi)\| \le q(a) \langle\xi\rangle^{m - k} \langle\eta\rangle^{-r}`. -/
theorem exists_norm_iteratedFDeriv_fourier_slice_le_seminorm (K : Compacts (CoordinateSpace n))
    (k : ℕ) (r : ℝ) :
    ∃ q : Seminorm ℂ (Symbol n V W m), Continuous q ∧ ∀ a : Symbol n V W m,
      (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) → ∀ η ξ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ k (fun ξ ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ)) η) ξ‖ ≤
          q a * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  choose q hq hqa using fun w : Fin k → Fin n ↦
    exists_norm_coordinateDeriv_fourier_slice_le_seminorm (V := V) (W := W) (m := m) K
      (List.ofFn w) r
  refine ⟨∑ w, q w, Seminorm.continuous_finsetSum fun w _ ↦ hq w, fun a haK η ξ ↦ ?_⟩
  have ha : a.HasCompactSpatialSupport := hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK⟩
  refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
    ((ha.contDiff_fourier_slice η).of_le (mod_cast le_top)) ξ).trans ?_
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  simpa using hqa w a haK η ξ

/-- *Fréchet derivatives of {forward_lean}`â` in the frequency.* For a symbol {lean}`a` of order
{lean}`m` with compact spatial support,
$`\|D_\xi^k \hat{a}(\eta, \xi)\| \le C \langle\xi\rangle^{m - k} \langle\eta\rangle^{-r}`, for every
{lean}`k` and {lean}`r`. -/
theorem HasCompactSpatialSupport.exists_norm_iteratedFDeriv_fourier_slice_le
    (ha : a.HasCompactSpatialSupport) (k : ℕ) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ η ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ k (fun ξ ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ)) η) ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2) * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  obtain ⟨q, -, hq⟩ :=
    exists_norm_iteratedFDeriv_fourier_slice_le_seminorm (V := V) (W := W) (m := m) ⟨K, hK⟩ k r
  exact ⟨q a, apply_nonneg _ _, hq a hKa⟩

/-- The rescaled position-Fourier slice $`\zeta \mapsto \hat{a}(\eta, 2\pi\zeta)` is smooth. -/
theorem HasCompactSpatialSupport.contDiff_fourier_slice_smul
    (ha : a.HasCompactSpatialSupport) (η : CoordinateSpace n) :
    ContDiff ℝ ∞ fun ζ : CoordinateSpace n ↦ 𝓕 (fun y ↦ a.coefficient (y, (2 * π) • ζ)) η :=
  (ha.contDiff_fourier_slice η).comp (contDiff_const_smul _)

/-- The rescaled slice $`\zeta \mapsto \hat{a}(\eta, 2\pi\zeta)` inherits the derivative bounds of
$`\xi \mapsto \hat{a}(\eta, \xi)`: a bound $`B \langle\xi\rangle^{m - j} \langle\eta\rangle^{-r}` on
the {lean}`j`-th derivative gives
$`\|D^j\| \le (2\pi)^j (2\pi)^{|m - j|} B \langle\zeta\rangle^{m - j} \langle\eta\rangle^{-r}`. -/
theorem HasCompactSpatialSupport.norm_iteratedFDeriv_fourier_slice_smul_le
    (ha : a.HasCompactSpatialSupport) {j : ℕ} {r B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ η ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ j (fun ξ ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ)) η) ξ‖ ≤
        B * (1 + ‖ξ‖ ^ 2) ^ ((m - j) / 2) * (1 + ‖η‖ ^ 2) ^ (-r / 2))
    (η ζ : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ j (fun ζ ↦ 𝓕 (fun y ↦ a.coefficient (y, (2 * π) • ζ)) η) ζ‖ ≤
      (2 * π) ^ j * (2 * π) ^ |m - j| * B * (1 + ‖ζ‖ ^ 2) ^ ((m - j) / 2) *
        (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  have h2π : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hw := one_add_norm_smul_sq_rpow_le h2π (m - j) ζ
  rw [iteratedFDeriv_comp_const_smul (2 * π)
    ((ha.contDiff_fourier_slice η).of_le (mod_cast le_top)), norm_smul, norm_pow,
    Real.norm_of_nonneg (by positivity)]
  calc (2 * π) ^ j * ‖iteratedFDeriv ℝ j (fun ξ ↦ 𝓕 (fun y ↦ a.coefficient (y, ξ)) η)
        ((2 * π) • ζ)‖
      ≤ (2 * π) ^ j * (B * (1 + ‖(2 * π) • ζ‖ ^ 2) ^ ((m - j) / 2) *
          (1 + ‖η‖ ^ 2) ^ (-r / 2)) := by
        gcongr
        exact hB η _
    _ ≤ (2 * π) ^ j * (B * ((2 * π) ^ |m - j| * (1 + ‖ζ‖ ^ 2) ^ ((m - j) / 2)) *
          (1 + ‖η‖ ^ 2) ^ (-r / 2)) := by gcongr
    _ = _ := by ring

/-- *Fréchet derivatives of the rescaled slice.* For a symbol {lean}`a` of order {lean}`m` with
compact spatial support, the slice $`\zeta \mapsto \hat{a}(\eta, 2\pi\zeta)` at the angular
frequency $`2\pi\zeta` has derivatives
$`\|D^j \hat{a}(\eta, 2\pi\zeta)\| \le B \langle\zeta\rangle^{m - j} \langle\eta\rangle^{-r}`, for
every {lean}`j` and {lean}`r`. -/
theorem HasCompactSpatialSupport.exists_norm_iteratedFDeriv_fourier_slice_smul_le
    (ha : a.HasCompactSpatialSupport) (j : ℕ) (r : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ η ζ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ j (fun ζ ↦ 𝓕 (fun y ↦ a.coefficient (y, (2 * π) • ζ)) η) ζ‖ ≤
        B * (1 + ‖ζ‖ ^ 2) ^ ((m - j) / 2) * (1 + ‖η‖ ^ 2) ^ (-r / 2) := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_norm_iteratedFDeriv_fourier_slice_le j r
  exact ⟨(2 * π) ^ j * (2 * π) ^ |m - j| * C, by positivity,
    ha.norm_iteratedFDeriv_fourier_slice_smul_le hC0 hC⟩

end Decay

/-! ### The Fourier transform of the quantization -/

section Quantization

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {a : Symbol n V W m}

/-- *The Fourier transform of a quantization integral.* For a symbol {lean}`a` with compact spatial
support and a continuous frequency map {lean}`g` such that
$`\langle g \zeta\rangle^m \|\mathcal{F} u \zeta\|` is integrable, the Fourier transform of
$`x \mapsto \int \exp(2\pi i \langle \zeta, x \rangle) a(x, g(\zeta)) (\mathcal{F} u(\zeta)) \, d\zeta`
is $`\xi \mapsto \int \hat{a}(\xi - \zeta, g(\zeta)) (\mathcal{F} u(\zeta)) \, d\zeta`, where
$`\hat{a}(\eta, \xi)` is the Fourier transform of the position slice $`x \mapsto a(x, \xi)` at
$`\eta`. For $`g(\zeta) = 2\pi\zeta` this is the Fourier transform of the quantization
({forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_quantizeSchwartzValue`). -/
theorem HasCompactSpatialSupport.fourier_integral_fourierChar_smul_apply
    (ha : a.HasCompactSpatialSupport) (u : 𝓢(CoordinateSpace n, V))
    {g : CoordinateSpace n → CoordinateSpace n} (hg : Continuous g)
    (hgu : Integrable fun ζ ↦ (1 + ‖g ζ‖ ^ 2) ^ (m / 2) * ‖𝓕 u ζ‖) (ξ : CoordinateSpace n) :
    𝓕 (fun x ↦ ∫ ζ, 𝐞 ⟪ζ, x⟫ • a.coefficient (x, g ζ) (𝓕 u ζ)) ξ =
      ∫ ζ, 𝓕 (fun x ↦ a.coefficient (x, g ζ)) (ξ - ζ) (𝓕 u ζ) := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient K hK
  exact TauCeti.fourier_integral_fourierChar_smul_apply a.contDiff_coefficient.continuous hK hC hKa
    u hg hgu ξ

/-- *The Fourier transform of the quantization.* For a symbol {lean}`a` with compact spatial
support,
$`\mathcal{F}(\operatorname{Op}(a) u)(\xi) = \int \hat{a}(\xi - \zeta, 2\pi\zeta) (\mathcal{F} u(\zeta)) \, d\zeta`,
where $`\hat{a}(\eta, \xi)` is the Fourier transform of the position slice $`x \mapsto a(x, \xi)` at
$`\eta`. -/
theorem HasCompactSpatialSupport.fourier_quantizeSchwartzValue (ha : a.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) (ξ : CoordinateSpace n) :
    𝓕 (quantizeSchwartzValue a.coefficient u) ξ =
      ∫ ζ, 𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ) (𝓕 u ζ) := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient K hK
  exact TauCeti.fourier_quantizeSchwartzValue a.contDiff_coefficient.continuous hK hC hKa u ξ

/-- *The Sobolev estimate on Schwartz functions.* For a symbol {lean}`a` of order {lean}`m` with
compact spatial support and every real {lean}`s`, there is a constant $`C` with
$`\|\langle\xi\rangle^{s - m} \mathcal{F} (\operatorname{Op}(a) u)\|_{L^2} \le C \|\langle\xi\rangle^s \mathcal{F} u\|_{L^2}`
for every Schwartz function $`u`, that is,
$`\|\operatorname{Op}(a) u\|_{H^{s-m}} \le C \|u\|_{H^s}`. -/
theorem HasCompactSpatialSupport.exists_eLpNorm_smul_fourier_quantizeSchwartzValue_le
    (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
          𝓕 (quantizeSchwartzValue a.coefficient u) ξ) 2 volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  obtain ⟨C', -, hC'⟩ := a.exists_bound_coefficient K hK
  obtain ⟨C₀, hC₀, hdecay⟩ := ha.exists_one_add_norm_pow_mul_norm_fourier_le (⌈|s - m|⌉₊ + n + 1)
  obtain ⟨C, hC, h⟩ :=
    exists_eLpNorm_smul_fourier_quantizeSchwartzValue_le_of_decay (V := V) (W := W) n m s
  exact ⟨C * C₀, mul_nonneg hC hC₀,
    h a.coefficient K C' C₀ a.contDiff_coefficient.continuous hK hC' hKa hdecay⟩

/-- The symbol $`\varphi(x) id` of multiplication by a compactly supported Schwartz function
{lean}`φ` has compact spatial support. -/
theorem hasCompactSpatialSupport_ofSpatial_smul_id {φ : 𝓢(CoordinateSpace n, ℂ)}
    (hφ : HasCompactSupport φ) :
    (ofSpatial (fun x ↦ φ x • ContinuousLinearMap.id ℂ V)
      ((φ.smooth ⊤).smul contDiff_const)).HasCompactSpatialSupport :=
  (hasCompactSpatialSupport_ofSpatial_iff _).2 (hφ.mono fun x hx h ↦ hx (by simp [h]))

end Quantization

/-! ### The bounded operator on Bessel-potential spaces -/

section Sobolev

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {a : Symbol n V W m}

/-- The quantization of a symbol with compact spatial support, as a linear map from Schwartz
functions to $`L^2`. -/
private def HasCompactSpatialSupport.quantizeLp (ha : a.HasCompactSpatialSupport) :
    𝓢(CoordinateSpace n, V) →ₗ[ℂ] Lp W 2 (volume : Measure (CoordinateSpace n)) where
  toFun u := (ha.memLp_quantizeSchwartzValue u 2).toLp _
  map_add' u v := by
    obtain ⟨C, -, hC⟩ := isUniform_iff.mp ha.isUniform [] []
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
    exact quantizeSchwartzValue_add_right (a.contDiff_coefficient.continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (fun ξ ↦ by simpa using hC x ξ) u v
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun x ↦ quantizeSchwartzValue_smul_right c u)

omit [CompleteSpace V] [CompleteSpace W] in
private theorem HasCompactSpatialSupport.quantizeLp_apply (ha : a.HasCompactSpatialSupport)
    (u : 𝓢(CoordinateSpace n, V)) :
    ha.quantizeLp u = (ha.memLp_quantizeSchwartzValue u 2).toLp _ :=
  (rfl)

omit [CompleteSpace V] in
/-- The weighted Fourier transform of the quantization is the tempered distribution of the $`L^2`
function $`\langle\xi\rangle^r \mathcal{F} (\operatorname{Op}(a) u)`, whenever the latter lies in
$`L^2`. -/
private theorem HasCompactSpatialSupport.smulLeftCLM_fourier_quantizeLp
    (ha : a.HasCompactSpatialSupport) (r : ℝ) (u : 𝓢(CoordinateSpace n, V))
    (hG : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) •
      𝓕 (quantizeSchwartzValue a.coefficient u) ξ) 2) :
    smulLeftCLM W (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ))
        (𝓕 (ha.quantizeLp u : 𝓢'(CoordinateSpace n, W))) =
      (hG.toLp _ : 𝓢'(CoordinateSpace n, W)) := by
  ext φ
  rw [smulLeftCLM_apply_apply, ha.quantizeLp_apply,
    Lp.fourier_toTemperedDistribution_apply _ (ha.integrable_quantizeSchwartzValue u)
      (MemLp.coeFn_toLp _),
    Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ((hG.coeFn_toLp).mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [hξ, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul, mul_comm, mul_smul]

omit [CompleteSpace V] [CompleteSpace W] in
private theorem HasCompactSpatialSupport.memLp_smul_fourier_quantizeSchwartzValue
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
      𝓕 (quantizeSchwartzValue a.coefficient u) ξ) 2 := by
  obtain ⟨C, -, hC⟩ := ha.exists_eLpNorm_smul_fourier_quantizeSchwartzValue_le s
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hC u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2 two_ne_zero).eLpNorm_lt_top))

omit [CompleteSpace V] in
private theorem HasCompactSpatialSupport.memSobolev_quantizeLp (ha : a.HasCompactSpatialSupport)
    (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    MemSobolev (s - m) 2 (ha.quantizeLp u : 𝓢'(CoordinateSpace n, W)) :=
  memSobolev_iff_exists_smulLeftCLM_fourier.2 ⟨_, ha.smulLeftCLM_fourier_quantizeLp (s - m) u
    (ha.memLp_smul_fourier_quantizeSchwartzValue s u)⟩

omit [CompleteSpace V] in
/-- The quantization of a symbol of order {lean}`m` with compact spatial support, as a linear map
from Schwartz functions to $`H^{s - m}`. -/
private def HasCompactSpatialSupport.quantizeBessel (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    𝓢(CoordinateSpace n, V) →ₗ[ℂ] H^{s - m}(CoordinateSpace n, W) where
  toFun u := (ha.memSobolev_quantizeLp s u).toBesselPotentialSpace
  map_add' u v := BesselPotentialSpace.ext (by
    simp only [MemSobolev.toBesselPotentialSpace_toDistr, BesselPotentialSpace.toDistr_add,
      map_add]
    exact (Lp.toTemperedDistributionCLM W volume 2).map_add _ _)
  map_smul' c u := BesselPotentialSpace.ext (by
    simp only [MemSobolev.toBesselPotentialSpace_toDistr, BesselPotentialSpace.toDistr_smul,
      map_smul, RingHom.id_apply]
    exact (Lp.toTemperedDistributionCLM W volume 2).map_smul _ _)

omit [CompleteSpace V] in
private theorem HasCompactSpatialSupport.toDistr_quantizeBessel (ha : a.HasCompactSpatialSupport)
    (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    (ha.quantizeBessel s u).toDistr = (ha.quantizeLp u : 𝓢'(CoordinateSpace n, W)) :=
  MemSobolev.toBesselPotentialSpace_toDistr _

/-- On Schwartz functions the quantization is bounded from $`H^s` to $`H^{s - m}`, with any
constant of the Sobolev estimate on the Fourier side. -/
private theorem HasCompactSpatialSupport.norm_quantizeBessel_le
    (ha : a.HasCompactSpatialSupport) (s : ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
          𝓕 (quantizeSchwartzValue a.coefficient u) ξ) 2 volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume)
    (u : 𝓢(CoordinateSpace n, V)) :
    ‖ha.quantizeBessel s u‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  have hG := ha.memLp_smul_fourier_quantizeSchwartzValue s u
  rw [BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq
      ((ha.toDistr_quantizeBessel s u).symm ▸ ha.smulLeftCLM_fourier_quantizeLp (s - m) u hG),
    Lp.norm_toLp, SchwartzMap.norm_toBesselPotentialSpaceCLM, ← ENNReal.toReal_ofReal hC0,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2 two_ne_zero).eLpNorm_ne_top) (hC u)

private theorem HasCompactSpatialSupport.exists_norm_quantizeBessel_le
    (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    ∃ C, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖ha.quantizeBessel s u‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  obtain ⟨C, hC0, hC⟩ := ha.exists_eLpNorm_smul_fourier_quantizeSchwartzValue_le s
  exact ⟨C, ha.norm_quantizeBessel_le s hC0 hC⟩

/-- *Sobolev mapping of pseudodifferential operators with compact spatial support.* The left
quantization $`\operatorname{Op}(a)` of a symbol {lean}`a` of order {lean}`m` with compact spatial
support extends from Schwartz functions to a bounded operator
$`H^s(\mathbb{R}^n; V) \to H^{s - m}(\mathbb{R}^n; W)` between Bessel-potential spaces, for every
real {lean}`s`. On a Schwartz function $`u` it is the tempered distribution of the function
$`\operatorname{Op}(a) u`
({forward}`TauCeti.Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply`), and it is the
unique continuous linear map with this property
({name}`BesselPotentialSpace.continuousLinearMap_ext`). -/
def quantizeSobolev (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, W) :=
  (ha.quantizeBessel s).extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := V) s 2).toLinearMap

/-- On a Schwartz function {lean}`u`, the operator $`\operatorname{Op}(a) : H^s \to H^{s - m}` gives
the tempered distribution of the function $`\operatorname{Op}(a) u` =
{lean}`quantizeSchwartzValue a.coefficient u`. -/
@[simp]
theorem toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (u : 𝓢(CoordinateSpace n, V))
    (φ : 𝓢(CoordinateSpace n, ℂ)) :
    (a.quantizeSobolev ha s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ =
      ∫ x, φ x • quantizeSchwartzValue a.coefficient u x := by
  obtain ⟨C, hC⟩ := ha.exists_norm_quantizeBessel_le s
  have h := LinearMap.extendOfNorm_eq (f := ha.quantizeBessel s)
    (e := (SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := V) s 2).toLinearMap)
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM s ENNReal.ofNat_ne_top) ⟨C, hC⟩ u
  rw [ContinuousLinearMap.coe_coe] at h
  rw [quantizeSobolev, h, ha.toDistr_quantizeBessel, ha.quantizeLp_apply,
    Lp.toTemperedDistribution_apply]
  exact integral_congr_ae ((ha.memLp_quantizeSchwartzValue u 2).coeFn_toLp.mono fun x hx ↦ by
    simp only [hx])

/-- On a Schwartz function {lean}`u`, the operator $`\operatorname{Op}(a) : H^s \to H^{s - m}` gives
the element of $`H^{s - m}` defined by the Schwartz function $`\operatorname{Op}(a) u`, which has
compact support.
-/
theorem HasCompactSpatialSupport.quantizeSobolev_toBesselPotentialSpaceCLM
    (ha : a.HasCompactSpatialSupport) (s : ℝ) (u : 𝓢(CoordinateSpace n, V)) :
    a.quantizeSobolev ha s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2
        ((ha.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          (a.contDiff_quantizeSchwartzValue u)) := by
  refine BesselPotentialSpace.ext ?_
  ext φ
  simp

/-- The operator norm of $`\operatorname{Op}(a) : H^s \to H^{s - m}` is at most any constant of the
Sobolev estimate on the Fourier side. -/
private theorem norm_quantizeSobolev_le_of_eLpNorm_le (ha : a.HasCompactSpatialSupport) (s : ℝ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ u : 𝓢(CoordinateSpace n, V),
      eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) : ℝ) : ℂ) •
          𝓕 (quantizeSchwartzValue a.coefficient u) ξ) 2 volume ≤
        ENNReal.ofReal C *
          eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ξ) 2 volume) :
    ‖a.quantizeSobolev ha s‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top) hC0
    (ha.norm_quantizeBessel_le s hC0 hC)

/-- *The operator norm is controlled by finitely many symbol seminorms.* For a compact set {lean}`K`
and a real {lean}`s` there are finitely many words $`\alpha` and a constant $`C` such that every
symbol $`a` of order {lean}`m` vanishing at positions outside {lean}`K` satisfies
$`\|\operatorname{Op}(a)\|_{H^s \to H^{s - m}} \le C \sum_\alpha p_{K,\alpha,[]}(a)`. Only position
derivatives of $`a` enter. -/
theorem exists_norm_quantizeSobolev_le_sum_seminorm (K : Compacts (CoordinateSpace n)) (s : ℝ) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) →
          ‖a.quantizeSobolev ha s‖ ≤ C * ∑ α ∈ t, Symbol.seminorm K α [] a := by
  obtain ⟨t, C, hC, h⟩ := exists_one_add_norm_pow_mul_norm_fourier_le_sum_seminorm
    (V := V) (W := W) (m := m) K (⌈|s - m|⌉₊ + n + 1)
  obtain ⟨D, hD, hE⟩ :=
    exists_eLpNorm_smul_fourier_quantizeSchwartzValue_le_of_decay (V := V) (W := W) n m s
  refine ⟨t, D * C, mul_nonneg hD hC, fun a ha haK ↦ ?_⟩
  have hP : 0 ≤ ∑ α ∈ t, Symbol.seminorm K α [] a := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  obtain ⟨C', -, hC'⟩ := a.exists_bound_coefficient K K.isCompact
  rw [mul_assoc]
  exact norm_quantizeSobolev_le_of_eLpNorm_le ha s (mul_nonneg hD (mul_nonneg hC hP))
    (hE a.coefficient K C' _ a.contDiff_coefficient.continuous K.isCompact hC' haK (h a haK))

/-- *Uniform operator bounds.* If the symbols $`a_y` of order {lean}`m` all vanish at positions
outside a fixed compact set {lean}`K` and their seminorms $`p_{K,\alpha,[]}(a_y)` are bounded
uniformly in $`y`, the operators $`\operatorname{Op}(a_y) : H^s \to H^{s - m}` are bounded uniformly
in $`y`. -/
theorem exists_forall_norm_quantizeSobolev_le {Y : Type*} (a : Y → Symbol n V W m)
    {K : Compacts (CoordinateSpace n)} (haK : ∀ y, ∀ x ∉ K, ∀ ξ, (a y).coefficient (x, ξ) = 0)
    (ha : ∀ α, BddAbove (Set.range fun y ↦ Symbol.seminorm K α [] (a y))) (s : ℝ) :
    ∃ M, ∀ y, ‖(a y).quantizeSobolev
      (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK y⟩) s‖ ≤ M := by
  obtain ⟨t, C, hC0, hop⟩ := exists_norm_quantizeSobolev_le_sum_seminorm (V := V) (W := W)
    (m := m) K s
  choose B hB using ha
  refine ⟨C * ∑ α ∈ t, B α, fun y ↦ (hop _ _ (haK y)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hB α ⟨y, rfl⟩) hC0

/-- *Uniform Sobolev bounds for a bounded family of symbols.* Let $`a(i)` be symbols of order
{lean}`m` whose position-derivative seminorms $`p_{K,\alpha,[]}(a i)` on a compact set {lean}`K` are
bounded uniformly in $`i`. Then for every smooth {lean}`ψ` supported in {lean}`K`, the operators
$`\operatorname{Op}(\psi a i) : H^s \to H^{s - m}` have operator norms bounded uniformly in $`i`. -/
theorem exists_norm_quantizeSobolev_smulLeft_le {ι : Type*} (K : Compacts (CoordinateSpace n))
    {a : ι → Symbol n V W m} (ha : ∀ α, BddAbove (Set.range fun i ↦ Symbol.seminorm K α [] (a i)))
    {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψK : tsupport ψ ⊆ K) (s : ℝ) :
    ∃ C, ∀ i, ‖(smulLeft hψ (a i)).quantizeSobolev (hasCompactSpatialSupport_smulLeft hψ
      (K.isCompact.of_isClosed_subset (isClosed_tsupport ψ) hψK) (a i)) s‖ ≤ C := by
  obtain ⟨t, C, hC, hop⟩ :=
    exists_norm_quantizeSobolev_le_sum_seminorm (V := V) (W := W) (m := m) K s
  choose D hD using fun α ↦ (ha α)
  set b := ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)
  -- Only position derivatives enter the Leibniz estimate for `p_{K,α,[]}(ψ a i)`.
  have hb (α : List (Fin n)) (i : ι) : Symbol.seminorm K α [] (smulLeft hψ (a i)) ≤
      (α.sublists'.revzip.map fun s ↦ Symbol.seminorm K s.1 [] b * D s.2).sum := by
    have he : smulLeft hψ (a i) = inclusion (zero_add m).le (b.comp (a i)) :=
      Symbol.ext (funext fun p ↦ by simp [b, ContinuousLinearMap.smul_comp])
    rw [he]
    refine (seminorm_inclusion_le _ K α [] _).trans ((seminorm_comp_le K α [] b (a i)).trans ?_)
    have h₀ : ([] : List (Fin n)).sublists'.revzip = [([], [])] := by simp [List.revzip]
    simp only [h₀, List.map_singleton, List.sum_singleton]
    exact List.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hD s.2 ⟨i, rfl⟩) (apply_nonneg _ _)
  refine ⟨C * ∑ α ∈ t, (α.sublists'.revzip.map fun s ↦ Symbol.seminorm K s.1 [] b * D s.2).sum,
    fun i ↦ (hop _ _ fun x hx ξ ↦ ?_).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hb α i) hC)⟩
  simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψK h)]

/-- *Uniform Sobolev bounds for a localized bounded family of symbols.* Let $`\tau i` be symbols of
order {lean}`m` each of whose seminorms is bounded uniformly in $`i`, and {lean}`ψ` a compactly
supported smooth real function of the position. Then the localized operators
$`\operatorname{Op}(\psi \tau i) : H^s \to H^{s - m}` are bounded uniformly in $`i`, for every
{lean}`s`. -/
theorem exists_norm_quantizeSobolev_ofSpatial_comp_le {ι : Type*} {τ : ι → Symbol n V W m}
    (hτ : ∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
      ∃ C, ∀ i, Symbol.seminorm L α β (τ i) ≤ C)
    {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (s : ℝ) :
    ∃ C, ∀ i, ∀ hc : ((ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W)
      (hψ.smul contDiff_const)).comp (τ i)).HasCompactSpatialSupport,
        ‖quantizeSobolev _ hc s‖ ≤ C := by
  set L : Compacts (CoordinateSpace n) := ⟨tsupport ψ, hψc⟩
  set Ψ := ofSpatial (n := n) (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)
  obtain ⟨C, hC⟩ := exists_forall_norm_quantizeSobolev_le (fun i ↦ Ψ.comp (τ i)) (K := L)
    (fun i x hx ξ ↦ by simp [Ψ, image_eq_zero_of_notMem_tsupport hx]) (fun α ↦
      let ⟨D, hD⟩ := exists_seminorm_comp_le L (b := fun _ : ι ↦ Ψ) (a := τ)
        (fun _ _ ↦ ⟨_, fun _ ↦ le_rfl⟩) (hτ L) α []
      ⟨D, by rintro _ ⟨i, rfl⟩; exact hD i⟩) s
  exact ⟨C, fun i _ ↦ hC i⟩

/-- The operator $`\operatorname{Op}(a)` does not depend on the proof that {lean}`a` has compact
spatial support, and equal symbols give equal operators. -/
private theorem quantizeSobolev_congr {b : Symbol n V W m} (hab : a = b)
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    a.quantizeSobolev ha s = b.quantizeSobolev hb s := by
  subst hab
  rfl

/-- The operator $`\operatorname{Op}(a) : H^s \to H^{s - m}` is additive in the symbol. -/
theorem quantizeSobolev_add {b : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) (hab : (a + b).HasCompactSpatialSupport) (s : ℝ) :
    (a + b).quantizeSobolev hab s = a.quantizeSobolev ha s + b.quantizeSobolev hb s := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  have hia : Integrable fun x ↦ φ x • quantizeSchwartzValue a.coefficient u x :=
    (ha.integrable_quantizeSchwartzValue u).smul_of_top_right (φ.memLp ⊤ ENNReal.top_ne_zero)
  have hib : Integrable fun x ↦ φ x • quantizeSchwartzValue b.coefficient u x :=
    (hb.integrable_quantizeSchwartzValue u).smul_of_top_right (φ.memLp ⊤ ENNReal.top_ne_zero)
  simp only [add_apply, BesselPotentialSpace.toDistr_add,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  rw [← integral_add hia hib]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [coefficient_add, quantizeSchwartzValue_coefficient_add, smul_add]

/-- The operator $`\operatorname{Op}(a) : H^s \to H^{s - m}` is homogeneous in the symbol. -/
theorem quantizeSobolev_smul (ha : a.HasCompactSpatialSupport) (c : ℂ)
    (hca : (c • a).HasCompactSpatialSupport) (s : ℝ) :
    (c • a).quantizeSobolev hca s = c • a.quantizeSobolev ha s := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  simp only [smul_apply, BesselPotentialSpace.toDistr_smul,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, coefficient_smul,
    quantizeSchwartzValue_smul_left, smul_comm (φ _) c]
  exact integral_smul c _

/-- The zero symbol quantizes to the zero operator $`H^s \to H^{s - m}`. -/
@[simp]
theorem quantizeSobolev_zero (h : (0 : Symbol n V W m).HasCompactSpatialSupport) (s : ℝ) :
    (0 : Symbol n V W m).quantizeSobolev h s = 0 := by
  have h₀ := quantizeSobolev_add h h (by rwa [add_zero]) s
  rwa [quantizeSobolev_congr (add_zero 0) _ h s, left_eq_add] at h₀

/-- The operator $`\operatorname{Op}(a) : H^s \to H^{s - m}` takes the negated symbol to the negated
operator. -/
theorem quantizeSobolev_neg (ha : a.HasCompactSpatialSupport)
    (hna : (-a).HasCompactSpatialSupport) (s : ℝ) :
    (-a).quantizeSobolev hna s = -a.quantizeSobolev ha s := by
  rw [quantizeSobolev_congr (neg_one_smul ℂ a).symm hna (ha.smul (-1)) s,
    quantizeSobolev_smul ha, neg_one_smul]

/-- The operator $`\operatorname{Op}(a) : H^s \to H^{s - m}` is additive in the symbol, so it takes
differences of symbols to differences of operators. -/
theorem quantizeSobolev_sub {b : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) (hab : (a - b).HasCompactSpatialSupport) (s : ℝ) :
    (a - b).quantizeSobolev hab s = a.quantizeSobolev ha s - b.quantizeSobolev hb s := by
  rw [eq_sub_iff_add_eq, ← quantizeSobolev_add hab hb (by rwa [sub_add_cancel]) s]
  exact quantizeSobolev_congr (sub_add_cancel a b) _ _ s

/-- The tempered distribution of $`\operatorname{Op}(a - b) u` is the difference of those of
$`\operatorname{Op}(a) u` and $`\operatorname{Op}(b) u`. -/
theorem toDistr_quantizeSobolev_sub_apply {b : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) (hab : (a - b).HasCompactSpatialSupport) (s : ℝ)
    (u : H^{s}(CoordinateSpace n, V)) :
    ((a - b).quantizeSobolev hab s u).toDistr =
      (a.quantizeSobolev ha s u).toDistr - (b.quantizeSobolev hb s u).toDistr := by
  rw [quantizeSobolev_sub ha hb hab, _root_.sub_apply,
    BesselPotentialSpace.toDistr_sub]

/-- *Continuity in the symbol.* If $`t \mapsto a t` is a continuous family of symbols of order
{lean}`m` that all vanish at positions outside a fixed compact set {lean}`K`, then
$`t \mapsto \operatorname{Op}(a t)` is continuous into the bounded operators $`H^s \to H^{s - m}`
with the operator norm. -/
theorem continuous_quantizeSobolev {X : Type*} [TopologicalSpace X] {a : X → Symbol n V W m}
    (hcont : Continuous a) {K : Compacts (CoordinateSpace n)}
    (haK : ∀ t, ∀ x ∉ K, ∀ ξ, (a t).coefficient (x, ξ) = 0) (s : ℝ) :
    Continuous fun t ↦
      (a t).quantizeSobolev (hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK t⟩) s := by
  obtain ⟨u, C, -, hbound⟩ :=
    exists_norm_quantizeSobolev_le_sum_seminorm (V := V) (W := W) (m := m) K s
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  have hK (t : X) : (a t).HasCompactSpatialSupport :=
    hasCompactSpatialSupport_iff.2 ⟨K, K.isCompact, haK t⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    (g := fun t ↦ C * ∑ α ∈ u, Symbol.seminorm K α [] (a t - a t₀)) ?_
  · rw [← quantizeSobolev_sub (hK t) (hK t₀) ((hK t).sub (hK t₀))]
    exact hbound _ _ fun x hx ξ ↦ by simp [haK t x hx ξ, haK t₀ x hx ξ]
  · have h : Filter.Tendsto (fun t ↦ ∑ α ∈ u, Symbol.seminorm K α [] (a t - a t₀))
        (𝓝 t₀) (𝓝 0) := by
      simpa using tendsto_finsetSum u fun α _ ↦
        ((withSeminorms.continuous_seminorm (K, α, [])).comp
          (hcont.sub continuous_const)).tendsto' t₀ 0 (by simp)
    simpa using h.const_mul C

/-- *Extensions of a quantization agree as distributions.* If a bounded operator
$`T : H^s(\mathbb{R}^n; V) \to H^r(\mathbb{R}^n; W)` agrees on Schwartz functions with the
quantization of a symbol {lean}`a` with compact spatial support, then {lean}`T u` and
$`\operatorname{Op}(a) u \in H^{s - m}` are the same tempered distribution for every $`u \in H^s`,
whatever the target order {lean}`r`. -/
theorem toDistr_apply_eq_toDistr_quantizeSobolev (ha : a.HasCompactSpatialSupport) {s r : ℝ}
    {T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{r}(CoordinateSpace n, W)}
    (hT : ∀ (u : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)),
      (T (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ =
        ∫ x, φ x • quantizeSchwartzValue a.coefficient u x)
    (u : H^{s}(CoordinateSpace n, V)) :
    (T u).toDistr = (a.quantizeSobolev ha s u).toDistr := by
  -- Both operators, followed by the inclusions into `H^{min r (s - m)}`, agree on Schwartz
  -- functions, which are dense in `H^s`.
  have h : BesselPotentialSpace.inclusion (min_le_left r (s - m)) ∘L T =
      BesselPotentialSpace.inclusion (min_le_right r (s - m)) ∘L a.quantizeSobolev ha s :=
    BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun v ↦
      BesselPotentialSpace.ext <| by
        ext φ
        simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion, hT,
          toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] using
    congrArg BesselPotentialSpace.toDistr (DFunLike.congr_fun h u)

/-- *Compatibility of the Sobolev extensions.* The operator
$`\operatorname{Op}(a) : H^s \to H^{s - m}` only depends on the coefficient of {lean}`a` and on the
tempered distribution of its argument: symbols {lean}`a` and {lean}`b` of orders {lean}`m` and
{lean}`m'` with the same coefficient give the same tempered distribution on $`u \in H^s` and
$`v \in H^t` whenever {lean}`u` and {lean}`v` have the same tempered distribution. -/
theorem toDistr_quantizeSobolev_congr {m' : ℝ} {b : Symbol n V W m'}
    (hab : a.coefficient = b.coefficient) (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) {s t : ℝ} {u : H^{s}(CoordinateSpace n, V)}
    {v : H^{t}(CoordinateSpace n, V)} (huv : u.toDistr = v.toDistr) :
    (a.quantizeSobolev ha s u).toDistr = (b.quantizeSobolev hb t v).toDistr := by
  refine SchwartzMap.toDistr_apply_congr_of_comp_eq ENNReal.ofNat_ne_top
    (A := quantizeUniformCLM a ha.isUniform) ?_ ?_ huv
  · refine ContinuousLinearMap.ext fun u ↦ BesselPotentialSpace.ext ?_
    ext φ
    simp
  · refine ContinuousLinearMap.ext fun u ↦ BesselPotentialSpace.ext ?_
    ext φ
    simp [hab]

/-- *Multiplication operators.* For a Schwartz function {lean}`φ` such that the symbol
$`\varphi(x) id` of order $`0` has compact spatial support, for instance a compactly supported
{lean}`φ` ({name}`TauCeti.Symbol.hasCompactSpatialSupport_ofSpatial_smul_id`), this symbol quantizes
to multiplication by {lean}`φ` on $`H^s`. -/
theorem toDistr_quantizeSobolev_ofSpatial_smul_id (φ : 𝓢(CoordinateSpace n, ℂ))
    (h : (ofSpatial (fun x ↦ φ x • ContinuousLinearMap.id ℂ V)
      ((φ.smooth ⊤).smul contDiff_const)).HasCompactSpatialSupport)
    (s : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    ((ofSpatial _ _).quantizeSobolev h s u).toDistr =
      (BesselPotentialSpace.smulLeftCLM s φ u).toDistr := by
  have key : (ofSpatial _ _).quantizeSobolev h s =
      BesselPotentialSpace.inclusion (sub_zero s).le ∘L BesselPotentialSpace.smulLeftCLM s φ := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
      BesselPotentialSpace.ext ?_
    ext ψ
    simp only [toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
      quantizeSchwartzValue_ofSpatial, _root_.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      smulLeftCLM_apply_apply, SchwartzMap.coe_apply,
      SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul, mul_smul]
    exact integral_congr_ae (.of_forall fun x ↦ smul_comm _ _ _)
  rw [key, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]

/-- *Smoothing operators gain every number of derivatives.* A smoothing symbol {lean}`a` with
compact spatial support quantizes to a bounded operator $`T : H^r \to H^s` for arbitrary real orders
{lean}`r` and {lean}`s`: for every $`v \in H^t` and $`u \in H^r` with the same tempered
distribution, $`\operatorname{Op}(a) v` and $`T u` have the same tempered distribution. -/
theorem IsSmoothing.exists_continuousLinearMap_toDistr_quantizeSobolev_eq (hsm : a.IsSmoothing)
    (ha : a.HasCompactSpatialSupport) (r s : ℝ) :
    ∃ T : H^{r}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, W),
      ∀ {t : ℝ} {v : H^{t}(CoordinateSpace n, V)} {u : H^{r}(CoordinateSpace n, V)},
        v.toDistr = u.toDistr → (a.quantizeSobolev ha t v).toDistr = (T u).toDistr := by
  obtain ⟨b, hb⟩ := isSmoothing_iff.mp hsm (r - s)
  have hbK := ha.of_coefficient_eq hb
  refine ⟨BesselPotentialSpace.inclusion (by rw [sub_sub_cancel]) ∘L b.quantizeSobolev hbK r,
    fun huv ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
  exact toDistr_quantizeSobolev_congr hb.symm ha hbK huv

/-- *Changing the order of the symbol.* Viewing a symbol of order {lean}`m` as a symbol of order
$`m' \ge m` gives the operator $`H^s \to H^{s - m}` followed by the inclusion
$`H^{s - m} \subseteq H^{s - m'}`. -/
theorem quantizeSobolev_inclusion {m' : ℝ} (h : m ≤ m') (ha : a.HasCompactSpatialSupport)
    (ha' : (inclusion h a).HasCompactSpatialSupport) (s : ℝ) :
    (inclusion h a).quantizeSobolev ha' s =
      BesselPotentialSpace.inclusion (by linarith) ∘L a.quantizeSobolev ha s := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  simp [coefficient_inclusion]

/-- *Changing the Sobolev order.* The operators $`\operatorname{Op}(a) : H^s \to H^{s - m}` for the
different orders {lean}`s` are compatible with the inclusions $`H^s \subseteq H^r`. -/
theorem quantizeSobolev_comp_inclusion (ha : a.HasCompactSpatialSupport) {r s : ℝ} (h : r ≤ s) :
    a.quantizeSobolev ha r ∘L BesselPotentialSpace.inclusion h =
      BesselPotentialSpace.inclusion (by linarith) ∘L a.quantizeSobolev ha s := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  simp

/-- *Multiplication operators.* The symbol $`\psi(x)` of multiplication by a compactly supported
Schwartz function {lean}`ψ` quantizes to the multiplication operator $`u \mapsto \psi u` on $`H^s`.
-/
theorem quantizeSobolev_ofSpatial_smul {ψ : 𝓢(CoordinateSpace n, ℂ)} (hψ : ContDiff ℝ ∞
      fun x ↦ ψ x • ContinuousLinearMap.id ℂ V)
    (h : (ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) hψ).HasCompactSpatialSupport)
    (s : ℝ) :
    (ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ V) hψ).quantizeSobolev h s =
      BesselPotentialSpace.inclusion (by simp) ∘L BesselPotentialSpace.smulLeftCLM s ψ := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  simp only [toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    quantizeSchwartzValue_ofSpatial, _root_.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    smulLeftCLM_toTemperedDistributionCLM_eq, SchwartzMap.toTemperedDistributionCLM_apply_apply,
    SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth]

/-- *Smoothing operators gain every order of regularity.* For a smoothing symbol {lean}`a` with
compact spatial support, the quantization $`\operatorname{Op}(a) u` of any $`u \in H^s` lies in
$`H^t` for every real {lean}`t`. -/
theorem IsSmoothing.memSobolev_toDistr_quantizeSobolev (ha : a.IsSmoothing)
    (hc : a.HasCompactSpatialSupport) (s t : ℝ) (u : H^{s}(CoordinateSpace n, V)) :
    MemSobolev t 2 (a.quantizeSobolev hc s u).toDistr := by
  -- A symbol of order `s - t` with the same coefficient maps `H^s` into `H^t`.
  obtain ⟨b, hb⟩ := isSmoothing_iff.mp ha (s - t)
  have hbc := hc.of_coefficient_eq hb
  rw [toDistr_quantizeSobolev_congr hb.symm hc hbc (v := u) rfl]
  simpa only [sub_sub_cancel] using (b.quantizeSobolev hbc s u).memSobolev_toDistr

/-- *A symbol of order {lean}`m` costs {lean}`m` derivatives at every Sobolev order.* If
$`u \in H^t` has a tempered distribution lying in $`H^s`, then
$`\operatorname{Op}(a) u \in H^{s - m}`, whatever the order {lean}`t` at which
$`\operatorname{Op}(a)` is applied. -/
theorem memSobolev_toDistr_quantizeSobolev (ha : a.HasCompactSpatialSupport) {s t : ℝ}
    {u : H^{t}(CoordinateSpace n, V)} (hu : MemSobolev s 2 u.toDistr) :
    MemSobolev (s - m) 2 (a.quantizeSobolev ha t u).toDistr := by
  rw [toDistr_quantizeSobolev_congr rfl ha ha hu.toBesselPotentialSpace_toDistr.symm]
  exact (a.quantizeSobolev ha s _).memSobolev_toDistr

/-- *Composition with constant maps of the fibres.* Let {lean}`Φ` act on the coefficients by
$`T \mapsto L \circ T \circ K` for continuous linear maps {lean}`L : W →L[ℂ] W'` and
{lean}`K : V' →L[ℂ] V`. Then the quantization of the symbol $`L \circ a(x, \xi) \circ K` is
$`L \circ \operatorname{Op}(a) \circ K` as an operator
$`H^s(\mathbb{R}^n; V') \to H^{s - m}(\mathbb{R}^n; W')`, where {lean}`L` and {lean}`K` act on the
values ({name}`BesselPotentialSpace.postcomp`). -/
theorem quantizeSobolev_map {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
    [CompleteSpace V'] [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']
    (ha : a.HasCompactSpatialSupport) {Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')} (L : W →L[ℂ] W')
    (K : V' →L[ℂ] V) (hΦ : ∀ T, Φ T = L ∘L T ∘L K) (s : ℝ) :
    (a.map Φ).quantizeSobolev (ha.map Φ) s =
      BesselPotentialSpace.postcomp _ _ 2 L ∘L a.quantizeSobolev ha s ∘L
        BesselPotentialSpace.postcomp _ s 2 K := by
  refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  have hi : Integrable fun x ↦ φ x • quantizeSchwartzValue a.coefficient (u.postcompCLM K) x :=
    (ha.integrable_quantizeSchwartzValue _).smul_of_top_right (φ.memLp ⊤ ENNReal.top_ne_zero)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    BesselPotentialSpace.toDistr_postcomp_apply,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, ← L.integral_comp_comm hi,
    coefficient_map_eq_comp_comp L K hΦ]
  simp only [quantizeSchwartzValue_comp_comp, map_smul]

/-- *Components of a matrix-valued quantization.* For a functional {lean}`ℓ` on {lean}`W` and a
basis $`(e_j)` of {lean}`V` with dual basis $`(c_j)`, the component
$`\mathcal{l} \circ \operatorname{Op}(a)` of the quantization of a symbol {lean}`a` with values in
{lean}`V →L[ℂ] W` is the sum over $`j` of the scalar quantizations of the entries
$`\mathcal{l} \circ a \circ e_j`, applied to the coordinates $`c_j v`. -/
theorem postcomp_comp_quantizeSobolev [FiniteDimensional ℂ V] (ha : a.HasCompactSpatialSupport)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V) (ℓ : W →L[ℂ] ℂ) (t : ℝ) :
    BesselPotentialSpace.postcomp _ _ 2 ℓ ∘L a.quantizeSobolev ha t =
      ∑ j, (a.map (entryMap ℓ (b j))).quantizeSobolev (ha.map _) t ∘L
        BesselPotentialSpace.postcomp _ t 2 (b.coord j).toContinuousLinearMap := by
  ext1 v
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
    quantizeSobolev_map ha ℓ _ (entryMap_apply ℓ _), ← map_sum,
    BesselPotentialSpace.sum_postcomp_toSpanSingleton_coord]

/-- *Scalar symbols act componentwise.* For a scalar symbol {lean}`c` with compact spatial support,
the symbol $`c(x, \xi) \operatorname{Id}_V` with values in the endomorphisms of {lean}`V` quantizes
to an operator commuting with every functional {lean}`ℓ` on {lean}`V`:
$`\ell(\operatorname{Op}(c \operatorname{Id}_V)(v)) = \operatorname{Op}(c)(\ell(v))`. -/
theorem postcomp_comp_quantizeSobolev_map_smulRight_id {c : Symbol n ℂ ℂ m}
    (hc : c.HasCompactSpatialSupport) (ℓ : V →L[ℂ] ℂ) (s : ℝ) :
    BesselPotentialSpace.postcomp _ _ 2 ℓ ∘L
        (c.map (((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).smulRight
          (ContinuousLinearMap.id ℂ V)).restrictScalars ℝ)).quantizeSobolev (hc.map _) s =
      c.quantizeSobolev hc s ∘L BesselPotentialSpace.postcomp _ s 2 ℓ := by
  set Ψ := ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).smulRight
    (ContinuousLinearMap.id ℂ V)).restrictScalars ℝ
  set Φ₁ := ((ContinuousLinearMap.compL ℂ V V ℂ) ℓ).restrictScalars ℝ
  set Φ₂ := ((ContinuousLinearMap.compL ℂ V ℂ ℂ).flip ℓ).restrictScalars ℝ
  -- Both sides are quantizations of the scalar-valued symbol `ℓ ∘ c(x, ξ) Id_V = c(x, ξ) ∘ ℓ`.
  have h₁ := quantizeSobolev_map (hc.map Ψ) (Φ := Φ₁) ℓ (.id ℂ V) (fun _ ↦ rfl) s
  have h₂ := quantizeSobolev_map hc (Φ := Φ₂) (.id ℂ ℂ) ℓ (fun _ ↦ rfl) s
  have heq : (c.map Ψ).map Φ₁ = c.map Φ₂ :=
    Symbol.ext <| funext fun p ↦ ContinuousLinearMap.ext fun v ↦ by
      have h := (c.coefficient p).map_smul (ℓ v) 1
      simp only [smul_eq_mul, mul_one] at h
      simp [Ψ, Φ₁, Φ₂, h, mul_comm]
  have h₃ : ((c.map Ψ).map Φ₁).quantizeSobolev ((hc.map Ψ).map Φ₁) s =
      (c.map Φ₂).quantizeSobolev (hc.map Φ₂) s := by
    congr 1
  rw [h₁, h₂, BesselPotentialSpace.postcomp_id, BesselPotentialSpace.postcomp_id] at h₃
  simpa using h₃

/-- *Scalar symbols act componentwise*, applied form of
{name}`TauCeti.Symbol.postcomp_comp_quantizeSobolev_map_smulRight_id`:
$`\ell(\operatorname{Op}(c \operatorname{Id}_V)(v)) = \operatorname{Op}(c)(\ell(v))` for a scalar
symbol {lean}`c` with compact spatial support and every functional {lean}`ℓ` on {lean}`V`. -/
theorem postcomp_quantizeSobolev_map_smulRight_id {c : Symbol n ℂ ℂ m}
    (hc : c.HasCompactSpatialSupport) (ℓ : V →L[ℂ] ℂ) (s : ℝ) (v : H^{s}(CoordinateSpace n, V)) :
    BesselPotentialSpace.postcomp _ _ 2 ℓ
        ((c.map (((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).smulRight
          (ContinuousLinearMap.id ℂ V)).restrictScalars ℝ)).quantizeSobolev (hc.map _) s v) =
      c.quantizeSobolev hc s (BesselPotentialSpace.postcomp _ s 2 ℓ v) :=
  DFunLike.congr_fun (postcomp_comp_quantizeSobolev_map_smulRight_id hc ℓ s) v

end Sobolev

section Transport

variable {V W V' W' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [CompleteSpace V'] [NormedAddCommGroup W'] [NormedSpace ℂ W']
  [CompleteSpace W']

/-- *Change of fibres for Sobolev extensions of quantizations.* Let {lean}`e₁ : V ≃L[ℂ] V'` and
{lean}`e₂ : W ≃L[ℂ] W'`, and let $`T : H^s(\mathbb{R}^n; V') \to H^r(\mathbb{R}^n; W')` agree on
Schwartz functions with the quantization of the conjugated symbol $`e_2 a e_1^{-1}`. Then
$`e_2^{-1} \circ T \circ e_1 : H^s(\mathbb{R}^n; V) \to H^r(\mathbb{R}^n; W)` agrees on Schwartz
functions with the quantization of {lean}`a` ({name}`TauCeti.quantizeSchwartzValue_arrowCongr`). -/
theorem toDistr_postcomp_comp_comp_postcomp_toBesselPotentialSpaceCLM_apply
    (a : Symbol n V W m) (e₁ : V ≃L[ℂ] V') (e₂ : W ≃L[ℂ] W') {r s : ℝ}
    {T : H^{s}(CoordinateSpace n, V') →L[ℂ] H^{r}(CoordinateSpace n, W')}
    (hT : ∀ (u : 𝓢(CoordinateSpace n, V')) (φ : 𝓢(CoordinateSpace n, ℂ)),
      (T (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ =
        ∫ x, φ x • quantizeSchwartzValue
          (a.map ((e₁.arrowCongr e₂).toContinuousLinearMap.restrictScalars ℝ)).coefficient u x)
    (u : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    ((BesselPotentialSpace.postcomp _ r 2 (e₂.symm : W' →L[ℂ] W) ∘L T ∘L
        BesselPotentialSpace.postcomp _ s 2 (e₁ : V →L[ℂ] V'))
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ =
      ∫ x, φ x • quantizeSchwartzValue a.coefficient u x := by
  have hq (x : CoordinateSpace n) :
      quantizeSchwartzValue
          (a.map ((e₁.arrowCongr e₂).toContinuousLinearMap.restrictScalars ℝ)).coefficient
          (u.postcompCLM (e₁ : V →L[ℂ] V')) x =
        e₂ (quantizeSchwartzValue a.coefficient u x) := by
    rw [coefficient_map_arrowCongr, quantizeSchwartzValue_arrowCongr]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    BesselPotentialSpace.toDistr_postcomp_apply, hT]
  simp only [hq, ← map_smul, ContinuousLinearEquiv.integral_comp_comm,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

end Transport

section FiniteDimensional

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
  [FiniteDimensional ℂ W]

/-- *Sobolev mapping of pseudodifferential operators with compact spatial support.* For a symbol
{lean}`a` of order {lean}`m` with compact spatial support between finite-dimensional complex normed
spaces and every real {lean}`s`, the quantization $`\operatorname{Op}(a)` extends from Schwartz
functions to a bounded operator $`H^s(\mathbb{R}^n; V) \to H^{s - m}(\mathbb{R}^n; W)`.

The norms of {lean}`V` and {lean}`W` need not come from inner products: isomorphisms a continuous
$`\mathbb{C}`-linear equivalence $`e_1` from $`V` to $`\mathbb{C}^k`, a continuous
$`\mathbb{C}`-linear equivalence $`e_2` from $`W` to $`\mathbb{C}^l` induce isomorphisms of the
Bessel-potential spaces ({name}`BesselPotentialSpace.postcomp`), and the operator is
$`e_2^{-1} \circ \operatorname{Op}(e_2 a e_1^{-1}) \circ e_1` with the Hilbert-space operator
{name}`TauCeti.Symbol.quantizeSobolev`
({name}`TauCeti.Symbol.toDistr_postcomp_comp_comp_postcomp_toBesselPotentialSpaceCLM_apply`). -/
theorem exists_quantizeSobolev (a : Symbol n V W m) (ha : a.HasCompactSpatialSupport) (s : ℝ) :
    ∃ T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, W),
      ∀ (u : 𝓢(CoordinateSpace n, V)) (φ : 𝓢(CoordinateSpace n, ℂ)),
        (T (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr φ =
          ∫ x, φ x • quantizeSchwartzValue a.coefficient u x := by
  -- Transport to the Hilbert spaces `ℂ^k` and `ℂ^l` along isomorphisms `e₁` and `e₂`.
  let e₁ : V ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let e₂ : W ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  exact ⟨_, toDistr_postcomp_comp_comp_postcomp_toBesselPotentialSpaceCLM_apply a e₁ e₂
    (toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply (ha.map _) s)⟩

end FiniteDimensional

end Symbol

end TauCeti
