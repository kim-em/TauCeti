/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Fredholm
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.Algebra.Module.Submodule.Equiv
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The gauge-fixed vortex operator on $`H^1` has index $`2m`

At a field $`x`, the gauge-fixed vortex operator $`L_x = d_0^* \oplus d_1` is realized as a bounded
operator

$`\operatorname{sobolevGaugeFixedOperator}(a) : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)`,

with $`a` the $`L^\infty` class of $`x`. At a $`C^1` vortex with $`|\alpha| \to 1` at infinity it is
onto ({name}`TauCeti.Vortex.sobolevGaugeFixedOperator_surjective`), and if also $`d_a \alpha \to 0`
at infinity it is Fredholm ({name}`TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator`), so its
index is the real dimension of its kernel. This file computes that dimension, completing Taubes's
computation of the index of the linearized vortex operator.

* *The kernel is the weak and classical kernel.* At every continuous field, taking the $`L^2` class
  of the values identifies the kernel of the realization with the weak $`L^2` kernel
  {forward_lean (ns := TauCeti.Vortex)}`weakGaugeFixedKernel x`, the square-integrable weak
  solutions of $`L_x y = 0` ({forward}`TauCeti.Vortex.sobolevGaugeFixedKernelEquiv`). The map is
  injective because an element of $`H^1(\mathbb{C})` is determined by its values, it lands in the
  weak kernel by integration by parts
  ({name}`TauCeti.Vortex.mem_ker_sobolevGaugeFixedOperator_iff`), and it is onto because every weak
  $`L^2` solution is the value of a strong $`H^1` solution
  ({name}`TauCeti.Vortex.exists_sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq`).
  At a smooth field whose coordinates have bounded derivatives through order $`3`, composing with
  {name}`TauCeti.Vortex.gaugeFixedKernelEquivWeak` identifies
  {forward_lean (ns := TauCeti.Vortex)}`(sobolevGaugeFixedOperator a).ker` with the classical $`C^2`
  kernel {forward_lean (ns := TauCeti.Vortex)}`gaugeFixedKernel x`
  ({forward}`TauCeti.Vortex.kerSobolevGaugeFixedOperatorEquiv`), yielding exact kernel dimensions
  and real Fredholm indices $`2 |D|`
  ({forward}`TauCeti.Vortex.index_sobolevGaugeFixedOperator_eq_two_mul_card`) and $`2 m`
  ({forward}`TauCeti.Vortex.index_sobolevGaugeFixedOperator_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow`),
  as well as bijectivity when the section has no zeros or in degree $`0`
  ({forward}`TauCeti.Vortex.bijective_sobolevGaugeFixedOperator_of_forall_sectionValue_ne_zero`,
  {forward}`TauCeti.Vortex.bijective_sobolevGaugeFixedOperator`).
* *Index $`2m`.* At a continuous plane vortex lying in the affine field space $`A_m^k` for every
  $`k`, the weak kernel has real dimension $`2m`
  ({name}`TauCeti.Vortex.finrank_weakGaugeFixedKernel_eq_two_mul`), the dimension of the divisor
  space $`\operatorname{Sym}^m \mathbb{C}`. Such a vortex is smooth, $`|\alpha| \to 1` and
  $`d_a \alpha \to 0` at infinity ({name}`TauCeti.Vortex.tendsto_covariantDerivative_cocompact`), so
  the realization is onto
  ({forward}`TauCeti.Vortex.sobolevGaugeFixedOperator_surjective_of_forall_mem_framedFieldSpace`)
  and Fredholm
  ({forward}`TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator_of_forall_mem_framedFieldSpace`),
  its kernel has dimension $`2m`
  ({forward}`TauCeti.Vortex.finrank_ker_sobolevGaugeFixedOperator_eq_two_mul`) and its index is
  $`2m` ({forward}`TauCeti.Vortex.index_sobolevGaugeFixedOperator_eq_two_mul`).

Every smooth framed degree-$`m` vortex has a framed gauge representative lying in every $`A_m^k`
({name (scope := "TauCeti.Analysis.PDE.Vortex.FramedGauge.Moduli")}`TauCeti.Vortex.exists_framedGaugeGroup_smul_mem_framedFieldSpace`),
and every effective divisor of degree $`m` is the divisor of such a vortex, so these results apply
over all of $`\operatorname{Sym}^m \mathbb{C}`.

## Main results

* {forward}`TauCeti.Vortex.sobolevGaugeFixedKernelEquiv`: the kernel of the realization is linearly
  isomorphic to the weak $`L^2` kernel, at every continuous field, by taking the $`L^2` class of the
  values ({forward}`TauCeti.Vortex.coeFn_sobolevGaugeFixedKernelEquiv`).
* {forward}`TauCeti.Vortex.kerSobolevGaugeFixedOperatorEquiv`: canonical real-linear equivalence
  between {forward_lean (ns := TauCeti.Vortex)}`(sobolevGaugeFixedOperator a).ker` and the classical
  $`C^2` kernel {forward_lean (ns := TauCeti.Vortex)}`gaugeFixedKernel x`.
* {forward}`TauCeti.Vortex.finrank_ker_sobolevGaugeFixedOperator_eq_two_mul_card`,
  {forward (full := TauCeti.Vortex.finrank_ker_sobolevGaugeFixedOperator_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow)}`finrank_ker_sobolevGaugeFixedOperator_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow`,
  {forward}`TauCeti.Vortex.index_sobolevGaugeFixedOperator_eq_two_mul_card`, and
  {forward}`TauCeti.Vortex.index_sobolevGaugeFixedOperator_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow`:
  exact kernel dimension and real Fredholm index $`2 |D|` and $`2 m`.
* {forward}`TauCeti.Vortex.bijective_sobolevGaugeFixedOperator_of_forall_sectionValue_ne_zero` and
  {forward}`TauCeti.Vortex.bijective_sobolevGaugeFixedOperator`: bijectivity when the section has no
  zeros and in degree zero.
* {forward}`TauCeti.Vortex.finrank_ker_sobolevGaugeFixedOperator_eq_two_mul`: at a plane vortex in
  every $`A_m^k`, the kernel of the realization has real dimension $`2m`.
* {forward}`TauCeti.Vortex.sobolevGaugeFixedOperator_surjective_of_forall_mem_framedFieldSpace`: at
  such a vortex, the realization is onto.
* {forward}`TauCeti.Vortex.isFredholm_sobolevGaugeFixedOperator_of_forall_mem_framedFieldSpace`: at
  such a vortex, the realization is Fredholm.
* {forward}`TauCeti.Vortex.index_sobolevGaugeFixedOperator_eq_two_mul`: at such a vortex, the
  realization has index $`2m`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* T. M. Samols, _Vortex scattering_, Comm. Math. Phys. 145 (1992), 149–179.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open MeasureTheory Filter TopologicalSpace Module
open scoped ENNReal Topology RealInnerProductSpace ContDiff

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {x : ℂ → EuclideanSpace ℝ (Fin 4)} {a : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤}

/-- The $`L^2` class of the values of $`y \in H^1(\mathbb{C})^4`. -/
private def valuesLp : (Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) →ₗ[ℝ]
    Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) :=
  (castLpₗᵢ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4)) (p := 2)
    (Measure.restrict_coe_opens_top (volume : Measure ℂ))).toLinearEquiv.toLinearMap.comp
    sobolevFieldValues.toLinearMap

private theorem coeFn_valuesLp (y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2) :
    valuesLp y =ᵐ[volume]
      fun z ↦ (WithLp.toLp 2 fun j ↦ W1p.value (y j) z : EuclideanSpace ℝ (Fin 4)) := by
  filter_upwards [ae_mono (Measure.restrict_coe_opens_top (volume : Measure ℂ)).ge
    (sobolevFieldValues_ae_eq y)] with z hz
  simpa only [valuesLp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe, coeFn_castLpₗᵢ] using hz

/-- An element of $`H^1(\mathbb{C})^4` is determined by its values. -/
private theorem valuesLp_injective : Function.Injective valuesLp :=
  (castLpₗᵢ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4)) (p := 2)
    (Measure.restrict_coe_opens_top (volume : Measure ℂ))).injective.comp
    sobolevFieldValues_injective

/-- The values of an element of the kernel of the realization solve $`L_x y = 0` weakly, so their
$`L^2` class lies in the weak kernel. -/
private theorem valuesLp_mem_weakGaugeFixedKernel (hx : Continuous x) (hax : a =ᵐ[μ⊤] x)
    {y : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2} (hy : y ∈ (sobolevGaugeFixedOperator a).ker) :
    valuesLp y ∈ weakGaugeFixedKernel x := by
  refine (mem_weakGaugeFixedKernel_iff hx).2 fun η hη hηc ↦ ?_
  rw [← (mem_ker_sobolevGaugeFixedOperator_iff hx hax).1 hy η hη hηc]
  exact integral_congr_ae ((coeFn_valuesLp y).mono fun z hz ↦ by simp only [hz])

/-- Every element of the weak kernel is the $`L^2` class of the values of an element of the kernel
of the realization. -/
private theorem exists_valuesLp_eq (hx : Continuous x) (hax : a =ᵐ[μ⊤] x)
    {u : Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)} (hu : u ∈ weakGaugeFixedKernel x) :
    ∃ w ∈ (sobolevGaugeFixedOperator a).ker, valuesLp w = u := by
  have h0 (η : ℂ → EuclideanSpace ℝ (Fin 4)) :
      ∫ z, ⟪(0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) z, η z⟫ = 0 := by
    calc ∫ z, ⟪(0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) z, η z⟫
        = ∫ z, ⟪(0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) z, η z⟫ ∂μ⊤ := by
          rw [Measure.restrict_coe_opens_top]
      _ = 0 := Lp.integral_inner_coeFn_zero_left η
  -- A weak solution of `L_x u = 0` is the value of a strong solution.
  obtain ⟨w, hw, hw0⟩ := exists_sobolevGaugeFixedOperator_eq_of_integral_inner_gaugeFixedAdjoint_eq
    hx hax (Lp.memLp u) (f := (0 : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤)) fun η hη hηc ↦ by
      rw [h0]
      exact (mem_weakGaugeFixedKernel_iff hx).1 hu η hη hηc
  refine ⟨w, LinearMap.mem_ker.2 hw0, Lp.ext ?_⟩
  filter_upwards [coeFn_valuesLp w, ae_all_iff.2 hw] with z h₁ h₂
  rw [h₁]
  ext j
  simp [h₂ j]

/-- *The kernel of the $`H^1` realization is the weak $`L^2` kernel.* At a continuous field
{lean}`x` with $`L^\infty` class {lean}`a`, taking the $`L^2` class of the values is a linear
isomorphism from the kernel of the realization
$`L_x : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` onto the weak $`L^2` kernel of $`L_x`,
the square-integrable weak solutions of $`L_x y = 0`. -/
def sobolevGaugeFixedKernelEquiv (hx : Continuous x) (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).ker ≃ₗ[ℝ] weakGaugeFixedKernel x :=
  LinearEquiv.ofBijective ((valuesLp.domRestrict _).codRestrict (weakGaugeFixedKernel x)
      fun y ↦ valuesLp_mem_weakGaugeFixedKernel hx hax y.property)
    ⟨fun _ _ h ↦ Subtype.ext (valuesLp_injective (congrArg Subtype.val h)), fun u ↦
      let ⟨w, hw, hwu⟩ := exists_valuesLp_eq hx hax u.property
      ⟨⟨w, hw⟩, Subtype.ext hwu⟩⟩

/-- The isomorphism {name}`sobolevGaugeFixedKernelEquiv` sends {lean}`y` to the $`L^2` class of its
values $`z \mapsto (y_0(z), y_1(z), y_2(z), y_3(z))`. -/
theorem coeFn_sobolevGaugeFixedKernelEquiv (hx : Continuous x) (hax : a =ᵐ[μ⊤] x)
    (y : (sobolevGaugeFixedOperator a).ker) :
    (sobolevGaugeFixedKernelEquiv hx hax y : Lp (EuclideanSpace ℝ (Fin 4)) 2 volume) =ᵐ[volume]
      fun z ↦ (WithLp.toLp 2 fun j ↦ W1p.value (y.val j) z : EuclideanSpace ℝ (Fin 4)) :=
  coeFn_valuesLp y.val

/-- At a continuous field with $`L^\infty` class {lean}`a`, the kernel of the realization of $`L_x`
on $`H^1` has the dimension of the weak $`L^2` kernel. -/
theorem finrank_ker_sobolevGaugeFixedOperator_eq_finrank_weakGaugeFixedKernel (hx : Continuous x)
    (hax : a =ᵐ[μ⊤] x) :
    finrank ℝ (sobolevGaugeFixedOperator a).ker = finrank ℝ (weakGaugeFixedKernel x) :=
  (sobolevGaugeFixedKernelEquiv hx hax).finrank_eq

/-! ### Identification with the classical kernel, index $`2|D|`, and degree-zero bijectivity -/

/-- *Canonical equivalence between $`H^1` and $`C^2` kernels.* At a smooth field {lean}`x` with
bounded derivatives through order $`3` and $`L^\infty` class {lean}`a`, the kernel of
{lean}`sobolevGaugeFixedOperator a` is canonically linearly isomorphic to
{lean}`gaugeFixedKernel x`. -/
def kerSobolevGaugeFixedOperatorEquiv (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).ker ≃ₗ[ℝ] gaugeFixedKernel x :=
  (sobolevGaugeFixedKernelEquiv hx.continuous hax).trans
    (gaugeFixedKernelEquivWeak hx hbound).symm

/-- The image of an $`H^1` kernel element under {name}`kerSobolevGaugeFixedOperatorEquiv` agrees
almost everywhere with its value coordinates. -/
theorem kerSobolevGaugeFixedOperatorEquiv_apply_ae (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hax : a =ᵐ[μ⊤] x) (y : (sobolevGaugeFixedOperator a).ker) (j : Fin 4) :
    W1p.value (y.val j) =ᵐ[μ⊤]
      fun z ↦ (kerSobolevGaugeFixedOperatorEquiv hx hbound hax y).val z j := by
  set Y := kerSobolevGaugeFixedOperatorEquiv hx hbound hax y
  have hY :
      gaugeFixedKernelEquivWeak hx hbound Y = sobolevGaugeFixedKernelEquiv hx.continuous hax y :=
    (gaugeFixedKernelEquivWeak hx hbound).apply_symm_apply _
  have h1 := coe_gaugeFixedKernelEquivWeak_ae_eq hx hbound Y
  have h2 := coeFn_sobolevGaugeFixedKernelEquiv hx.continuous hax y
  rw [hY] at h1
  refine ae_restrict_of_ae ?_
  filter_upwards [h1, h2] with z hz1 hz2
  simpa using congr($(hz2.symm.trans hz1) j)

/-- Characteristic property of {name}`kerSobolevGaugeFixedOperatorEquiv`: an $`H^1` kernel element
{lean}`y` maps to {forward_lean}`Y ∈ gaugeFixedKernel x` if and only if each coordinate value of
{lean}`y` agrees almost everywhere with the corresponding coordinate of {lean}`Y`. -/
theorem kerSobolevGaugeFixedOperatorEquiv_eq_iff (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hax : a =ᵐ[μ⊤] x) (y : (sobolevGaugeFixedOperator a).ker) (Y : gaugeFixedKernel x) :
    kerSobolevGaugeFixedOperatorEquiv hx hbound hax y = Y ↔
      ∀ j : Fin 4, W1p.value (y.val j) =ᵐ[μ⊤] fun z ↦ Y.val z j := by
  refine ⟨fun h j ↦ h ▸ kerSobolevGaugeFixedOperatorEquiv_apply_ae hx hbound hax y j, fun h ↦ ?_⟩
  set Y' := kerSobolevGaugeFixedOperatorEquiv hx hbound hax y
  have hae : (Y' : ℂ → EuclideanSpace ℝ (Fin 4)) =ᵐ[volume] Y := by
    have hae_j (j : Fin 4) :
        (fun z ↦ Y'.val z j) =ᵐ[volume] fun z ↦ Y.val z j := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (kerSobolevGaugeFixedOperatorEquiv_apply_ae hx hbound hax y j).symm.trans (h j)
    filter_upwards [ae_all_iff.2 hae_j] with z hz
    ext j
    exact hz j
  exact Subtype.ext (((continuous_of_mem_gaugeFixedKernel Y'.property).ae_eq_iff_eq volume
    (continuous_of_mem_gaugeFixedKernel Y.property)).1 hae)

/-- *Exact real dimension $`2 |D|` of the $`H^1` kernel of $`L_x`.* At a smooth field {lean}`x` with
bounded derivatives through order $`3`, vanishing holomorphicity rows $`\bar\partial_a \alpha = 0`,
$`|\alpha|^2 \to 1` at infinity, zero divisor {lean}`D`, and $`L^\infty` class {lean}`a`, the kernel
of {lean}`sobolevGaugeFixedOperator a` has real dimension $`2 |D|`. -/
theorem finrank_ker_sobolevGaugeFixedOperator_eq_two_mul_card (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hlim : Tendsto (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z)
    (hax : a =ᵐ[μ⊤] x) :
    finrank ℝ (sobolevGaugeFixedOperator a).ker = 2 * Multiset.card D := by
  rw [(kerSobolevGaugeFixedOperatorEquiv hx hbound hax).finrank_eq,
    finrank_gaugeFixedKernel_eq_two_mul_card hx hhol hlim hD]

/-- *Exact real dimension $`2 m` of the $`H^1` kernel of $`L_x` at a framed field.* At a smooth
field {lean}`x` with bounded derivatives through order $`3`, vanishing holomorphicity rows, the
degree-{lean}`m` end framing $`\alpha(z) (z / |z|)^{-m} \to 1`, and $`L^\infty` class {lean}`a`, the
kernel of {lean}`sobolevGaugeFixedOperator a` has real dimension $`2 m`. -/
theorem finrank_ker_sobolevGaugeFixedOperator_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow
    {m : ℕ} (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hax : a =ᵐ[μ⊤] x) :
    finrank ℝ (sobolevGaugeFixedOperator a).ker = 2 * m := by
  rw [(kerSobolevGaugeFixedOperatorEquiv hx hbound hax).finrank_eq,
    finrank_gaugeFixedKernel_eq_two_mul hx hhol hframe]

/-- *Real Fredholm index $`2 |D|` of $`L_x : H^1 \to L^2`.* At a smooth plane vortex {lean}`x` with
bounded derivatives through order $`3`, $`|\alpha|^2 \to 1` at infinity, zero divisor {lean}`D`, and
$`L^\infty` class {lean}`a`, the Sobolev realization {lean}`sobolevGaugeFixedOperator a` has real
Fredholm index $`2 |D|`. -/
theorem index_sobolevGaugeFixedOperator_eq_two_mul_card (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    {D : Multiset ℂ} (hD : IsZeroMultiplicity (sectionValue x) fun z ↦ D.count z)
    (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).index = 2 * Multiset.card D := by
  rw [(sobolevGaugeFixedOperator a).index_of_surjective
      (sobolevGaugeFixedOperator_surjective (hx.of_le (by simp)) hsol hlim hax),
    finrank_ker_sobolevGaugeFixedOperator_eq_two_mul_card hx hbound
      (fun w ↦ by simp [hsol w]) hlim hD hax]
  push_cast
  rfl

/-- *Real Fredholm index $`2 m` of $`L_x : H^1 \to L^2` at a framed vortex.* At a smooth plane
vortex {lean}`x` with bounded derivatives through order $`3`, the degree-{lean}`m` end framing
$`\alpha(z) (z / |z|)^{-m} \to 1`, and $`L^\infty` class {lean}`a`, the Sobolev realization
{lean}`sobolevGaugeFixedOperator a` has real Fredholm index $`2 m`. -/
theorem index_sobolevGaugeFixedOperator_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow
    {m : ℕ} (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1))
    (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).index = 2 * m := by
  rw [(sobolevGaugeFixedOperator a).index_of_surjective
      (sobolevGaugeFixedOperator_surjective (hx.of_le (by simp)) hsol
        (tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow hframe) hax),
    finrank_ker_sobolevGaugeFixedOperator_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow hx hbound
      (fun w ↦ by simp [hsol w]) hframe hax]
  push_cast
  rfl

/-- *Trivial $`H^1` kernel when the section has no zeros.* At a smooth field {lean}`x` with bounded
derivatives through order $`3`, vanishing holomorphicity rows, $`|\alpha|^2 \to 1` at infinity, no
zeros of $`\alpha`, and $`L^\infty` class {lean}`a`, the kernel of
{lean}`sobolevGaugeFixedOperator a` is trivial.
-/
theorem ker_sobolevGaugeFixedOperator_eq_bot_of_forall_sectionValue_ne_zero (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hlim : Tendsto (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hne : ∀ z, sectionValue x z ≠ 0) (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).ker = ⊥ :=
  LinearEquiv.eq_bot_of_equiv _
    ((kerSobolevGaugeFixedOperatorEquiv hx hbound hax).trans
      (LinearEquiv.ofEq _ _
        (gaugeFixedKernel_eq_bot_of_forall_sectionValue_ne_zero (hx.of_le (by simp)) hhol hlim
          hne)))

/-- *Trivial $`H^1` kernel in degree zero.* At a smooth field {lean}`x` with bounded derivatives
through order $`3`, vanishing holomorphicity rows, $`\alpha(z) \to 1` at infinity, and $`L^\infty`
class {lean}`a`, the kernel of {lean}`sobolevGaugeFixedOperator a` is trivial. -/
theorem ker_sobolevGaugeFixedOperator_eq_bot (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0)
    (hframe : Tendsto (sectionValue x) (cocompact ℂ) (𝓝 1)) (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).ker = ⊥ :=
  LinearEquiv.eq_bot_of_equiv _
    ((kerSobolevGaugeFixedOperatorEquiv hx hbound hax).trans
      (LinearEquiv.ofEq _ _ (gaugeFixedKernel_eq_bot (hx.of_le (by simp)) hhol hframe)))

/-- *Bijectivity of $`L_x : H^1 \to L^2` when the section has no zeros.* At a smooth plane vortex
{lean}`x` with bounded derivatives through order $`3`, $`|\alpha|^2 \to 1` at infinity, no zeros of
$`\alpha`, and $`L^\infty` class {lean}`a`, {lean}`sobolevGaugeFixedOperator a` is bijective (hence
a continuous linear equivalence by {name}`ContinuousLinearEquiv.ofBijective`). -/
theorem bijective_sobolevGaugeFixedOperator_of_forall_sectionValue_ne_zero (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hne : ∀ z, sectionValue x z ≠ 0) (hax : a =ᵐ[μ⊤] x) :
    Function.Bijective (sobolevGaugeFixedOperator a) :=
  ⟨LinearMap.ker_eq_bot.1 (ker_sobolevGaugeFixedOperator_eq_bot_of_forall_sectionValue_ne_zero
      hx hbound (fun w ↦ by simp [hsol w]) hlim hne hax),
    sobolevGaugeFixedOperator_surjective (hx.of_le (by simp)) hsol hlim hax⟩

/-- *Bijectivity of $`L_x : H^1 \to L^2` in degree zero.* At a smooth plane vortex {lean}`x` with
bounded derivatives through order $`3`, $`\alpha(z) \to 1` at infinity, and $`L^\infty` class
{lean}`a`, {lean}`sobolevGaugeFixedOperator a` is bijective. -/
theorem bijective_sobolevGaugeFixedOperator (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i, ∀ n ≤ 3, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hsol : ∀ z, equation x z = 0)
    (hframe : Tendsto (sectionValue x) (cocompact ℂ) (𝓝 1)) (hax : a =ᵐ[μ⊤] x) :
    Function.Bijective (sobolevGaugeFixedOperator a) := by
  have hlim : Tendsto (fun w ↦ 4 * (x w 2 ^ 2 + x w 3 ^ 2)) (cocompact ℂ) (𝓝 1) :=
    tendsto_normSq_of_tendsto_sectionValue_mul_inv_pow (m := 0) (by simpa using hframe)
  exact ⟨LinearMap.ker_eq_bot.1 (ker_sobolevGaugeFixedOperator_eq_bot hx hbound
      (fun w ↦ by simp [hsol w]) hframe hax),
    sobolevGaugeFixedOperator_surjective (hx.of_le (by simp)) hsol hlim hax⟩

/-! ### Plane vortices in every $`A_m^k` -/

variable {f : ContDiffBump (0 : ℝ)} {m : ℕ}

/-- *The kernel of the realization at a plane vortex is finite-dimensional.* Let {lean}`x` be a
continuous field lying in $`A_m^k` for every $`k` whose section satisfies the holomorphicity rows
$`\bar\partial_a \alpha = 0`, for instance a continuous plane vortex lying in every $`A_m^k`, and
let {lean}`a` be its $`L^\infty` class. Then the kernel of
$`L_x : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` is finite-dimensional. -/
theorem finiteDimensional_ker_sobolevGaugeFixedOperator_of_forall_mem_framedFieldSpace
    (hx : Continuous x) (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0) (hax : a =ᵐ[μ⊤] x) :
    FiniteDimensional ℝ (sobolevGaugeFixedOperator a).ker :=
  have := finiteDimensional_weakGaugeFixedKernel hx hmem hhol
  (sobolevGaugeFixedKernelEquiv hx hax).symm.finiteDimensional

/-- *The kernel of the realization at a plane vortex has dimension $`2m`.* Let {lean}`x` be a
continuous field lying in the affine field space $`A_m^k` for every $`k` whose section satisfies the
holomorphicity rows $`\bar\partial_a \alpha = 0`, for instance a continuous plane vortex lying in
every $`A_m^k`, and let {lean}`a` be its $`L^\infty` class. Then the kernel of the realization
$`L_x : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` has real dimension $`2m`, the dimension
of the divisor space $`\operatorname{Sym}^m \mathbb{C}`. -/
theorem finrank_ker_sobolevGaugeFixedOperator_eq_two_mul (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k)
    (hhol : ∀ w, equation x w 1 = 0 ∧ equation x w 2 = 0) (hax : a =ᵐ[μ⊤] x) :
    finrank ℝ (sobolevGaugeFixedOperator a).ker = 2 * m :=
  finrank_ker_sobolevGaugeFixedOperator_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow
    (contDiff_of_forall_mem_framedFieldSpace hx hmem)
    (fun i n _ ↦ exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace hx hmem i n)
    hhol (tendsto_sectionValue_mul_inv_pow one_lt_two (by exact_mod_cast hmem 2) hx) hax

/-- *The realization at a plane vortex is onto.* Let {lean}`x` be a continuous plane vortex lying in
the affine field space $`A_m^k` for every $`k`, with $`L^\infty` class {lean}`a`. Then the cokernel
of the realization $`L_x : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` vanishes. -/
theorem sobolevGaugeFixedOperator_surjective_of_forall_mem_framedFieldSpace
    (hx : Continuous x) (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k)
    (hsol : ∀ z, equation x z = 0) (hax : a =ᵐ[μ⊤] x) :
    Function.Surjective (sobolevGaugeFixedOperator a) :=
  sobolevGaugeFixedOperator_surjective
    ((contDiff_of_forall_mem_framedFieldSpace hx hmem).of_le (by simp)) hsol
    (tendsto_normSq_of_forall_mem_framedFieldSpace hx hmem) hax

/-- *The realization at a plane vortex is Fredholm.* Let {lean}`x` be a continuous plane vortex
lying in the affine field space $`A_m^k` for every $`k`, with $`L^\infty` class {lean}`a`. Then the
realization $`L_x : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` is a Fredholm operator. -/
theorem isFredholm_sobolevGaugeFixedOperator_of_forall_mem_framedFieldSpace (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k) (hsol : ∀ z, equation x z = 0)
    (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).IsFredholm :=
  isFredholm_sobolevGaugeFixedOperator_of_mem_framedFieldSpace (s := 4) (by norm_num) hx
    (by exact_mod_cast hmem 4) hsol hax

/-- *The realization at a plane vortex has index $`2m`* (Taubes). Let {lean}`x` be a continuous
plane vortex lying in the affine field space $`A_m^k` for every $`k`, with $`L^\infty` class
{lean}`a`. Then the realization $`L_x : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` of the
gauge-fixed vortex operator, which is onto, has real index $`2m`, the dimension of the divisor space
$`\operatorname{Sym}^m \mathbb{C}`. -/
theorem index_sobolevGaugeFixedOperator_eq_two_mul (hx : Continuous x)
    (hmem : ∀ k : ℕ, x ∈ framedFieldSpace f m k) (hsol : ∀ z, equation x z = 0)
    (hax : a =ᵐ[μ⊤] x) :
    (sobolevGaugeFixedOperator a).index = 2 * m :=
  index_sobolevGaugeFixedOperator_eq_two_mul_of_tendsto_sectionValue_mul_inv_pow
    (contDiff_of_forall_mem_framedFieldSpace hx hmem)
    (fun i n _ ↦ exists_norm_iteratedFDeriv_le_of_forall_mem_framedFieldSpace hx hmem i n)
    hsol (tendsto_sectionValue_mul_inv_pow one_lt_two (by exact_mod_cast hmem 2) hx) hax

end TauCeti.Vortex
