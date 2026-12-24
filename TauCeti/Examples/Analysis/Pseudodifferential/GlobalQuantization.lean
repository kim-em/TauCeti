/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.DisplacementKernel
public import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
public import TauCeti.Analysis.Pseudodifferential.Recovery
public import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
public import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for symbol recovery, output support and changes of coordinates

Concrete computations testing the conventions of the full Euclidean quantization
$`\operatorname{Op}(a) u (x) = \int \exp(2\pi i \langle \zeta, x \rangle) a(x, 2\pi\zeta) (\mathcal{F} u(\zeta)) \, d\zeta`
({name}`TauCeti.quantizeSchwartzValue`): how it recovers the full symbol, how the position support
of the symbol controls the support of the output, which displacement kernel it has, and why a change
of coordinates must transform the full symbol and not only the principal one.

* *Spatial symbols.* For a smooth real function $`\chi`, the symbol $`a(x, \xi) = \chi(x)` quantizes
  to multiplication by $`\chi`
  ({forward (full := TauCeti.GlobalQuantizationExample.quantizeSchwartzValue_ofSpatial_smul_id)}`quantizeSchwartzValue_ofSpatial_smul_id`),
  and testing on cut-off exponentials recovers $`\chi(x)`
  ({forward (full := TauCeti.GlobalQuantizationExample.tendsto_quantizeSchwartzValue_ofSpatial_smul_id_cutoffExponential)}`tendsto_quantizeSchwartzValue_ofSpatial_smul_id_cutoffExponential`).
  For a closed set $`K`, the operator has output support in $`K` exactly when $`\chi` vanishes
  outside $`K`
  ({forward (full := TauCeti.GlobalQuantizationExample.tsupport_quantizeSchwartzValue_ofSpatial_smul_id_subset_iff)}`tsupport_quantizeSchwartzValue_ofSpatial_smul_id_subset_iff`).
  The constant symbol $`1` is the case $`\chi = 1`, so the identity has output support in no closed
  proper subset
  ({forward (full := TauCeti.GlobalQuantizationExample.not_tsupport_quantizeSchwartzValue_ofSpatial_one_subset)}`not_tsupport_quantizeSchwartzValue_ofSpatial_one_subset`).
* *The displacement kernel of $`1 + D_v`.* The symbol $`1 + \langle \xi, v \rangle`
  ({forward_lean (ns := TauCeti.GlobalQuantizationExample)}`onePlusInner v`) quantizes to
  $`u - i \partial_v u`
  ({forward (full := TauCeti.GlobalQuantizationExample.quantizeSchwartzValue_onePlusInner)}`quantizeSchwartzValue_onePlusInner`).
  Its kernel, in the displacement variable $`z = x - y`, is the tempered distribution
  $`\delta_0 - i \partial_v \delta_0`
  ({forward_lean (ns := TauCeti.GlobalQuantizationExample)}`displacementKernel v`):
  $`\operatorname{Op}(1 + \langle \xi, v \rangle) u (x)` is this distribution tested on
  $`z \mapsto u (x - z)`
  ({forward (full := TauCeti.GlobalQuantizationExample.quantizeSchwartzValue_onePlusInner_eq_displacementKernel)}`quantizeSchwartzValue_onePlusInner_eq_displacementKernel`).
  Its Fourier transform is the function $`\zeta \mapsto 1 + \langle 2\pi\zeta, v \rangle`, that is
  $`1 + \langle \xi, v \rangle` in the angular frequency $`\xi = 2\pi\zeta`
  ({forward (full := TauCeti.GlobalQuantizationExample.fourier_displacementKernel)}`fourier_displacementKernel`).
  It is the general displacement kernel {name}`TauCeti.Symbol.displacementKernel` of
  $`1 + \langle \xi, v \rangle` at every position, read on the scalar $`1`
  ({forward (full := TauCeti.GlobalQuantizationExample.displacementKernel_onePlusInner_apply)}`displacementKernel_onePlusInner_apply`).
  Reversing the displacement sign gives the kernel of $`-v`
  ({forward (full := TauCeti.GlobalQuantizationExample.displacementKernel_neg_apply)}`displacementKernel_neg_apply`),
  whose Fourier transform is $`1 - \langle \xi, v \rangle`. On $`\mathbb{R}` with $`v = 1`, recovery
  at $`\xi = 2` gives $`3`
  ({forward (full := TauCeti.GlobalQuantizationExample.tendsto_quantizeSchwartzValue_onePlusInner_two)}`tendsto_quantizeSchwartzValue_onePlusInner_two`),
  whereas the reversed sign would give $`1 - 2 = -1`
  ({forward (full := TauCeti.GlobalQuantizationExample.coefficient_onePlusInner_neg_two)}`coefficient_onePlusInner_neg_two`).
* *The coordinate change $`y = e^x`.* On functions of $`y > 0`, the operator with symbol
  $`y^2 \eta^2` is $`y^2 D_y^2 = -y^2 \partial_y^2`. Its principal symbol pulled back by the
  cotangent map of $`y = e^x` is $`e^{2x} (e^{-x} \xi)^2 = \xi^2`, but transporting the operator to
  $`x` gives $`-\partial_x^2 + \partial_x`
  ({forward (full := TauCeti.GlobalQuantizationExample.neg_exp_sq_mul_deriv_deriv_eq)}`neg_exp_sq_mul_deriv_deriv_eq`),
  which sends $`f(x) = x` to $`1`, whereas $`-\partial_x^2` sends it to $`0`
  ({forward (full := TauCeti.GlobalQuantizationExample.neg_deriv_deriv_add_deriv_ofReal)}`neg_deriv_deriv_add_deriv_ofReal`).
  On $`\mathbb{R}^n`, $`-\Delta + \partial_v` is the quantization of
  $`\|\xi\|^2 + i \langle \xi, v \rangle`
  ({forward (full := TauCeti.GlobalQuantizationExample.quantizeSchwartzValue_negLaplacian_add_ofInner)}`quantizeSchwartzValue_negLaplacian_add_ofInner`),
  and the difference $`i \langle \xi, v \rangle` of the two full symbols is not smoothing for
  $`v \ne 0`
  ({forward (full := TauCeti.GlobalQuantizationExample.not_isSmoothing_I_smul_ofInner)}`not_isSmoothing_I_smul_ofInner`):
  equal principal symbols do not give a smoothing difference.
* *Square partitions.* Two equal cutoffs $`\chi_1 = \chi_2 = 1 / \sqrt{2}` at a point form a square
  partition, $`\chi_1^2 + \chi_2^2 = 1`, whereas their unsquared sum is $`\sqrt{2}`
  ({forward (full := TauCeti.GlobalQuantizationExample.inv_sqrt_two_sq_add_sq)}`inv_sqrt_two_sq_add_sq`).

## References

* R. Melrose, _Pseudodifferential operators on Euclidean space_, Chapter 2, MIT 18.199 (2008),
  §2.8, (2.75)–(2.77): recovery of the full symbol.
* R. Melrose, _Introduction to Microlocal Analysis_, §1.7 (Fourier injectivity) and §5.3
  (patching of local quantizations).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8
  (changes of coordinates).
-/

public section

noncomputable section

open Filter MeasureTheory Real SchwartzMap TemperedDistribution
open scoped ContDiff FourierTransform LineDeriv RealInnerProductSpace SchwartzMap Topology

namespace TauCeti.GlobalQuantizationExample

variable {n : ℕ}

/-! ### Spatial symbols -/

section Spatial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {χ : CoordinateSpace n → ℝ} (hχ : ContDiff ℝ ∞ χ)

/-- The full quantization of the symbol $`\chi(x)` is multiplication by {lean}`χ`. -/
theorem quantizeSchwartzValue_ofSpatial_smul_id (u : 𝓢(CoordinateSpace n, V))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue
        (Symbol.ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V)
          (hχ.smul contDiff_const)).coefficient u x = χ x • u x := by
  rw [funext (Symbol.coefficient_ofSpatial _ _),
    quantizeSchwartzValue_comp_fst (fun x ↦ χ x • ContinuousLinearMap.id ℂ V) u x,
    _root_.smul_apply, ContinuousLinearMap.id_apply]

/-- Testing the quantization of $`\chi(x)` on cut-off exponentials recovers $`\chi(x)`. -/
theorem tendsto_quantizeSchwartzValue_ofSpatial_smul_id_cutoffExponential
    (x ξ : CoordinateSpace n) {φ : 𝓢(CoordinateSpace n, ℂ)} (hφ : φ 0 = 1) (v : V) :
    Tendsto (fun ε ↦ Complex.exp (-(⟪x, ξ⟫ * Complex.I)) •
        quantizeSchwartzValue
          (Symbol.ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V)
            (hχ.smul contDiff_const)).coefficient (φ.cutoffExponential ε ξ v) x)
      (𝓝[≠] 0) (𝓝 (χ x • v)) := by
  simpa using Symbol.tendsto_quantizeSchwartzValue_cutoffExponential
    (Symbol.ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V) (hχ.smul contDiff_const))
    x ξ hφ v

/-- *Output support of a spatial symbol.* For a closed set {lean}`K`, the quantization of $`\chi(x)`
sends every compactly supported Schwartz function to a function supported in {lean}`K` exactly when
{lean}`χ` vanishes outside {lean}`K`. -/
theorem tsupport_quantizeSchwartzValue_ofSpatial_smul_id_subset_iff [Nontrivial V]
    {K : Set (CoordinateSpace n)} (hK : IsClosed K) :
    (∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u →
        tsupport (quantizeSchwartzValue
          (Symbol.ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V)
            (hχ.smul contDiff_const)).coefficient u) ⊆ K) ↔
      ∀ x ∉ K, χ x = 0 := by
  rw [tsupport_quantizeSchwartzValue_subset_iff hK
    (fun x _ ↦ (Symbol.ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V)
      (hχ.smul contDiff_const)).continuous_coefficient_slice x)
    (fun x _ ↦ ⟨‖χ x • ContinuousLinearMap.id ℂ V‖, 0, fun ξ ↦ by simp⟩)]
  have hid : ContinuousLinearMap.id ℂ V ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    exact fun h ↦ hw (by simpa using congr($h w))
  refine forall₂_congr fun x _ ↦ ?_
  simp only [Symbol.coefficient_ofSpatial, smul_eq_zero, hid, or_false, forall_const]

omit hχ in
/-- The constant symbol $`1` is the spatial symbol of $`\chi = 1`: it has output support in no
closed proper subset. -/
theorem not_tsupport_quantizeSchwartzValue_ofSpatial_one_subset [Nontrivial V]
    {K : Set (CoordinateSpace n)} (hK : IsClosed K) (hKne : K ≠ Set.univ) :
    ¬∀ u : 𝓢(CoordinateSpace n, V), HasCompactSupport u →
        tsupport (quantizeSchwartzValue
          (Symbol.ofSpatial (fun _ ↦ (1 : ℝ) • ContinuousLinearMap.id ℂ V)
            ((contDiff_const (c := (1 : ℝ))).smul contDiff_const)).coefficient u) ⊆ K := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem K).1 hKne
  exact fun h ↦ one_ne_zero
    ((tsupport_quantizeSchwartzValue_ofSpatial_smul_id_subset_iff (χ := fun _ ↦ (1 : ℝ))
      contDiff_const hK).1 h x hx)

end Spatial

/-! ### The displacement kernel of $`1 + D_v` -/

section Displacement

/-- The symbol $`1 + \langle \xi, v \rangle` of order $`1`, the symbol of
$`1 + D_v = 1 - i \partial_v`. -/
def onePlusInner (v : CoordinateSpace n) : Symbol n ℂ ℂ 1 :=
  Symbol.inclusion zero_le_one (Symbol.const (ContinuousLinearMap.id ℂ ℂ)) + Symbol.ofInner v

@[simp]
theorem coefficient_onePlusInner (v : CoordinateSpace n)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (onePlusInner v).coefficient p = (1 + ((⟪p.2, v⟫ : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
  simp only [onePlusInner, Symbol.coefficient_add, Symbol.coefficient_inclusion,
    Symbol.coefficient_const, Symbol.coefficient_ofInner, Pi.add_apply]
  ext
  simp

/-- $`1 + \langle \xi, v \rangle` quantizes to $`u - i \partial_v u`. -/
theorem quantizeSchwartzValue_onePlusInner (v : CoordinateSpace n) (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    quantizeSchwartzValue (onePlusInner v).coefficient u x = u x - Complex.I * ∂_{v} u x := by
  rw [onePlusInner, Symbol.coefficient_add, Symbol.quantizeSchwartzValue_coefficient_add,
    Symbol.quantizeSchwartzValue_ofInner, Symbol.coefficient_inclusion]
  have h : (Symbol.const (ContinuousLinearMap.id ℂ ℂ) : Symbol n ℂ ℂ 0).coefficient =
      fun _ ↦ ContinuousLinearMap.id ℂ ℂ := funext (Symbol.coefficient_const _)
  rw [h, quantizeSchwartzValue_id, smul_eq_mul]
  ring

/-- The displacement kernel $`\delta_0 - i \partial_v \delta_0` of $`1 + D_v`. -/
def displacementKernel (v : CoordinateSpace n) : 𝓢'(CoordinateSpace n, ℂ) :=
  delta (0 : CoordinateSpace n) - Complex.I • ∂_{v} (delta (0 : CoordinateSpace n))

@[simp]
theorem displacementKernel_apply (v : CoordinateSpace n) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    displacementKernel v φ = φ 0 + Complex.I * ∂_{v} φ 0 := by
  simp [displacementKernel, sub_eq_add_neg]

/-- *The kernel of $`1 + D_v`.* $`\operatorname{Op}(1 + \langle \xi, v \rangle) u (x)` is the
displacement kernel $`\delta_0 - i \partial_v \delta_0` tested on $`z \mapsto u (x - z)`, the
reflection $`z \mapsto u (-z)` of {lean}`u` translated by {lean}`x`. -/
theorem quantizeSchwartzValue_onePlusInner_eq_displacementKernel (v : CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (onePlusInner v).coefficient u x = displacementKernel v
      (compSubConstCLM ℂ x (compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) u)) := by
  rw [quantizeSchwartzValue_onePlusInner, displacementKernel_apply, lineDerivOp_compSubConstCLM]
  simp [lineDerivOp_compCLMOfContinuousLinearEquiv, LineDeriv.lineDerivOp_left_neg, sub_eq_add_neg]

/-- The angular-frequency slice $`\zeta \mapsto 1 + \langle 2\pi\zeta, v \rangle` of
$`1 + \langle \xi, v \rangle` has temperate growth. -/
theorem hasTemperateGrowth_one_add_inner (v : CoordinateSpace n) :
    (fun ζ : CoordinateSpace n ↦ 1 + ((⟪(2 * π) • ζ, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

/-- *The Fourier transform of the displacement kernel* is the function
$`\zeta \mapsto 1 + \langle 2\pi\zeta, v \rangle`, which is the symbol $`1 + \langle \xi, v \rangle`
in the angular frequency $`\xi = 2\pi\zeta`. -/
theorem fourier_displacementKernel (v : CoordinateSpace n) :
    𝓕 (displacementKernel v) = (hasTemperateGrowth_one_add_inner v).toTemperedDistribution := by
  have hg : (fun ζ : CoordinateSpace n ↦ ((⟪ζ, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  ext g
  rw [displacementKernel, FourierTransform.fourier_sub, FourierTransform.fourier_smul,
    TemperedDistribution.fourier_lineDerivOp_eq, fourier_delta_zero]
  simp only [sub_apply, Measure.toTemperedDistribution_apply, smul_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, SchwartzMap.smulLeftCLM_apply_apply hg,
    smul_eq_mul, Function.HasTemperateGrowth.toTemperedDistribution_apply]
  -- The first moment `⟪ζ, v⟫ g ζ` of the Schwartz function `g` is integrable.
  have hi : Integrable fun ζ : CoordinateSpace n ↦ ((⟪ζ, v⟫ : ℝ) : ℂ) * g ζ :=
    (SchwartzMap.smulLeftCLM ℂ _ g).integrable.congr
      (Eventually.of_forall fun ζ ↦ SchwartzMap.smulLeftCLM_apply_apply hg g ζ)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub g.integrable ((hi.const_mul _).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  simp only [real_inner_smul_left]
  push_cast
  linear_combination (-2 * π * (⟪ζ, v⟫ : ℂ) * g ζ) * Complex.I_sq

/-- *The general displacement kernel of $`1 + \langle \xi, v \rangle`.* At every position {lean}`x`,
the displacement kernel {name}`TauCeti.Symbol.displacementKernel` of the symbol
$`1 + \langle \xi, v \rangle`, an operator-valued tempered distribution, is
$`\delta_0 - i \partial_v \delta_0` once read on the scalar $`1`. -/
theorem displacementKernel_onePlusInner_apply (v x : CoordinateSpace n)
    (φ : 𝓢(CoordinateSpace n, ℂ)) :
    (onePlusInner v).displacementKernel x φ 1 = displacementKernel v φ := by
  have hD : 𝓕⁻ (𝓕 (displacementKernel v)) = displacementKernel v :=
    FourierTransform.fourierInv_fourier_eq _
  rw [Symbol.displacementKernel_apply_apply, ← hD, fourierInv_apply, fourier_displacementKernel]
  simp [coefficient_onePlusInner]

/-- *Reversing the displacement sign.* Testing the kernel of $`-v` on {lean}`φ` is testing the
kernel of {lean}`v` on the reflection $`z \mapsto \varphi (-z)`, so reversing the displacement sign
replaces $`1 + \langle \xi, v \rangle` by $`1 - \langle \xi, v \rangle`
({name}`fourier_displacementKernel` applied to $`-v`). -/
theorem displacementKernel_neg_apply (v : CoordinateSpace n) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    displacementKernel (-v) φ =
      displacementKernel v (compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) φ) := by
  simp [lineDerivOp_compCLMOfContinuousLinearEquiv, LineDeriv.lineDerivOp_left_neg]

/-- On $`\mathbb{R}`, recovering the symbol $`1 + \xi` at $`\xi = 2` gives $`3`. -/
theorem tendsto_quantizeSchwartzValue_onePlusInner_two (x : CoordinateSpace 1)
    {φ : 𝓢(CoordinateSpace 1, ℂ)} (hφ : φ 0 = 1) (w : ℂ) :
    Tendsto (fun ε ↦
        Complex.exp (-(⟪x, EuclideanSpace.single 0 2⟫ * Complex.I)) •
          quantizeSchwartzValue (onePlusInner (EuclideanSpace.single 0 1)).coefficient
            (φ.cutoffExponential ε (EuclideanSpace.single 0 2) w) x)
      (𝓝[≠] 0) (𝓝 (3 * w)) := by
  convert Symbol.tendsto_quantizeSchwartzValue_cutoffExponential
    (onePlusInner (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 2) hφ w using 2
  simp [EuclideanSpace.inner_single_left]
  norm_num

/-- On $`\mathbb{R}`, the reversed symbol $`1 - \xi` of the kernel with reversed displacement sign
takes the value $`-1` at $`\xi = 2`. -/
theorem coefficient_onePlusInner_neg_two (x : CoordinateSpace 1) :
    (onePlusInner (-EuclideanSpace.single 0 1)).coefficient (x, EuclideanSpace.single 0 2) =
      (-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
  simp [EuclideanSpace.inner_single_left]
  norm_num

end Displacement

/-! ### The coordinate change $`y = e^x` -/

section Exp

/-- *Transporting $`-y^2 \partial_y^2` along $`y = e^x`.* For {lean}`g` twice continuously
differentiable on $`y > 0` and $`f = g \circ \exp`, the operator $`-y^2 \partial_y^2 = y^2 D_y^2`,
whose symbol is $`y^2 \eta^2`, reads $`-\partial_x^2 + \partial_x` in the coordinate {lean}`x`. Its
principal part $`-\partial_x^2` is the quantization of the pulled-back principal symbol
$`e^{2x} (e^{-x} \xi)^2 = \xi^2`; the first-order term $`\partial_x` is not. -/
theorem neg_exp_sq_mul_deriv_deriv_eq {g : ℝ → ℂ} (hg : ContDiffOn ℝ 2 g (Set.Ioi 0)) (x : ℝ) :
    -((Real.exp x ^ 2 : ℝ) : ℂ) * deriv (deriv g) (Real.exp x) =
      -deriv (deriv (g ∘ Real.exp)) x + deriv (g ∘ Real.exp) x := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hd : DifferentiableOn ℝ g (Set.Ioi 0) := hg.differentiableOn (by norm_num)
  have hd' : DifferentiableOn ℝ (deriv g) (Set.Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hopen).1 hg).2.2.differentiableOn (by norm_num)
  have hderiv : deriv (g ∘ Real.exp) = fun y ↦ (Real.exp y : ℂ) * deriv g (Real.exp y) := by
    funext y
    have hgy := (hd.differentiableAt (hopen.mem_nhds (Real.exp_pos y))).hasDerivAt
    rw [(hgy.scomp y (Real.hasDerivAt_exp y)).deriv, Complex.real_smul]
  have h2 : HasDerivAt (fun y ↦ (Real.exp y : ℂ) * deriv g (Real.exp y))
      ((Real.exp x : ℂ) * deriv g (Real.exp x) +
        (Real.exp x : ℂ) * ((Real.exp x : ℂ) * deriv (deriv g) (Real.exp x))) x := by
    have hgx := (hd'.differentiableAt (hopen.mem_nhds (Real.exp_pos x))).hasDerivAt
    have hc := hgx.scomp x (Real.hasDerivAt_exp x)
    rw [Complex.real_smul] at hc
    exact (Real.hasDerivAt_exp x).ofReal_comp.mul hc
  rw [hderiv, h2.deriv]
  push_cast
  ring

/-- On $`f(x) = x`, the transported operator $`-\partial_x^2 + \partial_x` gives $`1`, whereas
$`-\partial_x^2`, the quantization of the pulled-back principal symbol $`\xi^2`, gives $`0`. -/
theorem neg_deriv_deriv_add_deriv_ofReal (x : ℝ) :
    -deriv (deriv fun y : ℝ ↦ (y : ℂ)) x + deriv (fun y : ℝ ↦ (y : ℂ)) x = 1 ∧
      -deriv (deriv fun y : ℝ ↦ (y : ℂ)) x = 0 := by
  have h : deriv (fun y : ℝ ↦ (y : ℂ)) = fun _ ↦ 1 :=
    funext fun y ↦ (hasDerivAt_id y).ofReal_comp.deriv.trans (by simp)
  simp [h]

/-- $`-\Delta + \partial_v` is the quantization of the full symbol
$`\|\xi\|^2 + i \langle \xi, v \rangle`. -/
theorem quantizeSchwartzValue_negLaplacian_add_ofInner (v : CoordinateSpace n)
    (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n) :
    quantizeSchwartzValue ((ClassicalSymbol.negLaplacian n ℂ).toSymbol +
        Symbol.inclusion one_le_two (Complex.I • Symbol.ofInner v)).coefficient u x =
      -Laplacian.laplacian u x + ∂_{v} u x := by
  rw [Symbol.coefficient_add, Symbol.quantizeSchwartzValue_coefficient_add,
    ClassicalSymbol.quantizeSchwartzValue_negLaplacian, Symbol.coefficient_inclusion,
    Symbol.coefficient_smul, quantizeSchwartzValue_smul_left, Symbol.quantizeSchwartzValue_ofInner,
    smul_smul]
  simp

/-- The difference $`i \langle \xi, v \rangle` between the full symbol
$`\|\xi\|^2 + i \langle \xi, v \rangle` of the transported operator and the pulled-back principal
symbol $`\|\xi\|^2` is not smoothing for $`v \ne 0`: it has no order below $`1`. -/
theorem not_isSmoothing_I_smul_ofInner {v : CoordinateSpace n} (hv : v ≠ 0) :
    ¬(Complex.I • Symbol.ofInner v : Symbol n ℂ ℂ 1).IsSmoothing := by
  intro h
  obtain ⟨b, hb⟩ := Symbol.isSmoothing_iff.1 h 0
  refine Symbol.not_exists_coefficient_eq_ofInner_coefficient hv zero_lt_one
    ⟨-Complex.I • b, ?_⟩
  rw [Symbol.coefficient_smul, hb, Symbol.coefficient_smul, smul_smul]
  simp

end Exp

/-! ### Square partitions -/

/-- Two equal cutoffs $`1 / \sqrt{2}` form a square partition,
$`(1 / \sqrt{2})^2 + (1 / \sqrt{2})^2 = 1`, whereas their unsquared sum is $`\sqrt{2}`. -/
theorem inv_sqrt_two_sq_add_sq :
    (√2)⁻¹ ^ 2 + (√2)⁻¹ ^ 2 = (1 : ℝ) ∧ (√2)⁻¹ + (√2)⁻¹ = √2 := by
  have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  constructor
  · rw [inv_pow, h]
    norm_num
  · field_simp
    linarith

end TauCeti.GlobalQuantizationExample
