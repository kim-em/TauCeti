/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.SpecialFunctions.Gaussian.HolomorphicReproducing
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fock space as a space of entire functions

For signs $`\varepsilon : \iota \to \mathbb{Z}^x`, the Fock space $`\mathcal{F}(\varepsilon)`
({name}`TauCeti.Fock.FockSpace`) is a space of integrable functions on $`\iota \to \mathbb{C}`,
reproduced by the Gaussian $`e(x) = \exp(-|x|^2 / 2)`, with the $`L^1` norm for the measure
$`\mu = \pi^{-|\iota|} dx`. With the holomorphic coordinates $`\zeta`, the _Bargmann map_

  $`(\mathfrak{b} v)(z) = \exp(|z|^2 / 2) v(\zeta(z))`

identifies it with a space of entire functions:

* $`\mathfrak{b} v` is entire. Indeed, the reproducing identity of $`v` and the formula for the
  reproducing kernel of the Gaussian give
  $`(\mathfrak{b} v)(z) = \int v(y) e(y) \exp\left(\sum_i \overline{\zeta(y)(i)} z(i)\right) d\mu(y)`,
  an integral of entire functions of $`z` dominated, for $`z` in a ball, by
  $`\|v\| \exp (C |y|) |e(y)|`.
* $`\mathfrak{b}` is linear, and $`\int |\mathfrak{b} v (z)| \exp(-|z|^2 / 2) \, d\mu(z) = \|v\|`,
  because $`\zeta` preserves $`\mu`. So $`\mathfrak{b}` is an injective linear isometry from
  $`\mathcal{F}(\varepsilon)` into the entire functions $`F` for which $`|F(z)| \exp(-|z|^2 / 2)` is
  integrable, normed by that integral.
* $`\mathfrak{b}` is onto that space: for such an entire $`F`, the function
  $`v(x) = e(x) F(\zeta(x))` is integrable and reproduced, because
  $`\int F(w) \exp\left(\sum_i \overline{w(i)} z(i)\right) \exp(-|w|^2) \, d\mu(w) = F(z)`
  ({name}`TauCeti.integral_mul_cexp_reproducing`), and $`\mathfrak{b} v = F`.
* The inner product of $`\mathcal{F}(\varepsilon)` is
  $`\langle v, w\rangle = \int \overline{\mathfrak{b} v (z)} \, \mathfrak{b} w (z) \exp(-|z|^2) \, d\mu(z)`.
* The polynomial vector $`v_P` is sent to the polynomial $`P`, and the vacuum to $`1`.
* The Heisenberg operators become
  $`\mathfrak{b} (\varrho(y) v)(z) = \exp\left(\sum_i \overline{\zeta(y)(i)} z(i) - |y|^2 / 2\right) \mathfrak{b} v (z - \zeta(y))`.

## Main definitions

* {forward}`TauCeti.Fock.bargmann`: the Bargmann map
  $`\mathfrak{b} : \mathcal{F}(\varepsilon) \to ((\iota \to \mathbb{C}) \to \mathbb{C})`, as a
  linear map.
* {forward}`TauCeti.Fock.ofEntire`: the Fock vector $`x \mapsto e(x) F(\zeta(x))` of an entire
  function $`F` with $`\int |F(z)| \exp(-|z|^2 / 2) \, d\mu(z) < \infty`, the inverse of
  $`\mathfrak{b}`.

## Main results

* {forward}`TauCeti.Fock.bargmann_eq_integral`, {forward}`TauCeti.Fock.differentiable_bargmann`: the
  integral formula for $`\mathfrak{b} v`, and $`\mathfrak{b} v` is entire.
* {forward}`TauCeti.Fock.integrable_norm_bargmann_mul_exp`,
  {forward}`TauCeti.Fock.integral_norm_bargmann_mul_exp`,
  {forward}`TauCeti.Fock.bargmann_injective`: $`\mathfrak{b}` is an injective isometry for the
  weighted $`L^1` norm.
* {forward}`TauCeti.Fock.integrable_norm_bargmann_sq_mul_exp`,
  {forward}`TauCeti.Fock.integral_norm_bargmann_sq_mul_exp_le`: $`\mathfrak{b} v` lies in the
  Gaussian $`L^2` space, with $`\int |\mathfrak{b} v (z)|^2 \exp(-|z|^2) \, d\mu(z) \le \|v\|^2`.
* {forward}`TauCeti.Fock.bargmann_ofEntire`, {forward}`TauCeti.Fock.ofEntire_bargmann`,
  {forward}`TauCeti.Fock.mem_range_bargmann_iff`: $`\mathfrak{b}` is a bijection of
  $`\mathcal{F}(\varepsilon)` onto the entire functions $`F` with
  $`\int |F(z)| \exp(-|z|^2 / 2) \, d\mu(z) < \infty`, inverted by {forward}`TauCeti.Fock.ofEntire`.
* {forward}`TauCeti.Fock.innerSL_eq_integral_bargmann`: the inner product as a Gaussian $`L^2`
  pairing.
* {forward}`TauCeti.Fock.bargmann_polyVector`, {forward}`TauCeti.Fock.bargmann_vacuum`:
  $`\mathfrak{b} v_P = P` and $`\mathfrak{b} e = 1`.
* {forward}`TauCeti.Fock.bargmann_heisenbergRep`: the Heisenberg operators in the Bargmann picture.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  part I*, Comm. Pure Appl. Math. 14 (1961), 187–214.
* G. B. Folland, _Harmonic analysis in phase space_, Ann. of Math. Stud. 122 (1989), Chapter 1.
-/

public noncomputable section

open MeasureTheory Complex Finset MvPolynomial
open scoped ComplexConjugate

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### The Bargmann map -/

variable (ε) in
/-- The _Bargmann map_ $`(\mathfrak{b} v)(z) = \exp(|z|^2 / 2) v(\zeta(z))` from the Fock space
$`\mathcal{F}(\varepsilon)` to the functions on $`\iota \to \mathbb{C}`, with $`\zeta` the
holomorphic coordinates. Its values are entire functions
({forward}`TauCeti.Fock.differentiable_bargmann`), and it is isometric for the norm
$`\int |F(z)| \exp(-|z|^2 / 2) \, d\mu(z)` ({forward}`TauCeti.Fock.integral_norm_bargmann_mul_exp`).
-/
def bargmann : FockSpace ε →ₗ[ℂ] (ι → ℂ) → ℂ :=
  LinearMap.pi fun z ↦ cexp ((∑ i, (‖z i‖ : ℂ) ^ 2) / 2) •
    (ReproducingModel.evalCLM (holomorphicCoord ε z)).toLinearMap

/-- The values of the Bargmann map: $`(\mathfrak{b} v)(z) = \exp(|z|^2 / 2) v(\zeta(z))`. -/
theorem bargmann_apply (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε v z = cexp ((∑ i, (‖z i‖ : ℂ) ^ 2) / 2) * v (holomorphicCoord ε z) := by
  simp [bargmann]

/-- $`\mathfrak{b} v (z) e(z) = v(\zeta(z))`. -/
theorem bargmann_mul_gaussian (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε v z * gaussian ι z = v (holomorphicCoord ε z) := by
  rw [bargmann_apply]
  linear_combination v (holomorphicCoord ε z) * cexp_mul_gaussian z

/-- $`\mathfrak{b} v (z) = v(\zeta(z)) / e(z)`. -/
theorem bargmann_apply_eq_div (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε v z = v (holomorphicCoord ε z) / gaussian ι z :=
  eq_div_of_mul_eq (gaussian_ne_zero z) (bargmann_mul_gaussian v z)

/-- *The polynomial vector $`v_P` is the polynomial {lean}`P`*: $`\mathfrak{b} v_P = P`. -/
@[simp]
theorem bargmann_polyVector (P : MvPolynomial ι ℂ) :
    bargmann ε (polyVector ε P) = fun z ↦ eval z P := by
  ext z
  rw [bargmann_apply_eq_div, polyVector_apply, holomorphicCoord_holomorphicCoord,
    gaussian_holomorphicCoord, mul_div_cancel_right₀ _ (gaussian_ne_zero z)]

/-- The vacuum is sent to the constant function $`1`. -/
@[simp]
theorem bargmann_vacuum : bargmann ε (ReproducingModel.vacuum : FockSpace ε) = fun _ ↦ 1 := by
  rw [← polyVector_one, bargmann_polyVector]
  simp

/-! ### Holomorphy -/

/-- *The integral formula for the Bargmann map*: by the reproducing identity,
$`\mathfrak{b} v (z) = \int v(y) e(y) \exp\left(\sum_i \overline{\zeta(y)(i)} z(i)\right) d\mu(y)`.
-/
theorem bargmann_eq_integral (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε v z = ∫ y, v y * gaussian ι y *
      cexp (∑ i, conj (holomorphicCoord ε y i) * z i) ∂measure ι := by
  have h := ReproducingModel.integral_mul_kernel v (holomorphicCoord ε z)
  simp_rw [heisenbergDatum_mul_gaussian, holomorphicCoord_holomorphicCoord,
    gaussian_holomorphicCoord] at h
  rw [bargmann_apply, ← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  linear_combination (v y * gaussian ι y * cexp (∑ i, conj (holomorphicCoord ε y i) * z i)) *
    cexp_mul_gaussian z

/-- The integrand of {name}`TauCeti.Fock.bargmann_eq_integral`, for {lean}`z` within distance $`1`
of {lean}`z₀`, is bounded by $`\|v\| \exp (|\iota| (\|z_0\| + 1) \|y\|) |e(y)|`. -/
private theorem norm_bargmann_integrand_le (v : FockSpace ε) {z₀ z : ι → ℂ}
    (hz : z ∈ Metric.ball z₀ 1) (y : ι → ℂ) :
    ‖v y * gaussian ι y * cexp (∑ i, conj (holomorphicCoord ε y i) * z i)‖ ≤
      ‖v‖ * (Real.exp (Fintype.card ι * (‖z₀‖ + 1) * ‖y‖) * ‖gaussian ι y‖) := by
  have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := (norm_lt_of_mem_ball hz).le
  rw [norm_mul, norm_mul, Complex.norm_exp, mul_assoc, mul_comm (Real.exp _)]
  gcongr
  · exact ReproducingModel.norm_apply_le v y
  · have h := norm_phase_le (ε := ε) y (holomorphicCoord ε z)
    rw [holomorphicCoord_holomorphicCoord] at h
    refine (re_le_norm _).trans (h.trans ?_)
    rw [norm_holomorphicCoord, mul_right_comm]
    gcongr

/-- *The Bargmann map takes values in entire functions.* -/
theorem differentiable_bargmann (v : FockSpace ε) : Differentiable ℂ (bargmann ε v) := by
  have h := analyticOnNhd_integral_of_dominated (μ := measure ι) isOpen_univ
    (F := fun z y ↦ v y * gaussian ι y * cexp (∑ i, conj (holomorphicCoord ε y i) * z i))
    (fun z _ ↦ by fun_prop)
    (fun z₀ _ ↦ ⟨_, Metric.ball_mem_nhds z₀ one_pos, _,
      (integrable_exp_mul_norm_gaussian _).const_mul ‖v‖,
      .of_forall fun y z hz ↦ norm_bargmann_integrand_le v hz y⟩)
    (.of_forall fun y ↦ by fun_prop)
  rw [funext (bargmann_eq_integral v)]
  exact fun z ↦ (h z (Set.mem_univ z)).differentiableAt

/-! ### The norm and the inner product -/

/-- $`|\mathfrak{b} v (z)| \exp(-|z|^2 / 2) = |v(\zeta(z))|`. -/
theorem norm_bargmann_mul_exp (v : FockSpace ε) (z : ι → ℂ) :
    ‖bargmann ε v z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) = ‖v (holomorphicCoord ε z)‖ := by
  rw [← norm_gaussian, ← norm_mul, bargmann_mul_gaussian]

/-- The Bargmann image of a Fock vector {lean}`v` satisfies the integrability condition
$`\int |\mathfrak{b} v (z)| \exp(-|z|^2 / 2) \, d\mu(z) < \infty`. -/
theorem integrable_norm_bargmann_mul_exp (v : FockSpace ε) :
    Integrable (fun z ↦ ‖bargmann ε v z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) (measure ι) := by
  simp_rw [norm_bargmann_mul_exp]
  exact (measurePreserving_holomorphicCoord.integrable_comp_emb
    measurableEmbedding_holomorphicCoord).mpr v.integrable.norm

/-- *The Bargmann map is isometric*:
$`\int |\mathfrak{b} v (z)| \exp(-|z|^2 / 2) \, d\mu(z) = \|v\|`, for $`\mu = \pi^{-|\iota|} dx`. -/
theorem integral_norm_bargmann_mul_exp (v : FockSpace ε) :
    ∫ z, ‖bargmann ε v z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) ∂measure ι = ‖v‖ := by
  simp_rw [norm_bargmann_mul_exp]
  rw [measurePreserving_holomorphicCoord.integral_comp measurableEmbedding_holomorphicCoord
    (fun x ↦ ‖v x‖), ReproducingModel.norm_eq_integral_norm]

/-- *The Bargmann image of a Fock vector lies in the Gaussian $`L^2` space*:
$`|\mathfrak{b} v (z)|^2 \exp(-|z|^2)` is integrable for $`\mu = \pi^{-|\iota|} dx`. -/
theorem integrable_norm_bargmann_sq_mul_exp (v : FockSpace ε) :
    Integrable (fun z ↦ ‖bargmann ε v z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2)) (measure ι) :=
  integrable_measure_iff.2 <| integrable_norm_sq_mul_exp_neg_sum_norm_sq
    (differentiable_bargmann v) (integrable_measure_iff.1 (integrable_norm_bargmann_mul_exp v))

/-- *The Gaussian $`L^2` norm is bounded by the Fock norm*:
$`\int |\mathfrak{b} v (z)|^2 \exp(-|z|^2) \, d\mu(z) \le \|v\|^2` for $`\mu = \pi^{-|\iota|} dx`.
-/
theorem integral_norm_bargmann_sq_mul_exp_le (v : FockSpace ε) :
    ∫ z, ‖bargmann ε v z‖ ^ 2 * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι ≤ ‖v‖ ^ 2 := by
  have h := integral_norm_sq_mul_exp_neg_sum_norm_sq_le (differentiable_bargmann v)
    (integrable_measure_iff.1 (integrable_norm_bargmann_mul_exp v))
  rwa [← measure_def, integral_norm_bargmann_mul_exp] at h

/-- The Bargmann map is injective. -/
theorem bargmann_injective : Function.Injective (bargmann ε) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ norm_eq_zero.1 ?_
  rw [← integral_norm_bargmann_mul_exp, hv]
  simp

/-- *The inner product in the Bargmann picture*:
$`\langle v, w\rangle = \int \overline{\mathfrak{b} v (z)} \, \mathfrak{b} w (z) \exp(-|z|^2) \, d\mu(z)`,
for $`\mu = \pi^{-|\iota|} dx`. -/
theorem innerSL_eq_integral_bargmann (v w : FockSpace ε) :
    ReproducingModel.innerSL v w =
      ∫ z, conj (bargmann ε v z) * bargmann ε w z * Real.exp (-∑ i, ‖z i‖ ^ 2) ∂measure ι := by
  have h (z : ι → ℂ) : conj (bargmann ε v z) * bargmann ε w z * Real.exp (-∑ i, ‖z i‖ ^ 2) =
      conj (v (holomorphicCoord ε z)) * w (holomorphicCoord ε z) := by
    rw [← bargmann_mul_gaussian v, ← bargmann_mul_gaussian w, ← conj_gaussian_mul_gaussian,
      map_mul]
    ring
  simp_rw [h]
  rw [measurePreserving_holomorphicCoord.integral_comp measurableEmbedding_holomorphicCoord
    (fun x ↦ conj (v x) * w x), ReproducingModel.innerSL_apply]

/-! ### Surjectivity onto the entire functions of finite weighted $`L^1` norm -/

omit [DecidableEq ι] in
/-- If $`|F(z)| \exp(-|z|^2 / 2)` is integrable and {lean}`F` is a.e. strongly measurable, then
$`x \mapsto e(x) F(\zeta(x))` is integrable for $`\mu = \pi^{-|\iota|} dx`. -/
private theorem integrable_gaussian_mul_comp_holomorphicCoord {F : (ι → ℂ) → ℂ}
    (hF : AEStronglyMeasurable F (measure ι))
    (h1 : Integrable (fun z ↦ ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) (measure ι)) :
    Integrable (fun x ↦ gaussian ι x * F (holomorphicCoord ε x)) (measure ι) := by
  have hg : Integrable (fun w ↦ gaussian ι w * F w) (measure ι) := by
    refine (integrable_norm_iff (f := fun w ↦ gaussian ι w * F w)
      (continuous_gaussian.aestronglyMeasurable.mul hF)).1 ?_
    simpa only [norm_mul, norm_gaussian, mul_comm (Real.exp _)] using h1
  -- The function is `w ↦ e(w) F(w)` composed with `ζ`, as `e(ζ(x)) = e(x)`.
  have hcomp := (measurePreserving_holomorphicCoord (ε := ε).integrable_comp_emb
    measurableEmbedding_holomorphicCoord).2 hg
  simpa only [Function.comp_def, gaussian_holomorphicCoord] using hcomp

/-- The function $`x \mapsto e(x) F(\zeta(x))` is reproduced by the kernel of the Gaussian when
{lean}`F` is entire and $`|F(z)| \exp(-|z|^2 / 2)` is integrable for $`\mu = \pi^{-|\iota|} dx`. -/
private theorem integral_gaussian_mul_comp_holomorphicCoord_mul_kernel {F : (ι → ℂ) → ℂ}
    (hF : Differentiable ℂ F)
    (h1 : Integrable (fun z ↦ ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) (measure ι))
    (x : ι → ℂ) :
    ∫ y, gaussian ι y * F (holomorphicCoord ε y) *
        (heisenbergDatum ε y x * gaussian ι (x - y)) ∂measure ι =
      gaussian ι x * F (holomorphicCoord ε x) := by
  rw [integrable_measure_iff] at h1
  have hsq (y : ι → ℂ) : gaussian ι y * gaussian ι y = cexp (-∑ i, (‖y i‖ : ℂ) ^ 2) := by
    rw [gaussian_apply, ← Complex.exp_add]
    ring_nf
  -- After `heisenbergDatum_mul_gaussian`, the integrand is `e(x)` times the reproducing
  -- integrand of `F` at `ζ(x)`, evaluated at `ζ(y)`.
  set G : (ι → ℂ) → ℂ := fun w ↦ F w * (cexp (∑ i, conj (w i) * holomorphicCoord ε x i) *
    cexp (-∑ i, (‖w i‖ : ℂ) ^ 2)) with hG
  have hk (y : ι → ℂ) : gaussian ι y * F (holomorphicCoord ε y) *
      (heisenbergDatum ε y x * gaussian ι (x - y)) = gaussian ι x * G (holomorphicCoord ε y) := by
    simp only [hG, heisenbergDatum_mul_gaussian, norm_holomorphicCoord_apply]
    linear_combination gaussian ι x * F (holomorphicCoord ε y) *
      cexp (∑ i, conj (holomorphicCoord ε y i) * holomorphicCoord ε x i) * hsq y
  simp only [hk]
  rw [integral_const_mul, measurePreserving_holomorphicCoord.integral_comp
    measurableEmbedding_holomorphicCoord G, measure_def, hG,
    integral_mul_cexp_reproducing hF h1 (holomorphicCoord ε x)]

variable (ε) in
/-- The Fock vector $`v(x) = e(x) F(\zeta(x))` of an entire function {lean}`F` on
$`\iota \to \mathbb{C}` with $`\int |F(z)| \exp(-|z|^2 / 2) \, d\mu(z) < \infty`, for
$`\mu = \pi^{-|\iota|} dx`. It is the preimage of {lean}`F` under the Bargmann map
({forward}`TauCeti.Fock.bargmann_ofEntire`).
-/
def ofEntire {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h1 : Integrable (fun z ↦ ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) (measure ι)) :
    FockSpace ε :=
  ReproducingModel.mk _
    (integrable_gaussian_mul_comp_holomorphicCoord hF.continuous.aestronglyMeasurable h1)
    (integral_gaussian_mul_comp_holomorphicCoord_mul_kernel hF h1)

/-- The values of {name}`ofEntire`:
$`(\operatorname{ofEntire}(\varepsilon, hF, h1))(x) = e(x) F(\zeta(x))`. -/
@[simp]
theorem ofEntire_apply {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h1 : Integrable (fun z ↦ ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) (measure ι))
    (x : ι → ℂ) : ofEntire ε hF h1 x = gaussian ι x * F (holomorphicCoord ε x) :=
  ReproducingModel.mk_apply ..

/-- *The Bargmann map is onto*: an entire function {lean}`F` with
$`\int |F(z)| \exp(-|z|^2 / 2) \, d\mu(z) < \infty` is $`\mathfrak{b} v` for
$`v(x) = e(x) F(\zeta(x))`. -/
@[simp]
theorem bargmann_ofEntire {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h1 : Integrable (fun z ↦ ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) (measure ι)) :
    bargmann ε (ofEntire ε hF h1) = F := by
  ext z
  rw [bargmann_apply_eq_div, ofEntire_apply, holomorphicCoord_holomorphicCoord,
    gaussian_holomorphicCoord, mul_div_cancel_left₀ _ (gaussian_ne_zero z)]

/-- Every Fock vector {lean}`v` is the vector {name}`ofEntire` of its Bargmann transform
$`\mathfrak{b} v`. -/
@[simp]
theorem ofEntire_bargmann (v : FockSpace ε) :
    ofEntire ε (differentiable_bargmann v) (integrable_norm_bargmann_mul_exp v) = v :=
  bargmann_injective (bargmann_ofEntire _ _)

/-- The norm of {lean}`ofEntire ε hF h1` is the weighted $`L^1` norm
$`\int |F(z)| \exp(-|z|^2 / 2) \, d\mu(z)` of {lean}`F`, for $`\mu = \pi^{-|\iota|} dx`. -/
theorem norm_ofEntire {F : (ι → ℂ) → ℂ} (hF : Differentiable ℂ F)
    (h1 : Integrable (fun z ↦ ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) (measure ι)) :
    ‖ofEntire ε hF h1‖ = ∫ z, ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2) ∂measure ι := by
  rw [← integral_norm_bargmann_mul_exp, bargmann_ofEntire]

/-- *The range of the Bargmann map*: a function {lean}`F` on $`\iota \to \mathbb{C}` is
$`\mathfrak{b} v` for some Fock vector $`v` if and only if {lean}`F` is entire and
$`\int |F(z)| \exp(-|z|^2 / 2) \, d\mu(z) < \infty`, for $`\mu = \pi^{-|\iota|} dx`. -/
theorem mem_range_bargmann_iff {F : (ι → ℂ) → ℂ} :
    F ∈ LinearMap.range (bargmann ε) ↔ Differentiable ℂ F ∧
      Integrable (fun z ↦ ‖F z‖ * Real.exp (-(∑ i, ‖z i‖ ^ 2) / 2)) (measure ι) := by
  refine ⟨?_, fun ⟨hF, h1⟩ ↦ ⟨ofEntire ε hF h1, bargmann_ofEntire hF h1⟩⟩
  rintro ⟨v, rfl⟩
  exact ⟨differentiable_bargmann v, integrable_norm_bargmann_mul_exp v⟩

/-! ### The Heisenberg operators -/

/-- *The Heisenberg operators in the Bargmann picture*:
$`\mathfrak{b} (\varrho(y) v)(z) = \exp\left(\sum_i \overline{\zeta(y)(i)} z(i) - |y|^2 / 2\right) \mathfrak{b} v (z - \zeta(y))`.
-/
theorem bargmann_heisenbergRep (y : ι → ℂ) (v : FockSpace ε) (z : ι → ℂ) :
    bargmann ε (ReproducingModel.heisenbergRep y v) z =
      cexp (∑ i, conj (holomorphicCoord ε y i) * z i - (∑ i, (‖y i‖ : ℂ) ^ 2) / 2) *
        bargmann ε v (z - holomorphicCoord ε y) := by
  have hk := heisenbergDatum_mul_gaussian (ε := ε) (holomorphicCoord ε z) y
  have hζ : holomorphicCoord ε (z - holomorphicCoord ε y) = holomorphicCoord ε z - y := by
    rw [holomorphicCoord_sub, holomorphicCoord_holomorphicCoord]
  rw [holomorphicCoord_holomorphicCoord, gaussian_holomorphicCoord, ← hζ,
    gaussian_holomorphicCoord] at hk
  have hE : cexp (∑ i, conj (holomorphicCoord ε y i) * z i - (∑ i, (‖y i‖ : ℂ) ^ 2) / 2) =
      gaussian ι y * cexp (∑ i, conj (holomorphicCoord ε y i) * z i) := by
    rw [gaussian_apply, ← Complex.exp_add]
    congr 1
    ring
  -- Clear the Gaussian denominators of `𝔟 = v ∘ ζ / e`: what remains is `v(ζ(z) - y)` times `hk`.
  rw [bargmann_apply_eq_div (ReproducingModel.heisenbergRep y v), bargmann_apply_eq_div v,
    ReproducingModel.heisenbergRep_apply, hE, hζ,
    mul_div_assoc', div_eq_div_iff (gaussian_ne_zero _) (gaussian_ne_zero _)]
  linear_combination v (holomorphicCoord ε z - y) * hk

end TauCeti.Fock
