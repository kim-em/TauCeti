/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Quantization
public import TauCeti.Analysis.Distribution.SchwartzSpace.Slice.WithLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier
import TauCeti.Analysis.Pseudodifferential.LinearChange
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Bounds
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Quantization of coefficients that depend on one factor of a product

Let $`E` and $`D` be finite-dimensional real inner product spaces and $`a(x, \xi)` a coefficient on
$`E \times E`, for instance the symbol of an operator $`P = \operatorname{Op}(a)` on $`E`. On the
Euclidean product {forward_lean}`WithLp 2 (E × D)` the coefficient
$`(z, \zeta) \mapsto a(z_1, \zeta_1)`, which ignores the second position and the second frequency,
is the coefficient of the amplified operator $`P \otimes 1`. This file shows that its quantization
is $`P` acting in the first variable, with the second variable as a parameter:

$`\operatorname{Op}(a \circ (\operatorname{fst} \times \operatorname{fst})) u (x, y) = \operatorname{Op}(a) (u (\cdot, y)) (x)`

for every Schwartz function $`u` on {forward_lean}`WithLp 2 (E × D)`
({forward}`TauCeti.quantizeSchwartzValue_comp_prodMap_fstL`), where $`u (\cdot, y)` is the Schwartz
slice {name}`SchwartzMap.withLpSliceLeftCLM`. Symmetrically, a coefficient
$`(z, \zeta) \mapsto b(z_2, \zeta_2)` of the second factor quantizes to
$`1 \otimes \operatorname{Op}(b)`, acting in the second variable with the first as a parameter
({forward}`TauCeti.quantizeSchwartzValue_comp_prodMap_sndL`). On simple tensors
$`u (x, y) = \psi y \cdot f x` this reads
$`\operatorname{Op}(a \circ (\operatorname{fst} \times \operatorname{fst})) (f \otimes \psi) = \operatorname{Op}(a) f \otimes \psi`
({forward}`TauCeti.quantizeSchwartzValue_comp_prodMap_fstL_of_apply_eq_smul`), and likewise for the
second factor ({forward}`TauCeti.quantizeSchwartzValue_comp_prodMap_sndL_of_apply_eq_smul`). The
fibres $`V` are arbitrary, so for $`V = V_0 \otimes W_0` and the coefficient $`a(x, \xi) \otimes 1`
this is the amplification of an operator between bundles over the first factor to the external
tensor product of bundles.

A product chart reads {forward_lean}`WithLp 2 (E × D)` in a single Euclidean space $`E'`, such as
$`\mathbb{R}^{n + n'}`, through a linear isometry
$`e : E' \simeq \operatorname{WithLp}(2, E \times D)`. Since an isometry transforms positions and
frequencies alike ({name}`TauCeti.quantizeSchwartzValue_comp_prodMap_linearIsometryEquiv`), the
coefficient $`a(P_1 z, P_1 \zeta)` with $`P_1 = \operatorname{fst} \circ e` quantizes in these
coordinates to the action of $`\operatorname{Op}(a)` in the first variable,
$`\operatorname{Op}(a \circ (P_1 \times P_1)) u (z) = \operatorname{Op}(a) (v (\cdot, y)) (x)` for
$`(x, y) = e(z)` and $`v = u \circ e^{-1}`
({forward}`TauCeti.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv`), and likewise
for the second factor
({forward}`TauCeti.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv`). For a symbol
$`a` on $`\mathbb{R}^n` and $`E' = \mathbb{R}^N` these hold without further hypotheses
({forward}`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv`,
{forward}`TauCeti.Symbol.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv`).

In product charts these identities identify the amplified operators $`P \otimes 1` and
$`1 \otimes Q` with quantizations of coefficients on the product, as needed to decompose the
external product of two operators chart by chart. The coefficient $`a(z_1, \zeta_1)` is not a symbol
on the product: its frequency derivatives do not decay in the second frequency. Cut off near the
axis $`\zeta_1 = 0`, such a lift becomes a symbol
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.ConicLift")}`TauCeti.Symbol.conicLift`),
whose quantization is close to that of the uncut lift
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.ConicLift")}`TauCeti.Symbol.exists_eLpNorm_smul_fourier_smul_quantizeSchwartzValue_sub_conicLift_le`).

## The argument

The quantization integral over $`\zeta = (\xi, \eta)` is an integral over $`E \times D`, and
Fubini's theorem integrates in $`\eta` first. The Fourier transform of $`u` is the partial transform
in the first variable followed by that in the second
({name}`SchwartzMap.fourier_eq_partialFourierSnd_partialFourierFst`), so for fixed $`\xi` the
$`\eta`-integral $`\int \exp(2\pi i \langle \eta, y \rangle) \mathcal{F} u (\xi, \eta) \, d\eta` is
Fourier inversion in the second variable
({name}`SchwartzMap.integral_fourierChar_smul_fourier_toLp_snd`). It returns the partial transform
$`\mathcal{F} (u (\cdot, y)) \xi` in the first variable, and the remaining $`\xi`-integral is the
quantization of $`a` on the slice $`u (\cdot, y)`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators $`P \otimes 1` and $`1 \otimes Q` on a product).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1.
-/

public section

noncomputable section

open MeasureTheory Real WithLp FourierTransform
open scoped SchwartzMap RealInnerProductSpace

namespace TauCeti

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-! ### Coefficients of one factor -/

omit [CompleteSpace V] in
/-- A growth bound $`\|a(x, \xi)\| \le C \langle\xi\rangle^m` gives
$`\|a(x, \xi)\| \le C \langle\zeta\rangle^{\max(m, 0)}` whenever $`\|\xi\| \le \|\zeta\|`, for
instance for a component {lean}`ξ` of a frequency {lean}`ζ` on a product. -/
private theorem norm_le_of_norm_le_norm {X G : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup G] {a : X × X → V →L[ℂ] W} {x : X} {C m : ℝ}
    (hC : ∀ ξ, ‖a (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) {ξ : X} {ζ : G} (h : ‖ξ‖ ≤ ‖ζ‖) :
    ‖a (x, ξ)‖ ≤ C * (1 + ‖ζ‖ ^ 2) ^ (max m 0 / 2) := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC ξ)) (by positivity)
  exact (hC ξ).trans (mul_le_mul_of_nonneg_left
    (Real.one_add_sq_rpow_le_one_add_sq_rpow_max_of_abs_le (by simpa using h) m) hC0)

/-- *A coefficient of the first factor acts in the first variable.* Let $`a(x, \xi)` be a
coefficient on $`E \times E` with $`\xi \mapsto a(x_1, \xi)` measurable and of polynomial growth at
the point $`x_1`. On {lean}`WithLp 2 (E × D)` the coefficient $`(z, \zeta) \mapsto a(z_1, \zeta_1)`
quantizes, at $`z = (x_1, y)`, to the quantization of {lean}`a` on the slice $`u (\cdot, y)`:

$`\operatorname{Op}(a \circ (\operatorname{fst} \times \operatorname{fst})) u (x_1, y) = \operatorname{Op}(a) (u (\cdot, y)) (x_1)`.

So $`\operatorname{Op}(a \circ (\operatorname{fst} \times \operatorname{fst}))` is
$`\operatorname{Op}(a) \otimes 1`, acting in the first variable with the second as a parameter. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL {a : E × E → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hmeas : AEStronglyMeasurable fun ξ ↦ a (z.fst, ξ)) {C m : ℝ}
    (hC : ∀ ξ, ‖a (z.fst, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) (u : 𝓢(WithLp 2 (E × D), V)) :
    quantizeSchwartzValue (a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceLeftCLM ℂ z.snd u) z.fst := by
  by_cases hW : CompleteSpace W
  swap
  · simp [quantizeSchwartzValue_of_not_completeSpace hW]
  set b := a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)
  have hint := integrable_quantizeSchwartzValue_integrand (a := b) (x := z)
    (hmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp (volume_preserving_ofLp E D).quasiMeasurePreserving))
    (fun ζ ↦ norm_le_of_norm_le_norm hC (norm_fst_le _ ζ)) (𝓕 u)
  -- The integrand at `(ξ, η)`: the character splits, and `a(z₁, 2π ξ)` does not depend on `η`.
  have hsplit (ξ : E) (η : D) :
      𝐞 ⟪toLp 2 (ξ, η), z⟫ • b (z, (2 * π) • toLp 2 (ξ, η)) (𝓕 u (toLp 2 (ξ, η))) =
        𝐞 ⟪ξ, z.fst⟫ • a (z.fst, (2 * π) • ξ) (𝐞 ⟪η, z.snd⟫ • 𝓕 u (toLp 2 (ξ, η))) := by
    simp only [b, Function.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      fstL_apply, prod_inner_apply, toLp_fst, ← toLp_smul, Prod.smul_mk, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.coe_mul, map_smul, smul_smul, ofLp_fst, ofLp_snd]
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def,
    hint.integral_eq_integral_integral_toLp]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hφ : Integrable fun η : D ↦ 𝐞 ⟪η, z.snd⟫ • 𝓕 u (toLp 2 (ξ, η)) := by
    simpa [inner_neg_right] using
      (Real.fourierIntegral_convergent_iff (μ := volume) (-z.snd)).2
        (SchwartzMap.withLpSliceRightCLM ℂ ξ (𝓕 u)).integrable
  simp only [hsplit]
  rw [← SchwartzMap.integral_fourierChar_smul_fourier_toLp_snd,
    ← (a (z.fst, (2 * π) • ξ)).integral_comp_comm hφ]
  simp only [Circle.smul_def]
  exact integral_smul _ _

/-- *A coefficient of the second factor acts in the second variable.* Let $`a(y, \eta)` be a
coefficient on $`D \times D` with $`\eta \mapsto a(y_2, \eta)` measurable and of polynomial growth
at the point $`y_2`. On {lean}`WithLp 2 (E × D)` the coefficient
$`(z, \zeta) \mapsto a(z_2, \zeta_2)` quantizes, at $`z = (x, y_2)`, to the quantization of
{lean}`a` on the slice $`u (x, \cdot)`:

$`\operatorname{Op}(a \circ (\operatorname{snd} \times \operatorname{snd})) u (x, y_2) = \operatorname{Op}(a) (u (x, \cdot)) (y_2)`.

So $`\operatorname{Op}(a \circ (\operatorname{snd} \times \operatorname{snd}))` is
$`1 \otimes \operatorname{Op}(a)`, acting in the second variable with the first as a parameter. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL {a : D × D → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hmeas : AEStronglyMeasurable fun η ↦ a (z.snd, η)) {C m : ℝ}
    (hC : ∀ η, ‖a (z.snd, η)‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (m / 2)) (u : 𝓢(WithLp 2 (E × D), V)) :
    quantizeSchwartzValue (a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceRightCLM ℂ z.fst u) z.snd := by
  by_cases hW : CompleteSpace W
  swap
  · simp [quantizeSchwartzValue_of_not_completeSpace hW]
  set b := a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)
  have hint := integrable_quantizeSchwartzValue_integrand (a := b) (x := z)
    (hmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp (volume_preserving_ofLp E D).quasiMeasurePreserving))
    (fun ζ ↦ norm_le_of_norm_le_norm hC (norm_snd_le _ ζ)) (𝓕 u)
  -- The integrand at `(ξ, η)`: the character splits, and `a(z₂, 2π η)` does not depend on `ξ`.
  have hsplit (ξ : E) (η : D) :
      𝐞 ⟪toLp 2 (ξ, η), z⟫ • b (z, (2 * π) • toLp 2 (ξ, η)) (𝓕 u (toLp 2 (ξ, η))) =
        𝐞 ⟪η, z.snd⟫ • a (z.snd, (2 * π) • η) (𝐞 ⟪ξ, z.fst⟫ • 𝓕 u (toLp 2 (ξ, η))) := by
    simp only [b, Function.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      sndL_apply, prod_inner_apply, toLp_snd, ← toLp_smul, Prod.smul_mk, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.coe_mul, map_smul, smul_smul, ofLp_fst, ofLp_snd, mul_comm]
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def,
    hint.integral_eq_integral_integral_toLp_symm]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  have hφ : Integrable fun ξ : E ↦ 𝐞 ⟪ξ, z.fst⟫ • 𝓕 u (toLp 2 (ξ, η)) := by
    simpa [inner_neg_right] using
      (Real.fourierIntegral_convergent_iff (μ := volume) (-z.fst)).2
        (SchwartzMap.withLpSliceLeftCLM ℂ η (𝓕 u)).integrable
  simp only [hsplit]
  rw [← SchwartzMap.integral_fourierChar_smul_fourier_toLp_fst,
    ← (a (z.snd, (2 * π) • η)).integral_comp_comm hφ]
  simp only [Circle.smul_def]
  exact integral_smul _ _

/-! ### Simple tensors -/

/-- On a simple tensor $`u (x, y) = \psi y \cdot f x`, a coefficient of the first factor acts on
{lean}`f`:
$`\operatorname{Op}(a \circ (\operatorname{fst} \times \operatorname{fst})) (f \otimes \psi) = \operatorname{Op}(a) f \otimes \psi`.
-/
theorem quantizeSchwartzValue_comp_prodMap_fstL_of_apply_eq_smul {a : E × E → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hmeas : AEStronglyMeasurable fun ξ ↦ a (z.fst, ξ)) {C m : ℝ}
    (hC : ∀ ξ, ‖a (z.fst, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) {u : 𝓢(WithLp 2 (E × D), V)}
    {f : 𝓢(E, V)} {ψ : D → ℂ} (hu : ∀ x y, u (toLp 2 (x, y)) = ψ y • f x) :
    quantizeSchwartzValue (a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)) u z =
      ψ z.snd • quantizeSchwartzValue a f z.fst := by
  have hslice : SchwartzMap.withLpSliceLeftCLM ℂ z.snd u = ψ z.snd • f := by
    ext x
    simp [hu]
  rw [quantizeSchwartzValue_comp_prodMap_fstL hmeas hC, hslice, quantizeSchwartzValue_smul_right]

/-- On a simple tensor $`u (x, y) = \psi x \cdot g y`, a coefficient of the second factor acts on
{lean}`g`:
$`\operatorname{Op}(a \circ (\operatorname{snd} \times \operatorname{snd})) (\psi \otimes g) = \psi \otimes \operatorname{Op}(a) g`.
-/
theorem quantizeSchwartzValue_comp_prodMap_sndL_of_apply_eq_smul {a : D × D → V →L[ℂ] W}
    {z : WithLp 2 (E × D)} (hmeas : AEStronglyMeasurable fun η ↦ a (z.snd, η)) {C m : ℝ}
    (hC : ∀ η, ‖a (z.snd, η)‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (m / 2)) {u : 𝓢(WithLp 2 (E × D), V)}
    {g : 𝓢(D, V)} {ψ : E → ℂ} (hu : ∀ x y, u (toLp 2 (x, y)) = ψ x • g y) :
    quantizeSchwartzValue (a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)) u z =
      ψ z.fst • quantizeSchwartzValue a g z.snd := by
  have hslice : SchwartzMap.withLpSliceRightCLM ℂ z.fst u = ψ z.fst • g := by
    ext y
    simp [hu]
  rw [quantizeSchwartzValue_comp_prodMap_sndL hmeas hC, hslice, quantizeSchwartzValue_smul_right]

/-! ### Coordinates on the product

A product chart reads the product of two manifolds modelled on $`E` and $`D` in one Euclidean space
$`E'`, such as $`\mathbb{R}^{n + n'}` for $`E = \mathbb{R}^n` and $`D = \mathbb{R}^{n'}`, through a
linear isometry $`e : E' \simeq \operatorname{WithLp}(2, E \times D)`. The coordinates of the two
factors are then the linear maps $`P_1 = \operatorname{fst} \circ e` and
$`P_2 = \operatorname{snd} \circ e`, and a coefficient of one factor, read in these coordinates, is
$`a(P_1 z, P_1 \zeta)`. Its quantization is again the action in that factor, with the other as a
parameter. -/

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- *A coefficient of the first factor, in product coordinates.* Let
{lean}`e : E' ≃ WithLp 2 (E × D)` be a linear isometry and $`P_1 = \operatorname{fst} \circ e`. For
a coefficient $`a(x, \xi)` on $`E \times E` with $`\xi \mapsto a(x, \xi)` measurable and of
polynomial growth at the point $`x = (e z)_1`,

$`\operatorname{Op}(a \circ (P_1 \times P_1)) u (z) = \operatorname{Op}(a) (v (\cdot, y)) (x)`,
where $`(x, y) = e(z)` and $`v = u \circ e^{-1}`.

So in the coordinates {lean}`e`, the quantization of the lifted coefficient is
$`\operatorname{Op}(a) \otimes 1`. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv
    (e : E' ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {a : E × E → V →L[ℂ] W} {z : E'}
    (hmeas : AEStronglyMeasurable fun ξ ↦ a ((e z).fst, ξ)) {C m : ℝ}
    (hC : ∀ ξ, ‖a ((e z).fst, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) (u : 𝓢(E', V)) :
    quantizeSchwartzValue (a ∘
        ((fstL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((fstL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u))
        (e z).fst := by
  set v := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u
  have hu : u = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv v := by
    ext z
    simp [v]
  rw [hu, ← quantizeSchwartzValue_comp_prodMap_fstL hmeas hC v,
    ← quantizeSchwartzValue_comp_prodMap_linearIsometryEquiv e]
  -- Both sides quantize `(z, ζ) ↦ a((e z)₁, (e ζ)₁)`, the first as `a ∘ (P₁ × P₁)` and the second
  -- as `(a ∘ (fst × fst)) ∘ (e × e)`.
  have ha : a ∘ ((fstL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
      ((fstL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap) =
      (a ∘ (fstL 2 ℝ E D).prodMap (fstL 2 ℝ E D)) ∘ Prod.map e e := by
    funext ⟨w, ζ⟩
    simp
  rw [ha]

/-- *A coefficient of the second factor, in product coordinates.* Let
{lean}`e : E' ≃ WithLp 2 (E × D)` be a linear isometry and $`P_2 = \operatorname{snd} \circ e`. For
a coefficient $`a(y, \eta)` on $`D \times D` with $`\eta \mapsto a(y, \eta)` measurable and of
polynomial growth at the point $`y = (e z)_2`,

$`\operatorname{Op}(a \circ (P_2 \times P_2)) u (z) = \operatorname{Op}(a) (v (x, \cdot)) (y)`,
where $`(x, y) = e(z)` and $`v = u \circ e^{-1}`.

So in the coordinates {lean}`e`, the quantization of the lifted coefficient is
$`1 \otimes \operatorname{Op}(a)`. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv
    (e : E' ≃ₗᵢ[ℝ] WithLp 2 (E × D)) {a : D × D → V →L[ℂ] W} {z : E'}
    (hmeas : AEStronglyMeasurable fun η ↦ a ((e z).snd, η)) {C m : ℝ}
    (hC : ∀ η, ‖a ((e z).snd, η)‖ ≤ C * (1 + ‖η‖ ^ 2) ^ (m / 2)) (u : 𝓢(E', V)) :
    quantizeSchwartzValue (a ∘
        ((sndL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((sndL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue a (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u))
        (e z).snd := by
  set v := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u
  have hu : u = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.toContinuousLinearEquiv v := by
    ext z
    simp [v]
  rw [hu, ← quantizeSchwartzValue_comp_prodMap_sndL hmeas hC v,
    ← quantizeSchwartzValue_comp_prodMap_linearIsometryEquiv e]
  -- Both sides quantize `(z, ζ) ↦ a((e z)₂, (e ζ)₂)`, the first as `a ∘ (P₂ × P₂)` and the second
  -- as `(a ∘ (snd × snd)) ∘ (e × e)`.
  have ha : a ∘ ((sndL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
      ((sndL 2 ℝ E D).comp e.toContinuousLinearEquiv.toContinuousLinearMap) =
      (a ∘ (sndL 2 ℝ E D).prodMap (sndL 2 ℝ E D)) ∘ Prod.map e e := by
    funext ⟨w, ζ⟩
    simp
  rw [ha]

/-! ### Lifts of a symbol in product coordinates -/

namespace Symbol

variable {N n n' : ℕ} {m : ℝ}
  (e : CoordinateSpace N ≃ₗᵢ[ℝ] WithLp 2 (CoordinateSpace n × CoordinateSpace n'))

/-- {name}`TauCeti.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv` for a symbol:
in the coordinates {lean}`e`, the uncut lift of {lean}`a` along the first coordinate acts on
{lean}`u` by $`\operatorname{Op}(a)` on the slice of {lean}`u` at the second coordinate. -/
theorem quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv (a : Symbol n V W m)
    (u : 𝓢(CoordinateSpace N, V)) (z : CoordinateSpace N) :
    quantizeSchwartzValue (a.coefficient ∘
        ((fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((fstL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue a.coefficient (SchwartzMap.withLpSliceLeftCLM ℂ (e z).snd
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u))
        (e z).fst := by
  obtain ⟨C, -, hC⟩ := a.exists_bound_coefficient_slice (e z).fst
  exact TauCeti.quantizeSchwartzValue_comp_prodMap_fstL_comp_linearIsometryEquiv e
    (a.continuous_coefficient_slice _).aestronglyMeasurable hC u

/-- {name}`TauCeti.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv` for a symbol:
in the coordinates {lean}`e`, the uncut lift of {lean}`b` along the second coordinate acts on
{lean}`u` by $`\operatorname{Op}(b)` on the slice of {lean}`u` at the first coordinate. -/
theorem quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv (b : Symbol n' V W m)
    (u : 𝓢(CoordinateSpace N, V)) (z : CoordinateSpace N) :
    quantizeSchwartzValue (b.coefficient ∘
        ((sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap).prodMap
          ((sndL 2 ℝ _ _).comp e.toContinuousLinearEquiv.toContinuousLinearMap)) u z =
      quantizeSchwartzValue b.coefficient (SchwartzMap.withLpSliceRightCLM ℂ (e z).fst
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm.toContinuousLinearEquiv u))
        (e z).snd := by
  obtain ⟨C, -, hC⟩ := b.exists_bound_coefficient_slice (e z).snd
  exact TauCeti.quantizeSchwartzValue_comp_prodMap_sndL_comp_linearIsometryEquiv e
    (b.continuous_coefficient_slice _).aestronglyMeasurable hC u

end Symbol

end TauCeti
