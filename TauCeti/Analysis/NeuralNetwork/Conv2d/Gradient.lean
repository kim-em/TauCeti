/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Conv2d.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Add
import scripts.DocRoles

set_option doc.verso true

/-!
# The gradients of a convolution layer

A convolution layer with bias sends a kernel $`W`, a bias $`\beta : \operatorname{Fin}(O) \to \Bbbk`
and an image $`x` to the array $`\operatorname{conv2d}(s, p, W, x) + \beta`, the bias added at every
position of output channel $`o`. Training by gradient descent needs the derivative of a loss through
this layer: after pairing the output with a cotangent $`g` (the gradient of the loss with respect to
the output), the derivative is a sum of three gradients, one each for the kernel, the bias and the
input. This file computes them for every stride, padding, kernel size, image size and output size.

* The kernel gradient {forward}`TauCeti.kernelGrad` applied to $`s`, $`p`, $`x` and $`g` is the
  cross-correlation of the zero-extended input with the cotangent, read along the stride-$`s` grid.
* The bias gradient of output channel $`o` is the spatial sum of $`g(o)`.
* The input gradient is the transposed convolution {name}`TauCeti.convTranspose2d` applied to $`s`,
  $`p`, $`W` and $`g`.

The arrays carry the sup norm of Mathlib's function types; the layer is a bounded bilinear map
of the kernel and the image, which gives its Fréchet derivative.

## Main definitions

* {forward}`TauCeti.kernelGrad` applied to $`s`, $`p`, $`x` and $`g`: the kernel gradient,
  $`(o, c, a, b) \mapsto \sum_{i, j} g(o, i, j) \cdot \operatorname{padRead}(x, c, s i + a - p, s j + b - p)`.

## Main results

* {forward}`TauCeti.norm_padRead_le`: the zero-extended read of an image is bounded by its sup norm.
* {forward}`TauCeti.isBoundedBilinearMap_conv2d`:
  $`(W, x) \mapsto \operatorname{conv2d}(s, p, W, x)` is a bounded bilinear map.
* {forward}`TauCeti.sum_conv2d_mul_eq_sum_mul_kernelGrad`:
  $`\langle\operatorname{conv2d}(s, p, V, x), g\rangle = \langle V, \operatorname{kernelGrad}(s, p, x, g)\rangle`,
  the adjoint of the layer as a function of its kernel.
* {forward}`TauCeti.fderiv_conv2dLayer`:
  $`(W, \beta, x) \mapsto \langle \operatorname{conv2d}(s, p, W, x) + \beta, g\rangle` is
  differentiable, and its derivative in the direction $`(V, \beta', \xi)` is
  $`\langle V, \operatorname{kernelGrad}(s, p, x, g)\rangle + \sum_{o} \beta'(o) \cdot \sum_{i, j} g(o, i, j) + \langle \xi, \operatorname{convTranspose2d}(s, p, W, g)\rangle`.

## References

* I. Goodfellow, Y. Bengio and A. Courville, _Deep Learning_, MIT Press, 2016, §9.5,
  Eqs. (9.11) and (9.13): the kernel and input gradients of an unpadded strided layer.

## Prior formalizations

* B. Koonce, _Verified Deep Learning with Lean 4_ (repository brettkoonce/lean4-mlir), proves for
  the same-padded stride-one layer on {name}`Fin` arrays the kernel gradient as a spatial sum of
  padded input times cotangent
  ([LeanMlir/Proofs/Architectures/ConvGrad.lean](https://github.com/brettkoonce/lean4-mlir/blob/HEAD/LeanMlir/Proofs/Architectures/ConvGrad.lean),
  its lemma expressing the convolution weight gradient as a dot product) and the bias gradient as a
  spatial sum (its lemma expressing the convolution bias gradient as a sum), and the kernel
  gradients of the stride-2 and stride-4 layers by decimation
  ([LeanMlir/Proofs/Architectures/StridedConv.lean](https://github.com/brettkoonce/lean4-mlir/blob/HEAD/LeanMlir/Proofs/Architectures/StridedConv.lean)).
* TorchLean (repository lean-dojo/TorchLean, the file Conv.lean of that repository) proves the
  kernel pairing identity (its lemma relating the inner product with the convolution to the inner
  product with the backward weight map) for its convolution at the output size given by the size
  formula, and in its lemma on the convolution product backward map that its backward map is the
  adjoint of the joint derivative in kernel, bias and input.
-/

public section

open Finset

namespace TauCeti

variable {O C kh kw h w oh ow : ℕ}

/-! ### The kernel gradient -/

section KernelGrad

variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- The kernel gradient of the convolution layer with stride {lean}`s` and padding {lean}`p` at the
image {lean}`x` for the cotangent {lean}`g`: the cross-correlation of the zero-extended input with
{lean}`g`,
$`(o, c, a, b) \mapsto \sum_{i, j} g(o, i, j) \cdot \operatorname{padRead}(x, c, s i + a - p, s j + b - p)`.
-/
def kernelGrad (s p : ℕ) (x : Fin C → Fin h → Fin w → R) (g : Fin O → Fin oh → Fin ow → R) :
    Fin O → Fin C → Fin kh → Fin kw → R :=
  fun o c a b => ∑ i, ∑ j, g o i j * padRead x c ((s : ℤ) * i + a - p) ((s : ℤ) * j + b - p)

theorem kernelGrad_apply (s p : ℕ) (x : Fin C → Fin h → Fin w → R)
    (g : Fin O → Fin oh → Fin ow → R) (o : Fin O) (c : Fin C) (a : Fin kh) (b : Fin kw) :
    kernelGrad s p x g o c a b =
      ∑ i, ∑ j, g o i j * padRead x c ((s : ℤ) * i + a - p) ((s : ℤ) * j + b - p) :=
  (rfl)

variable (s p : ℕ)

/-- The kernel gradient is additive in the image. -/
@[simp]
theorem kernelGrad_add_left (x x' : Fin C → Fin h → Fin w → R)
    (g : Fin O → Fin oh → Fin ow → R) :
    (kernelGrad s p (x + x') g : Fin O → Fin C → Fin kh → Fin kw → R) =
      kernelGrad s p x g + kernelGrad s p x' g := by
  ext o c a b
  simp only [kernelGrad_apply, padRead_add, Pi.add_apply, mul_add, sum_add_distrib]

/-- The kernel gradient is additive in the cotangent. -/
@[simp]
theorem kernelGrad_add_right (x : Fin C → Fin h → Fin w → R)
    (g g' : Fin O → Fin oh → Fin ow → R) :
    (kernelGrad s p x (g + g') : Fin O → Fin C → Fin kh → Fin kw → R) =
      kernelGrad s p x g + kernelGrad s p x g' := by
  ext o c a b
  simp only [kernelGrad_apply, Pi.add_apply, add_mul, sum_add_distrib]

/-- The kernel gradient at the zero image is zero. -/
@[simp]
theorem kernelGrad_zero_left (g : Fin O → Fin oh → Fin ow → R) :
    (kernelGrad s p (0 : Fin C → Fin h → Fin w → R) g : Fin O → Fin C → Fin kh → Fin kw → R) =
      0 := by
  ext o c a b
  simp [kernelGrad_apply]

/-- The kernel gradient for the zero cotangent is zero. -/
@[simp]
theorem kernelGrad_zero_right (x : Fin C → Fin h → Fin w → R) :
    (kernelGrad s p x (0 : Fin O → Fin oh → Fin ow → R) : Fin O → Fin C → Fin kh → Fin kw → R) =
      0 := by
  ext o c a b
  simp [kernelGrad_apply]

/-- The kernel gradient commutes with scalar multiplication of the image. -/
@[simp]
theorem kernelGrad_smul_left {M : Type*} [DistribSMul M R] [SMulCommClass M R R] (r : M)
    (x : Fin C → Fin h → Fin w → R) (g : Fin O → Fin oh → Fin ow → R) :
    (kernelGrad s p (r • x) g : Fin O → Fin C → Fin kh → Fin kw → R) =
      r • kernelGrad s p x g := by
  ext o c a b
  simp only [kernelGrad_apply, padRead_smul, Pi.smul_apply, mul_smul_comm, smul_sum]

/-- The kernel gradient commutes with scalar multiplication of the cotangent. -/
@[simp]
theorem kernelGrad_smul_right {M : Type*} [DistribSMul M R] [IsScalarTower M R R] (r : M)
    (x : Fin C → Fin h → Fin w → R) (g : Fin O → Fin oh → Fin ow → R) :
    (kernelGrad s p x (r • g) : Fin O → Fin C → Fin kh → Fin kw → R) =
      r • kernelGrad s p x g := by
  ext o c a b
  simp only [kernelGrad_apply, Pi.smul_apply, smul_mul_assoc, smul_sum]

end KernelGrad

/-- *The kernel gradient is the adjoint of the layer in its kernel.* For every stride, padding,
kernel {lean}`V`, image {lean}`x` and cotangent {lean}`g`,
$`\langle\operatorname{conv2d}(s, p, V, x), g\rangle = \langle V, \operatorname{kernelGrad}(s, p, x, g)\rangle`
for the pairings that sum the products of entries. -/
theorem sum_conv2d_mul_eq_sum_mul_kernelGrad {R : Type*} [NonUnitalCommSemiring R] (s p : ℕ)
    (V : Fin O → Fin C → Fin kh → Fin kw → R) (x : Fin C → Fin h → Fin w → R)
    (g : Fin O → Fin oh → Fin ow → R) :
    ∑ o, ∑ i, ∑ j, conv2d s p V x o i j * g o i j =
      ∑ o, ∑ c, ∑ a, ∑ b, V o c a b * kernelGrad s p x g o c a b := by
  simp only [conv2d_apply, kernelGrad_apply, sum_mul, mul_sum, mul_assoc, mul_comm (g _ _ _)]
  refine sum_congr rfl fun o _ => ?_
  simp_rw [sum_comm (s := (univ : Finset (Fin oh))), sum_comm (s := (univ : Finset (Fin ow)))]

/-! ### The derivative of the layer -/

/-- The zero-extended read of an image is bounded by the sup norm of the image. -/
theorem norm_padRead_le {E : Type*} [SeminormedAddGroup E] (x : Fin C → Fin h → Fin w → E)
    (c : Fin C) (m n : ℤ) : ‖padRead x c m n‖ ≤ ‖x‖ := by
  by_cases hmn : (0 ≤ m ∧ m < h) ∧ (0 ≤ n ∧ n < w)
  · obtain ⟨⟨hm₀, hm⟩, hn₀, hn⟩ := hmn
    lift m to ℕ using hm₀
    lift n to ℕ using hn₀
    have := padRead_coe x c ⟨m, by omega⟩ ⟨n, by omega⟩
    rw [Fin.val_mk, Fin.val_mk] at this
    rw [this]
    exact (norm_le_pi_norm _ _).trans <| (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)
  · rw [padRead_eq_zero x c hmn, norm_zero]
    exact norm_nonneg x

/-- The convolution layer is a bounded bilinear map of the kernel and the image, for the sup
norms on arrays. -/
theorem isBoundedBilinearMap_conv2d {𝕜 : Type*} [SeminormedCommRing 𝕜] (s p : ℕ) :
    IsBoundedBilinearMap 𝕜 fun θ : (Fin O → Fin C → Fin kh → Fin kw → 𝕜) ×
        (Fin C → Fin h → Fin w → 𝕜) => (conv2d s p θ.1 θ.2 : Fin O → Fin oh → Fin ow → 𝕜) where
  add_left W V x := conv2d_add_left s p W V x
  smul_left r W x := conv2d_smul_left s p W r x
  add_right W x x' := conv2d_add_right s p W x x'
  smul_right r W x := conv2d_smul_right s p W r x
  bound := by
    refine ⟨C * kh * kw + 1, by positivity, fun W x => ?_⟩
    have hW : ∀ o c a b, ‖W o c a b‖ ≤ ‖W‖ := fun o c a b =>
      (norm_le_pi_norm _ b).trans <| (norm_le_pi_norm _ a).trans <|
        (norm_le_pi_norm _ c).trans (norm_le_pi_norm _ o)
    -- Each entry of the output is a sum of `C * kh * kw` products, each bounded by `‖W‖ * ‖x‖`.
    have hentry : ∀ o (i : Fin oh) (j : Fin ow),
        ‖conv2d s p W x o i j‖ ≤ (C * kh * kw + 1) * ‖W‖ * ‖x‖ := by
      intro o i j
      calc ‖conv2d s p W x o i j‖
          ≤ ∑ _c : Fin C, ∑ _a : Fin kh, ∑ _b : Fin kw, ‖W‖ * ‖x‖ := by
            rw [conv2d_apply]
            refine (norm_sum_le _ _).trans <| sum_le_sum fun c _ => (norm_sum_le _ _).trans <|
              sum_le_sum fun a _ => (norm_sum_le _ _).trans <| sum_le_sum fun b _ => ?_
            exact (norm_mul_le _ _).trans <|
              mul_le_mul (hW o c a b) (norm_padRead_le x c _ _) (norm_nonneg _) (norm_nonneg _)
        _ ≤ (C * kh * kw + 1) * ‖W‖ * ‖x‖ := by
            have := mul_nonneg (norm_nonneg W) (norm_nonneg x)
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            nlinarith
    have h0 : 0 ≤ (C * kh * kw + 1 : ℝ) * ‖W‖ * ‖x‖ := by positivity
    exact (pi_norm_le_iff_of_nonneg h0).2 fun o => (pi_norm_le_iff_of_nonneg h0).2 fun i =>
      (pi_norm_le_iff_of_nonneg h0).2 fun j => hentry o i j

section Deriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- *The gradients of a convolution layer.* Pair the output
$`\operatorname{conv2d}(s, p, W, x) + \beta` of the layer with bias, the bias $`\beta o` added at
every position of output channel $`o`, with a cotangent {lean}`g`. The result is differentiable in
the kernel, the bias and the image at every point $`(W, \beta, x)`, and its derivative in the
direction $`(V, \beta', \xi)` is
$`\langle V, \operatorname{kernelGrad}(s, p, x, g)\rangle + \sum_{o} \beta'(o) \cdot \sum_{i, j} g(o, i, j) + \langle \xi, \operatorname{convTranspose2d}(s, p, W, g)\rangle`:
the kernel gradient is {lean}`kernelGrad s p x g`, the bias gradient is the spatial sum of
{lean}`g`, and the input gradient is the transposed convolution of {lean}`g`. -/
theorem fderiv_conv2dLayer (s p : ℕ) (g : Fin O → Fin oh → Fin ow → 𝕜)
    (W : Fin O → Fin C → Fin kh → Fin kw → 𝕜) (β : Fin O → 𝕜)
    (x : Fin C → Fin h → Fin w → 𝕜) :
    DifferentiableAt 𝕜
        (fun θ : (Fin O → Fin C → Fin kh → Fin kw → 𝕜) × (Fin O → 𝕜) ×
            (Fin C → Fin h → Fin w → 𝕜) =>
          ∑ o, ∑ i, ∑ j, g o i j * (conv2d s p θ.1 θ.2.2 o i j + θ.2.1 o)) (W, β, x) ∧
      ∀ (V : Fin O → Fin C → Fin kh → Fin kw → 𝕜) (β' : Fin O → 𝕜)
        (ξ : Fin C → Fin h → Fin w → 𝕜),
        fderiv 𝕜
            (fun θ : (Fin O → Fin C → Fin kh → Fin kw → 𝕜) × (Fin O → 𝕜) ×
                (Fin C → Fin h → Fin w → 𝕜) =>
              ∑ o, ∑ i, ∑ j, g o i j * (conv2d s p θ.1 θ.2.2 o i j + θ.2.1 o))
            (W, β, x) (V, β', ξ) =
          (∑ o, ∑ c, ∑ a, ∑ b, V o c a b * kernelGrad s p x g o c a b) +
            (∑ o, β' o * ∑ i, ∑ j, g o i j) +
            ∑ c, ∑ u, ∑ v, ξ c u v * convTranspose2d s p W g c u v := by
  -- The function is the pairing `Λ` with `g`, applied to the bilinear part `conv2d s p θ.1 θ.2.2`
  -- plus the broadcast `ι θ.2.1` of the bias; both `Λ` and `ι` are continuous linear maps.
  let Λ : (Fin O → Fin oh → Fin ow → 𝕜) →L[𝕜] 𝕜 :=
    { toFun y := ∑ o, ∑ i, ∑ j, g o i j * y o i j
      map_add' y y' := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' r y := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum,
        mul_left_comm r]
      cont := by fun_prop }
  let ι : (Fin O → 𝕜) →L[𝕜] (Fin O → Fin oh → Fin ow → 𝕜) :=
    { toFun β o _ _ := β o
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := by fun_prop }
  have hB := isBoundedBilinearMap_conv2d (𝕜 := 𝕜) (O := O) (C := C) (kh := kh) (kw := kw)
    (h := h) (w := w) (oh := oh) (ow := ow) s p
  -- `π` keeps the kernel and the image, `πβ` the bias.
  let π := (ContinuousLinearMap.fst 𝕜 (Fin O → Fin C → Fin kh → Fin kw → 𝕜)
      ((Fin O → 𝕜) × (Fin C → Fin h → Fin w → 𝕜))).prod
    ((ContinuousLinearMap.snd 𝕜 (Fin O → 𝕜) (Fin C → Fin h → Fin w → 𝕜)).comp
      (ContinuousLinearMap.snd 𝕜 _ _))
  let πβ := (ContinuousLinearMap.fst 𝕜 (Fin O → 𝕜) (Fin C → Fin h → Fin w → 𝕜)).comp
      (ContinuousLinearMap.snd 𝕜 (Fin O → Fin C → Fin kh → Fin kw → 𝕜) _)
  have hF := HasFDerivAt.add ((hB.hasFDerivAt (W, x)).comp (W, β, x) π.hasFDerivAt)
    (ι.comp πβ).hasFDerivAt
  have hΦ : HasFDerivAt (fun θ : (Fin O → Fin C → Fin kh → Fin kw → 𝕜) × (Fin O → 𝕜) ×
      (Fin C → Fin h → Fin w → 𝕜) =>
        ∑ o, ∑ i, ∑ j, g o i j * (conv2d s p θ.1 θ.2.2 o i j + θ.2.1 o))
      (Λ.comp (hB.deriv (W, x) ∘L π + ι ∘L πβ)) (W, β, x) := by
    refine (Λ.hasFDerivAt.comp (W, β, x) hF).congr_of_eventuallyEq (.of_forall fun θ => ?_)
    simp [Λ, ι, π, πβ]
  refine ⟨hΦ.differentiableAt, fun V β' ξ => ?_⟩
  rw [hΦ.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, IsBoundedBilinearMap.deriv_apply, Λ, ι, π,
    πβ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.add_apply, mul_add, sum_add_distrib]
  rw [← conv2d_adjoint, ← sum_conv2d_mul_eq_sum_mul_kernelGrad]
  simp only [mul_comm (g _ _ _), mul_sum]
  ring

end Deriv

end TauCeti
