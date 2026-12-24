/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.HilbertLowerBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev estimates of even order bound products of two Riesz transforms

Let $`X` be a complex Banach space, $`1 \le p < \infty`, and let $`(b_i)` be an orthonormal basis of
the finite-dimensional real inner product space $`V`, with $`d` elements. Suppose that every
coordinate derivative of even order $`k = 2\mathcal{l} + 2` is controlled by the Bessel-potential
norm on Schwartz functions:

$`\|\partial_{b J_0} \cdots \partial_{b J_{k-1}} \varphi\|_p \le A \|\varphi\|_{H^{k,p}}` for every
$`\varphi \in \mathcal{S}(V, X)` and $`J : \operatorname{Fin}(k) \to \iota`,

as it is when the $`W^{k,p}` norm, a sum of $`L^p` norms of coordinate derivatives, is bounded by
$`A` times the $`H^{k,p}` norm. Then for all $`i, j` the product $`R_{b i} R_{b j}` of two Riesz
transforms is a Fourier multiplier on $`L^p(V; X)` with bound $`d^{\mathcal{l}} A / (2\pi)^k`
({forward}`TauCeti.fourierMultiplierBound_rieszSymbol_mul_rieszSymbol_of_eLpNorm_iteratedLineDerivOp_le`).
In particular the square $`R_{b i}^2` of a coordinate Riesz transform is bounded. For $`k = 2` the
constant is $`A / (2\pi)^2`; with the bracket $`(1 + 4\pi^2 \|\xi\|^2)^{1 / 2}` in place of
$`\langle\xi\rangle = (1 + \|\xi\|^2)^{1 / 2}` it would be $`d^{\mathcal{l}} A`.

The operator is $`\partial_{b i} \partial_{b j} \Delta^{\ell} J^{-k}`, where $`J^s` is the Bessel
potential. Expanding $`\Delta^{\ell} = (\sum_m \partial_{b m}^2)^{\ell}` writes it as a sum of
$`d^{\mathcal{l}}` coordinate derivatives of order $`k` composed with $`J^{-k}`, each of which is a
product of regularized Riesz multipliers with bound $`A / (2\pi)^k`
({name}`TauCeti.fourierMultiplierBound_prod_regularizedRieszSymbol_of_eLpNorm_iteratedLineDerivOp_le`).
High-frequency dilation ({name}`TauCeti.FourierMultiplierBound.of_ae_tendsto_natCast_add_one_smul`)
replaces the regularized symbols by the homogeneous ones, and the homogeneous symbol
$`R_{b i} R_{b j} (\sum_m R_{b m}^2)^{\mathcal{l}}` is $`(-1)^{\mathcal{l}} R_{b i} R_{b j}`,
because the squares of the coordinate Riesz symbols sum to $`-1`
({name}`TauCeti.sum_rieszSymbol_mul_rieszSymbol`).

For odd orders the same estimate bounds the line Hilbert transform
({name}`TauCeti.fourierMultiplierNorm_hilbert_le_of_eLpNorm_iteratedLineDerivOp_le`). For even
orders it bounds only the second-order Riesz transforms, and in dimension at least two the
boundedness of $`R_{b i}^2` on $`L^p(V; X)` already forces $`X` to be a UMD space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, §5.6, pp. 452–457 (necessity of the UMD property for the equivalence of
  Sobolev and Bessel-potential norms).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume III,
  Springer, 2023, Corollary 13.3.8 (boundedness of the squared Riesz transform implies UMD).
-/

public section

noncomputable section

open Filter MeasureTheory LineDeriv SchwartzMap
open scoped ENNReal NNReal SchwartzMap Topology

namespace TauCeti

variable {ι : Type*}

/-- The coordinate sequence
$`(i, J_0, \ldots, J_{\mathcal{l}-1}, j, J_0, \ldots, J_{\mathcal{l}-1})` of length
$`2\mathcal{l} + 2`: the derivative $`\partial_{b i} \partial_{b j} \prod_t \partial_{b J_t}^2`
along it is one term of $`\partial_{b i} \partial_{b j} \Delta^{\ell}`. -/
private def coordSeq (i j : ι) {ℓ : ℕ} (J : Fin ℓ → ι) : Fin (2 * ℓ + 2) → ι :=
  Fin.append (Fin.cons i J) (Fin.cons j J) ∘ Fin.cast (by omega)

private theorem prod_comp_coordSeq {M : Type*} [CommMonoid M] (f : ι → M) (i j : ι) {ℓ : ℕ}
    (J : Fin ℓ → ι) :
    ∏ s, f (coordSeq i j J s) = f i * f j * ∏ t, f (J t) ^ 2 := by
  simp only [coordSeq, Function.comp_apply]
  rw [Fin.prod_congr' (fun s ↦ f (Fin.append (Fin.cons i J) (Fin.cons j J) s)), Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    sq, Finset.prod_mul_distrib]
  ac_rfl

/-- Summing the products along all coordinate sequences of
$`\partial_{b i} \partial_{b j} \Delta^{\ell}` expands $`f(i) f(j) (\sum_m f(m)^2)^{\ell}`. -/
private theorem sum_prod_comp_coordSeq [Fintype ι] {R : Type*} [CommSemiring R] (f : ι → R)
    (i j : ι) (ℓ : ℕ) :
    ∑ J : Fin ℓ → ι, ∏ s, f (coordSeq i j J s) = f i * f j * (∑ m, f m ^ 2) ^ ℓ := by
  classical
  simp only [prod_comp_coordSeq, ← Finset.mul_sum, Finset.sum_pow', Fintype.piFinset_univ]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Since the squares of the coordinate Riesz symbols sum to $`-1` off the origin, the homogeneous
symbol $`R_{b i} R_{b j} (\sum_m R_{b m}^2)^{\mathcal{l}}` is $`(-1)^{\mathcal{l}} R_{b i} R_{b j}`;
at the origin both sides vanish. -/
private theorem rieszSymbol_mul_rieszSymbol_mul_sum_sq_pow [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (i j : ι) (ℓ : ℕ) (ξ : V) :
    rieszSymbol (b i) ξ * rieszSymbol (b j) ξ * (∑ m, rieszSymbol (b m) ξ ^ 2) ^ ℓ =
      (-1) ^ ℓ * (rieszSymbol (b i) ξ * rieszSymbol (b j) ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · simp only [sq, sum_rieszSymbol_mul_rieszSymbol b hξ]
    ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Even-order Sobolev estimates bound products of two Riesz transforms.* Let $`1 \le p < \infty`,
let {lean}`b` be an orthonormal basis of {lean}`V` indexed by {lean}`ι`, and let
$`\mathcal{l} \in \mathbb{N}`. If every coordinate derivative of order $`2\mathcal{l} + 2` satisfies
$`\|\partial_{b J_0} \cdots \partial_{b J_{2\ell+1}} \varphi\|_p \le A \|\varphi\|_{H^{2\ell+2,p}}`
for every Schwartz function $`\varphi : V \to X`, then for all $`i, j` the product
$`R_{b i} R_{b j}` of Riesz transforms is a Fourier multiplier on $`L^p(V; X)` with bound
$`(\operatorname{card} \iota)^{\mathcal{l}} A / (2\pi)^{2\mathcal{l} + 2}`. Such an estimate holds
whenever the $`W^{2\mathcal{l}+2,p}` norm, a sum of $`L^p` norms of coordinate derivatives, is
bounded by {lean}`A` times the $`H^{2\mathcal{l}+2,p}` norm on Schwartz functions. -/
theorem fourierMultiplierBound_rieszSymbol_mul_rieszSymbol_of_eLpNorm_iteratedLineDerivOp_le
    [Fintype ι] (hp : p ≠ ∞) (b : OrthonormalBasis ι ℝ V) (i j : ι) (ℓ : ℕ) {A : ℝ≥0}
    (h : ∀ (J : Fin (2 * ℓ + 2) → ι) (φ : 𝓢(V, X)),
      eLpNorm ((∂^{b ∘ J} φ : 𝓢(V, X)) : V → X) p volume ≤
        A * ‖toBesselPotentialSpaceCLM ((2 * ℓ + 2 : ℕ) : ℝ) p φ‖ₑ) :
    FourierMultiplierBound p
      (fun ξ : V ↦ (rieszSymbol (b i) ξ * rieszSymbol (b j) ξ) • ContinuousLinearMap.id ℂ X)
      (Fintype.card ι ^ ℓ * A / (2 * NNReal.pi) ^ (2 * ℓ + 2)) := by
  classical
  set R : ι → V → ℂ := fun m ↦ NNReal.regularizedRieszSymbol 1 (b m)
  -- The regularized symbol of `∂_{b i} ∂_{b j} Δ^ℓ J^{-(2ℓ+2)}`, up to `(-2π) ^ (2ℓ + 2)`.
  have hreg : FourierMultiplierBound p
      (fun ξ : V ↦ (R i ξ * R j ξ * (∑ m, R m ξ ^ 2) ^ ℓ) • ContinuousLinearMap.id ℂ X)
      (Fintype.card ι ^ ℓ * A / (2 * NNReal.pi) ^ (2 * ℓ + 2)) := by
    have hsum := fourierMultiplierBound_finsetSum (s := Finset.univ) Fact.out
      fun J _ ↦ fourierMultiplierBound_prod_regularizedRieszSymbol_of_eLpNorm_iteratedLineDerivOp_le
        hp (b ∘ coordSeq i j J) (h (coordSeq i j J))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← Finset.sum_smul, Function.comp_apply] at hsum
    rw [mul_div_assoc]
    refine hsum.congr (.of_forall fun ξ ↦ ?_)
    have hexp := sum_prod_comp_coordSeq (fun m ↦ R m ξ) i j ℓ
    simp only [R] at hexp ⊢
    rw [hexp]
  have hR (m : ι) : Measurable (R m) := NNReal.measurable_regularizedRieszSymbol 1 (b m)
  -- High-frequency dilation replaces the regularized symbols by the homogeneous ones.
  have hhom : FourierMultiplierBound p (fun ξ : V ↦ (rieszSymbol (b i) ξ * rieszSymbol (b j) ξ *
      (∑ m, rieszSymbol (b m) ξ ^ 2) ^ ℓ) • ContinuousLinearMap.id ℂ X)
      (Fintype.card ι ^ ℓ * A / (2 * NNReal.pi) ^ (2 * ℓ + 2)) :=
    hreg.of_ae_tendsto_natCast_add_one_smul (zero_lt_one.trans_le Fact.out).ne'
      ((((hR i).mul (hR j)).mul ((Finset.measurable_sum _ fun m _ ↦
        (hR m).pow_const 2).pow_const ℓ)).aestronglyMeasurable.smul aestronglyMeasurable_const)
      (.of_forall fun ξ x ↦ by
        have hlim (m : ι) := NNReal.tendsto_regularizedRieszSymbol_natCast_smul 1 (b m) ξ
        simpa only [R, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] using
          (((hlim i).mul (hlim j)).mul ((tendsto_finsetSum Finset.univ fun m _ ↦
            (hlim m).pow 2).pow ℓ)).smul_const x)
  have hc : ‖((-1 : ℂ) ^ ℓ)‖₊ = 1 := by simp
  have h' := hhom.smul ((-1 : ℂ) ^ ℓ)
  rw [hc, one_mul] at h'
  refine h'.congr (.of_forall fun ξ ↦ ?_)
  simp only [Pi.smul_apply, smul_smul, rieszSymbol_mul_rieszSymbol_mul_sum_sq_pow, ← mul_assoc,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end TauCeti
