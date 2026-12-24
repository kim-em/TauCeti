/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.SpecialFunctions.Laguerre.HilbertBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Multi-index Laguerre bases

For a finite index type $`\iota` and parameters $`\alpha_i > -1`, the products of normalized
Laguerre polynomials
$`x \mapsto \prod_i L_{k_i}^{(\alpha_i)}(x_i) / \sqrt{\Gamma(k_i + \alpha_i + 1) / k_i!}`, indexed
by $`k : \iota \to \mathbb{N}`, form a Hilbert basis of $`L^2` for the product
$`\prod_i \operatorname{laguerreMeasure}(\alpha(i))`, that is, for the measure
$`\prod_i x_i^{\alpha_i} e^{-x_i} \, dx_i` on the open orthant. The parameter may vary with the
coordinate; a single parameter $`\alpha` is the case of the constant family
{forward_lean}`fun _ => α`. Multiplying each factor by the square root of the Laguerre weight gives
the multi-index Laguerre functions, a Hilbert basis of $`L^2` for the product of Lebesgue measures
on $`(0, \infty)`.

Both bases are {name}`TauCeti.piHilbertBasis` applied to the one-variable bases of
{name}`Polynomial.exists_hilbertBasis_laguerreMeasure` and
{name}`Polynomial.exists_hilbertBasis_laguerreFunction`. The coordinatewise a.e. identifications
transfer to the product measure by {name}`TauCeti.coeFn_piHilbertBasis_of_ae_eq`, which rests on
{name}`MeasureTheory.Measure.ae_eq_pi`.

## Main statements

* {forward}`Polynomial.exists_hilbertBasis_pi_laguerreMeasure`: the multi-index Laguerre basis of
  $`L^2\left(\prod_i \operatorname{laguerreMeasure}(\alpha(i))\right)`, with its pin.
* {forward}`Polynomial.exists_hilbertBasis_pi_laguerreFunction`: the multi-index Laguerre-function
  basis of $`L^2\left(\prod_i \operatorname{volume}|_{(0, \infty)}\right)`, with its pin.

## References

* DLMF, _NIST Digital Library of Mathematical Functions_, {url}`https://dlmf.nist.gov`,
  Table 18.3.1 (the Laguerre weight and squared norms).
* S. Thangavelu, _Lectures on Hermite and Laguerre Expansions_, Princeton Mathematical Notes 42.
-/

public section

open MeasureTheory Set Real TauCeti

namespace Polynomial

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {α : ι → ℝ}

/-- For a finite index type {lean}`ι` and parameters $`-1 < \alpha i`, the products over
$`i : \iota` of the normalized Laguerre polynomials
$`L_{k_i}^{(\alpha_i)}(x_i) / \sqrt{\Gamma(k_i + \alpha_i + 1) / k_i!}` form a Hilbert basis of
$`L^2` for the product of the Laguerre measures $`\operatorname{laguerreMeasure}(\alpha(i))`,
indexed by the multi-indices $`k : \iota \to \mathbb{N}`. -/
theorem exists_hilbertBasis_pi_laguerreMeasure (hα : ∀ i, -1 < α i) :
    ∃ b : HilbertBasis (ι → ℕ) 𝕜 (Lp 𝕜 2 (Measure.pi fun i => laguerreMeasure (α i))),
      ∀ k : ι → ℕ, ⇑(b k) =ᵐ[Measure.pi fun i => laguerreMeasure (α i)] fun x =>
        ∏ i, algebraMap ℝ 𝕜 ((laguerre (α i) (k i)).eval (x i) /
          sqrt (Gamma (k i + α i + 1) / (k i).factorial)) := by
  choose b hb using fun i => exists_hilbertBasis_laguerreMeasure (𝕜 := 𝕜) (hα i)
  exact ⟨piHilbertBasis b, fun k => coeFn_piHilbertBasis_of_ae_eq b fun i => hb i (k i)⟩

/-- For a finite index type {lean}`ι` and parameters $`-1 < \alpha i`, the products over
$`i : \iota` of the normalized Laguerre functions
$`L_{k_i}^{(\alpha_i)}(x_i) \sqrt{x_i^{\alpha_i} e^{-x_i}} / \sqrt{\Gamma(k_i + \alpha_i + 1) / k_i!}`
form a Hilbert basis of $`L^2` for the product of Lebesgue measures on $`(0, \infty)`, indexed by
the multi-indices $`k : \iota \to \mathbb{N}`. -/
theorem exists_hilbertBasis_pi_laguerreFunction (hα : ∀ i, -1 < α i) :
    ∃ b : HilbertBasis (ι → ℕ) 𝕜
        (Lp 𝕜 2 (Measure.pi fun _ : ι => volume.restrict (Ioi (0 : ℝ)))),
      ∀ k : ι → ℕ, ⇑(b k) =ᵐ[Measure.pi fun _ : ι => volume.restrict (Ioi (0 : ℝ))] fun x =>
        ∏ i, algebraMap ℝ 𝕜
          ((laguerre (α i) (k i)).eval (x i) * sqrt (x i ^ α i * exp (-x i)) /
            sqrt (Gamma (k i + α i + 1) / (k i).factorial)) := by
  choose b hb using fun i => exists_hilbertBasis_laguerreFunction (𝕜 := 𝕜) (hα i)
  -- on `(0, ∞)` the envelope `x ^ (α / 2) * exp (-x / 2)` is the square root of the weight
  have hb' (i : ι) (n : ℕ) : ⇑(b i n) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x =>
      algebraMap ℝ 𝕜 ((laguerre (α i) n).eval x * sqrt (x ^ α i * exp (-x)) /
        sqrt (Gamma (n + α i + 1) / n.factorial)) := by
    filter_upwards [hb i n, ae_restrict_mem measurableSet_Ioi] with x hx (hx₀ : 0 < x)
    rw [hx, sqrt_laguerreWeight hx₀.le, mul_assoc]
  exact ⟨piHilbertBasis b, fun k => coeFn_piHilbertBasis_of_ae_eq b fun i => hb' i (k i)⟩

end Polynomial
