/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.L2.Pi
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The multi-index Hermite-function basis of $`L^2(\mathbb{R}^{\iota})`

The {name}`Fintype`-indexed product of the one-dimensional Hermite-function basis: the multi-index
family $`\Psi_a(x) = \prod_i \psi_{a_i}(x_i)` is a Hilbert basis of
$`L^2(\operatorname{volume}^{\iota})`, the standard eigenbasis of the $`\mathbb{R}^{\iota}` harmonic
oscillator.

This is the Lebesgue-product-measure sibling of
{name (scope := "TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Basis")}`TauCeti.gaussianHermitePiBasis`
(which carries the Gaussian in the measure). Both are {name}`TauCeti.piHilbertBasis` over their
respective one-dimensional factor — here {name}`TauCeti.hermiteHilbertBasis` — so this file only
performs the assembly.

## Main statements

* {forward}`TauCeti.hermiteFunctionPiBasis` — the multi-index basis.
* {forward}`TauCeti.hermiteFunctionPiBasis_apply` — the $`a`-th vector is the tensor
  {name}`TauCeti.L2piMul` of the one-dimensional Hermite vectors, as an equality of $`L^2` vectors.
* {forward}`TauCeti.coeFn_hermiteFunctionPiBasis` — the anti-vacuity pin: the $`a`-th vector really
  is the product $`\prod_i \psi_{a_i}(x_i)`.
-/

public section

namespace TauCeti

open MeasureTheory

variable (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Fintype ι]

/-- *The multidimensional Hermite-function basis.* {name}`piHilbertBasis` over the one-dimensional
Hermite-function basis in every coordinate — the eigenbasis of the $`\mathbb{R}^{\iota}` harmonic
oscillator. -/
noncomputable def hermiteFunctionPiBasis :
    HilbertBasis (ι → ℕ) 𝕜 (Lp 𝕜 2 (Measure.pi fun _ : ι => (volume : Measure ℝ))) :=
  piHilbertBasis fun _ => hermiteHilbertBasis 𝕜

/-- *The {lean}`a`-th basis vector is the tensor of the one-dimensional Hermite vectors.* This is
the identification {forward}`TauCeti.coeFn_hermiteFunctionPiBasis` below refines to a pointwise
product; stated between $`L^2` vectors it is what the expansion API rewrites with, since the inner
product against a tensor factors coordinatewise ({name}`TauCeti.inner_L2piMul`). -/
@[simp]
theorem hermiteFunctionPiBasis_apply (a : ι → ℕ) :
    hermiteFunctionPiBasis 𝕜 ι a = L2piMul fun i => hermiteFunctionLp 𝕜 (a i) := by
  rw [hermiteFunctionPiBasis, piHilbertBasis_apply]
  simp only [coe_hermiteHilbertBasis]

/-- *The basis vectors are the multi-index Hermite-function products.* Without this the construction
would only exhibit _some_ Hilbert basis of $`L^2(\operatorname{volume}^{\iota})`. The coordinatewise
identification {lean}`⇑(hermiteHilbertBasis 𝕜) = hermiteFunctionLp 𝕜` transfers to the product
measure because each evaluation map pushes the product's a.e. filter into the factor's
({name}`MeasureTheory.Measure.tendsto_eval_ae_ae`). -/
theorem coeFn_hermiteFunctionPiBasis (a : ι → ℕ) :
    ⇑(hermiteFunctionPiBasis 𝕜 ι a)
      =ᵐ[Measure.pi fun _ : ι => (volume : Measure ℝ)]
        fun x => ∏ i, (algebraMap ℝ 𝕜) (hermiteFunction (a i) (x i)) := by
  have hcoord : ∀ i : ι,
      ∀ᵐ x : ι → ℝ ∂(Measure.pi fun _ : ι => (volume : Measure ℝ)),
        hermiteHilbertBasis 𝕜 (a i) (x i)
          = (algebraMap ℝ 𝕜) (hermiteFunction (a i) (x i)) := by
    intro i
    have h1 : ⇑(hermiteHilbertBasis 𝕜 (a i)) =ᵐ[volume]
        fun x => (algebraMap ℝ 𝕜) (hermiteFunction (a i) x) := by
      rw [coe_hermiteHilbertBasis]
      exact coeFn_hermiteFunctionLp (𝕜 := 𝕜) (a i)
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : ι => (volume : Measure ℝ)) (i := i)).eventually h1
  rw [hermiteFunctionPiBasis]
  filter_upwards [coeFn_piHilbertBasis (fun _ : ι => hermiteHilbertBasis 𝕜) a,
    ae_all_iff.2 hcoord] with x hx hall
  rw [hx]
  exact Finset.prod_congr rfl fun i _ => hall i

end TauCeti
