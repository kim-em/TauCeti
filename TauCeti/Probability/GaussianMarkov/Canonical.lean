/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Canonical
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Coordinate
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Precision

import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conditioning Gaussian vectors in canonical parametrization

The *canonical parametrization* $`\operatorname{gaussianCanonical}(b, Q) = N(Q^{-1} b, Q^{-1})` of a
Gaussian vector on $`\iota \to \mathbb{R}`, by a precision matrix $`Q` and a linear term $`b`, is
the parametrization in which Gaussian Markov random fields are naturally described: conditioning on
a block of coordinates keeps the canonical form, with parameters read off the blocks of $`Q`.

## Main results

* {forward}`TauCeti.Probability.condDistrib_gaussianCanonical` — for $`x \sim N_C(b, Q)` on
  $`\iota \oplus \iota'`, the conditional law of the $`\iota`-block given the $`\iota'`-block $`y`
  is $`N_C(b_\iota - Q_{\iota\iota'} y, Q_{\iota\iota})`.

## References

* H. Rue and L. Held, _Gaussian Markov Random Fields: Theory and Applications_, Chapman &
  Hall/CRC, 2005, Theorem 2.5, p. 26, and Lemma 2.1, p. 27.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- *Conditioning in canonical form.* For $`x \sim N_C(b, Q)` on the split index set
$`\iota \oplus \iota'` with {lean}`Q` positive definite, the conditional law of the {lean}`ι`-block
given the {lean}`ι'`-block $`y` is $`N_C(b_\iota - Q_{\iota\iota'} y, Q_{\iota\iota})`, almost
everywhere for the law of the {lean}`ι'`-block. Either block may be empty. -/
theorem condDistrib_gaussianCanonical (b : ι ⊕ ι' → ℝ) {Q : Matrix (ι ⊕ ι') (ι ⊕ ι') ℝ}
    (hQ : Q.PosDef) :
    ∀ᵐ y ∂(gaussianCanonical b Q).map (fun x ↦ x ∘ Sum.inr),
      condDistrib (fun x ↦ x ∘ Sum.inl) (fun x ↦ x ∘ Sum.inr) (gaussianCanonical b Q) y =
        gaussianCanonical (b ∘ Sum.inl - Q.toBlocks₁₂ *ᵥ y) Q.toBlocks₁₁ := by
  simp only [gaussianCanonical_eq_gaussianLaw]
  filter_upwards [condDistrib_gaussianLaw (Q⁻¹ *ᵥ b) hQ.inv.posSemidef] with y hy
  refine hy.trans ?_
  rw [EuclideanSpace.gaussianCondMean_inv _ hQ, Matrix.gaussianCondCov_inv hQ]
  congr 1
  rw [← Matrix.inv_mulVec_comp_inl_sub hQ.det_pos.ne'.isUnit hQ.isUnit_det_toBlocks₁₁ b y]
  ext i
  simp [Matrix.toLpLin_apply, Function.comp_def]

end TauCeti.Probability
