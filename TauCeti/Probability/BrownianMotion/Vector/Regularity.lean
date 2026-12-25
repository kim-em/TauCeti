/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.BrownianMotion.Regularity
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder regularity of Brownian paths in a finite-dimensional inner-product space

For a standard Brownian motion $`W` in a finite-dimensional real inner-product space $`E`
({name}`TauCeti.Probability.IsBrownian` of $`W` and $`P`), almost every path is, simultaneously for
every exponent $`\gamma < 1 / 2` and every horizon $`T`, Hölder continuous of exponent $`\gamma` on
$`\operatorname{Iic}(T)`.

The coordinates of $`W` in an orthonormal basis are real Brownian motions, so the scalar result
{name}`ProbabilityTheory.IsBrownianReal.ae_exists_holderOnWith` applies to each of them; as
$`W(t) - W(s) = \sum_i \langle b(i), W(t) - W(s)\rangle \cdot b(i)` with $`\|b i\| = 1`, the sum of
the coordinate Hölder constants is a Hölder constant for $`W`.

## Main results

* {forward}`TauCeti.Probability.IsBrownian.ae_exists_holderOnWith`: almost every path of $`W` is
  $`\gamma`-Hölder on every $`\operatorname{Iic}(T)`, for every $`\gamma < 1 / 2`.

## References

* P. Mörters, Y. Peres, _Brownian Motion_, Cambridge University Press, 2010, Corollary 1.20.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {W : ℝ≥0 → Ω → E}

/-- *Hölder regularity of Brownian paths in {lean}`E`.* Almost every path of a Brownian motion in a
finite-dimensional real inner-product space is simultaneously $`\gamma`-Hölder continuous on
$`\operatorname{Iic}(T)` for every $`\gamma : \mathbb{R}\ge0` with $`(\gamma : \mathbb{R}) < 1 / 2`
and every horizon $`T : \mathbb{R}\ge0`. -/
theorem IsBrownian.ae_exists_holderOnWith (hW : IsBrownian W P) :
    ∀ᵐ ω ∂P, ∀ (γ : ℝ≥0), (γ : ℝ) < 1 / 2 → ∀ T : ℝ≥0,
      ∃ C : ℝ≥0, HolderOnWith C γ (W · ω) (Iic T) := by
  let b := stdOrthonormalBasis ℝ E
  filter_upwards [ae_all_iff.2 fun i ↦
    (hW.isBrownianReal_inner_of_norm_eq_one (b.norm_eq_one i)).ae_exists_holderOnWith]
    with ω hω γ hγ T
  choose C hC using fun i ↦ hω i γ hγ T
  exact ⟨_, by simpa [b.sum_repr', b.norm_eq_one] using
    HolderOnWith.sum (s := Finset.univ) fun i _ ↦ (hC i).smul_const (b i)⟩

end TauCeti.Probability
