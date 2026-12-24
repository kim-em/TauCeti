/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
public import TauCeti.Geometry.Neuromanifold.Activation
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Topology.EMetricSpace.Lipschitz
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz constants of coordinatewise activation layers

A coordinatewise activation $`x \mapsto (\sigma(x(i)))_i` of a $`K`-Lipschitz scalar function
$`\sigma` on a finite coordinate type is $`K`-Lipschitz for the maximum (sup) metric and for every
$`\mathcal{l}^q` metric with $`1 \le q`, in particular on Euclidean space. Together with the
operator-norm Lipschitz constants of affine layers, these give layerwise Lipschitz constants of a
multilayer perceptron, as in Szegedy et al., §4.3.

## Main declarations

* {forward}`TauCeti.Neuromanifold.lipschitzWith_activation` and
  {forward}`TauCeti.Neuromanifold.lipschitzWith_withLpMap_activation`: the layer
  {forward_lean (ns := TauCeti.Neuromanifold)}`activation σ` is $`K`-Lipschitz for the sup metric
  and for every $`\mathcal{l}^q` metric with $`1 \le q`, when $`\sigma` is.
* {forward}`TauCeti.Neuromanifold.lipschitzWith_reluActivation`,
  {forward}`TauCeti.Neuromanifold.lipschitzWith_withLpMap_reluActivation`,
  {forward}`TauCeti.Neuromanifold.lipschitzWith_tanhActivation` and
  {forward}`TauCeti.Neuromanifold.lipschitzWith_withLpMap_tanhActivation`: the ReLU and hyperbolic
  tangent layers are $`1`-Lipschitz in the same metrics.

## References

* C. Szegedy, W. Zaremba, I. Sutskever, J. Bruna, D. Erhan, I. Goodfellow and R. Fergus,
  _Intriguing properties of neural networks_, ICLR 2014, arXiv:1312.6199, §4.3, for the
  layerwise Lipschitz bounds.
-/

public section

open scoped NNReal ENNReal

namespace TauCeti.Neuromanifold

variable {ι K K' : Type*} [Fintype ι] {p : PUnit}

section General

variable [PseudoEMetricSpace K] [PseudoEMetricSpace K'] {k : ℝ≥0} {σ : K → K'}

/-- The coordinatewise activation $`x \mapsto (\sigma(x(i)))_i` of a {lean}`k`-Lipschitz map
{lean}`σ` is {lean}`k`-Lipschitz for the sup metric. -/
theorem lipschitzWith_activation (hσ : LipschitzWith k σ) :
    LipschitzWith k (activation σ p : (ι → K) → ι → K') := by
  rw [activation_def]
  exact LipschitzWith.piMap fun _ ↦ hσ

/-- The coordinatewise activation $`x \mapsto (\sigma(x(i)))_i` of a {lean}`k`-Lipschitz map
{lean}`σ` is {lean}`k`-Lipschitz for every $`\mathcal{l}^q` metric with $`1 \le q`, in particular on
Euclidean space {lean}`PiLp 2 fun _ : ι ↦ ℝ` when $`\sigma : \mathbb{R} \to \mathbb{R}`. -/
theorem lipschitzWith_withLpMap_activation {q : ℝ≥0∞} [Fact (1 ≤ q)] (hσ : LipschitzWith k σ) :
    LipschitzWith k
      (WithLp.map q (activation σ p) : PiLp q (fun _ : ι ↦ K) → PiLp q fun _ : ι ↦ K') := by
  rw [activation_def]
  exact LipschitzWith.withLpPiMap fun _ ↦ hσ

end General

/-- The ReLU layer $`x \mapsto (\max 0 (x i))_i` is $`1`-Lipschitz for the maximum norm. -/
theorem lipschitzWith_reluActivation : LipschitzWith 1 (reluActivation p : (ι → ℝ) → ι → ℝ) :=
  reluActivation_def (ι := ι) ▸ lipschitzWith_activation (LipschitzWith.id.const_max 0)

/-- The ReLU layer $`x \mapsto (\max 0 (x i))_i` is $`1`-Lipschitz for every $`\mathcal{l}^q` norm
with $`1 \le q`, in particular on Euclidean space {lean}`PiLp 2 fun _ : ι ↦ ℝ`. -/
theorem lipschitzWith_withLpMap_reluActivation {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    LipschitzWith 1
      (WithLp.map q (reluActivation p) : PiLp q (fun _ : ι ↦ ℝ) → PiLp q fun _ : ι ↦ ℝ) :=
  reluActivation_def (ι := ι) ▸ lipschitzWith_withLpMap_activation (LipschitzWith.id.const_max 0)

/-- The hyperbolic tangent layer $`x \mapsto (\tanh(x(i)))_i` is $`1`-Lipschitz for the maximum
norm. -/
theorem lipschitzWith_tanhActivation : LipschitzWith 1 (tanhActivation p : (ι → ℝ) → ι → ℝ) :=
  tanhActivation_def (ι := ι) ▸ lipschitzWith_activation Real.lipschitzWith_tanh

/-- The hyperbolic tangent layer $`x \mapsto (\tanh(x(i)))_i` is $`1`-Lipschitz for every
$`\mathcal{l}^q` norm with $`1 \le q`, in particular on Euclidean space
{lean}`PiLp 2 fun _ : ι ↦ ℝ`. -/
theorem lipschitzWith_withLpMap_tanhActivation {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    LipschitzWith 1
      (WithLp.map q (tanhActivation p) : PiLp q (fun _ : ι ↦ ℝ) → PiLp q fun _ : ι ↦ ℝ) :=
  tanhActivation_def (ι := ι) ▸ lipschitzWith_withLpMap_activation Real.lipschitzWith_tanh

/-- The scalar ReLU is not `k`-Lipschitz for any `k < 1`: it moves `0` to `1` when its input
moves from `0` to `1`. So the constant `1` of the ReLU layer is optimal when `ι` is nonempty. -/
example {k : ℝ≥0} (h : LipschitzWith k fun t : ℝ ↦ max 0 t) : 1 ≤ k := by
  simpa using h.dist_le_mul 1 0

end TauCeti.Neuromanifold
