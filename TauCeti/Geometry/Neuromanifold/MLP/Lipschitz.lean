/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Geometry.Neuromanifold.MLP.Composition
import TauCeti.Data.Fin.PartialProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz bounds for multilayer perceptrons, layer by layer

Each layer of a multilayer perceptron $`A` with parameters $`\theta` applies the dense affine map
$`\operatorname{dense}(\theta(i))` followed by the coordinatewise layer activation. Choose, for
every width $`d`, an extended pseudometric on a space $`E(d)` together with an equivalence
$`e(d) \colon (\operatorname{Fin}(d) \to K) \simeq E(d)`, and transport each layer along these
equivalences. If every transported layer $`i` is $`C(i)`-Lipschitz, then composing the layers shows
that every prefix of $`A` is Lipschitz with constant the partial product of the $`C(i)`, and the
realization is $`\prod_i C(i)`-Lipschitz.

Taking $`E(d)` to be Euclidean space, or {forward_lean}`Fin d → K` with its sup metric, gives the
product bounds of {module -checked}`TauCeti.Analysis.NeuralNetwork.Robustness.ProductBound`.

## Main declarations

* {forward}`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_evalPrefix_of_layer`: the prefix at layer
  $`i` is Lipschitz with constant {name}`Fin.partialProd` of $`C` and $`i`.
* {forward}`TauCeti.Neuromanifold.MLPSpec.lipschitzWith_realize_of_layer`: the realization is
  $`\prod_i C(i)`-Lipschitz.
-/

public section

open scoped NNReal

namespace TauCeti.Neuromanifold.MLPSpec

variable {K : Type*} [NonUnitalNonAssocSemiring K] {L : ℕ}

/-- *Lipschitz bound by layers, for prefixes.* Let $`e(d)` identify {forward_lean}`Fin d → K` with a
space $`E(d)` carrying an extended pseudometric. If the layer
$`\operatorname{activation}(\sigma_i) \circ \operatorname{dense}(\theta(i))` of {lean}`A`,
transported along {lean}`e`, is $`C(i)`-Lipschitz, then the prefix of {lean}`A` at layer {lean}`i`
is Lipschitz with constant the partial product $`C(0) \cdot \cdots \cdot C(i - 1)`. -/
theorem lipschitzWith_evalPrefix_of_layer {E : ℕ → Type*} [∀ d, PseudoEMetricSpace (E d)]
    (e : ∀ d, (Fin d → K) ≃ E d) (A : MLPSpec K L) (θ : A.Parameters) {C : Fin L → ℝ≥0}
    (hC : ∀ i, LipschitzWith (C i) fun y : E (A.width i.castSucc) ↦
      e (A.width i.succ) ((Neuromanifold.activation (A.layerActivation i) () ∘ dense (θ i))
        ((e (A.width i.castSucc)).symm y)))
    (i : Fin (L + 1)) :
    LipschitzWith (Fin.partialProd C i) fun x : E (A.width 0) ↦
      e (A.width i) (A.evalPrefix θ ((e (A.width 0)).symm x) i) := by
  induction i using Fin.induction with
  | zero =>
    simp only [Fin.partialProd_zero, evalPrefix_zero, Equiv.apply_symm_apply]
    exact LipschitzWith.id
  | succ i ih =>
    rw [Fin.partialProd_succ, mul_comm]
    simpa only [evalPrefix_succ_eq_activation_dense, Function.comp_def, Equiv.symm_apply_apply]
      using (hC i).comp ih

/-- *Lipschitz bound by layers.* Let $`e(d)` identify {forward_lean}`Fin d → K` with a space $`E(d)`
carrying an extended pseudometric. If the layer
$`\operatorname{activation}(\sigma_i) \circ \operatorname{dense}(\theta(i))` of {lean}`A`,
transported along {lean}`e`, is $`C(i)`-Lipschitz, then the realization of {lean}`A` is
{lean}`∏ i, C i`-Lipschitz. -/
theorem lipschitzWith_realize_of_layer {E : ℕ → Type*} [∀ d, PseudoEMetricSpace (E d)]
    (e : ∀ d, (Fin d → K) ≃ E d) (A : MLPSpec K L) (θ : A.Parameters) {C : Fin L → ℝ≥0}
    (hC : ∀ i, LipschitzWith (C i) fun y : E (A.width i.castSucc) ↦
      e (A.width i.succ) ((Neuromanifold.activation (A.layerActivation i) () ∘ dense (θ i))
        ((e (A.width i.castSucc)).symm y))) :
    LipschitzWith (∏ i, C i) fun x : E (A.width 0) ↦
      e (A.width (Fin.last L)) (A.realize θ ((e (A.width 0)).symm x)) := by
  simpa only [← Fin.partialProd_last, realize_def] using
    lipschitzWith_evalPrefix_of_layer e A θ hC (Fin.last L)

end TauCeti.Neuromanifold.MLPSpec
