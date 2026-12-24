/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Batteries.Data.Fin.Fold
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.Chain.Basic
public import TauCeti.Geometry.Neuromanifold.Dense
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import TauCeti.Geometry.Neuromanifold.Reparametrization
import scripts.DocRoles

set_option doc.verso true

/-!
# MLPs as iterated layer compositions

The prefix evaluation and realization maps of an
{forward_lean (ns := TauCeti.Neuromanifold.MLPSpec)}`MLPSpec` are finite dependent folds
({name}`Fin.dfoldl`) of the single-layer realization maps
{name (full := TauCeti.Neuromanifold.dense)}`dense`, {name}`Matrix.mulVec`,
{name (full := TauCeti.Neuromanifold.activation)}`Neuromanifold.activation`, and
{name (full := TauCeti.Neuromanifold.powerActivation)}`powerActivation`:

* at each step {forward_lean}`(i : Fin L)`, the affine prefix applies
  $`\operatorname{activation}(\operatorname{layerActivation}(A, i)) \circ \operatorname{dense}(\theta(i))`
  and the bias-free prefix applies
  $`\operatorname{activation}(\operatorname{layerActivation}(A, i)) \circ \operatorname{mulVec}(w(i))`;
* $`\operatorname{realize}(A, \theta)` and {name}`TauCeti.Neuromanifold.MLPSpec.realizeWeights` of
  $`A` at $`w` agree with {forward_lean}`Fin.dfoldl L` over all $`L` layers
  ({forward (full := TauCeti.Neuromanifold.MLPSpec.realize_eq_dfoldl)}`realize_eq_dfoldl`,
  {forward (full := TauCeti.Neuromanifold.MLPSpec.realizeWeights_eq_dfoldl)}`realizeWeights_eq_dfoldl`);
* in positive depth $`L + 1`, the $`L` hidden layers fold
  {name (full := TauCeti.Neuromanifold.activation)}`Neuromanifold.activation` of
  {name}`TauCeti.Neuromanifold.MLPSpec.activation` of $`A` at $`i` with
  {name (full := TauCeti.Neuromanifold.dense)}`dense` or {name}`Matrix.mulVec`, and the output layer
  applies $`\operatorname{dense}(\theta(\operatorname{last}(L)))` or
  $`\operatorname{mulVec}(w(\operatorname{last}(L)))` with no activation
  ({forward (full := TauCeti.Neuromanifold.MLPSpec.realize_succ_eq_dense_comp_dfoldl)}`realize_succ_eq_dense_comp_dfoldl`,
  {forward (full := TauCeti.Neuromanifold.MLPSpec.realizeWeights_succ_eq_mulVec_comp_dfoldl)}`realizeWeights_succ_eq_mulVec_comp_dfoldl`);
* when all hidden activations are {name}`id`, $`\operatorname{realize}(A, \theta)` folds
  {name (full := TauCeti.Neuromanifold.dense)}`dense` and
  {name}`TauCeti.Neuromanifold.MLPSpec.realizeWeights` of $`A` at $`w` folds {name}`Matrix.mulVec`
  directly
  ({forward (full := TauCeti.Neuromanifold.MLPSpec.realize_eq_dfoldl_of_activation_eq_id)}`realize_eq_dfoldl_of_activation_eq_id`,
  {forward (full := TauCeti.Neuromanifold.MLPSpec.realizeWeights_eq_dfoldl_of_activation_eq_id)}`realizeWeights_eq_dfoldl_of_activation_eq_id`).

As models, {name}`TauCeti.Neuromanifold.MLPSpec.realize` of $`A` and
{name}`TauCeti.Neuromanifold.MLPSpec.realizeWeights` of $`A` are the
{name (full := TauCeti.Neuromanifold.chain)}`Neuromanifold.chain` of their layers: the model at
{forward_lean}`(i : Fin L)` is the composition model
$`\operatorname{compose}(\operatorname{dense}, \operatorname{activation}(\sigma))`, or
$`\operatorname{compose}(\operatorname{mulVec}, \operatorname{activation}(\sigma))`, of the layer's
dense or linear layer and its activation layer, with
$`\sigma = \operatorname{layerActivation}(A, i)`. The parameters of $`A` are identified with those
of the chain by pairing each layer's parameters with the point of {name}`PUnit`
({forward (full := TauCeti.Neuromanifold.MLPSpec.realize_eq_chain)}`realize_eq_chain`,
{forward (full := TauCeti.Neuromanifold.MLPSpec.realizeWeights_eq_chain)}`realizeWeights_eq_chain`),
so each realization has the neuromanifold of its chain
({forward (full := TauCeti.Neuromanifold.MLPSpec.realizedFunctions_realize_eq_chain)}`realizedFunctions_realize_eq_chain`,
{forward (full := TauCeti.Neuromanifold.MLPSpec.realizedFunctions_realizeWeights_eq_chain)}`realizedFunctions_realizeWeights_eq_chain`).

For the monomial specification
{name (full := TauCeti.Neuromanifold.MLPSpec.monomial)}`MLPSpec.monomial` applied to $`d` and $`r`
of positive depth $`L + 1`, each hidden layer uses
{name (full := TauCeti.Neuromanifold.powerActivation)}`powerActivation` with exponent $`r(i)`,
giving
$`\operatorname{mulVec}(w(\operatorname{last}(L))) \circ \operatorname{dfoldl}(L, \ldots,
i \mapsto \operatorname{powerActivation}(r(i), ()) \circ
\operatorname{mulVec}(w(\operatorname{castSucc}(i))))`
({forward (full := TauCeti.Neuromanifold.MLPSpec.realizeWeights_monomial_eq_mulVec_comp_dfoldl)}`realizeWeights_monomial_eq_mulVec_comp_dfoldl`).
Taking a constant hidden exponent {forward_lean}`fun _ => r` recovers the bias-free polynomial
network $`W_{L+1} \circ \sigma_r \circ \cdots \circ \sigma_r \circ W_1` of Finkel–Rodriguez–Wu–Yahl,
Definition 1.

Splitting off layer $`0` of $`A : \operatorname{MLPSpec}(K, L + 1)` via
$`\operatorname{tail}(A) : \operatorname{MLPSpec}(K, L)` (from
{module}`TauCeti.Geometry.Neuromanifold.MLP.Basic`) expresses positive-depth realization along
{name}`Fin.consEquiv` as {name (full := TauCeti.Neuromanifold.compose)}`Neuromanifold.compose`.
Unlike
{name (scope := "TauCeti.Geometry.Neuromanifold.MLP.Append")}`TauCeti.Neuromanifold.MLPSpec.lowerLayers`
and
{name (scope := "TauCeti.Geometry.Neuromanifold.MLP.Append")}`TauCeti.Neuromanifold.MLPSpec.upperLayers`
in {module -checked}`TauCeti.Geometry.Neuromanifold.MLP.Append`, which split at an interior hidden
layer and require depth at least $`2`,
{name (full := TauCeti.Neuromanifold.MLPSpec.tail)}`MLPSpec.tail` applies at every positive depth,
including depth $`1` where {name}`TauCeti.Neuromanifold.MLPSpec.tail` of $`A` has depth $`0`.
Together with the depth-zero and depth-one neuromanifolds,
{name (full := TauCeti.Neuromanifold.MLPSpec.tail)}`MLPSpec.tail` gives a layer-by-layer recursion
for {name}`TauCeti.Neuromanifold.realizedFunctions` of {name}`TauCeti.Neuromanifold.MLPSpec.realize`
of $`A` and {name}`TauCeti.Neuromanifold.realizedFunctions` of
{name}`TauCeti.Neuromanifold.MLPSpec.realizeWeights` of $`A`.

## References

* Giovanni Luca Marchetti, Vahid Shahverdi, Stefano Mereta, Matthew Trager, and Kathlén Kohn,
  _Algebra Unveils Deep Learning — An Invitation to Neuroalgebraic Geometry_,
  [arXiv:2501.18915v2](https://arxiv.org/abs/2501.18915v2), §3, equation (2).
* Bella Finkel, Jose Israel Rodriguez, Chenxi Wu, and Thomas Yahl, *Activation degree
  thresholds and expressiveness of polynomial neural networks*,
  [arXiv:2408.04569v4](https://arxiv.org/abs/2408.04569v4), Definition 1.
-/

public section

open Matrix

namespace TauCeti.Neuromanifold

namespace MLPSpec

variable {K : Type*} {L : ℕ}

/-! ### Single-layer steps via concrete layer constructors -/

section LayerStep

variable [NonUnitalNonAssocSemiring K]

/-- Each prefix step applies the dense affine layer followed by the coordinatewise layer
activation. -/
theorem evalPrefix_succ_eq_activation_dense (A : MLPSpec K L) (θ : A.Parameters)
    (x : Fin (A.width 0) → K) (i : Fin L) :
    A.evalPrefix θ x i.succ =
      Neuromanifold.activation (A.layerActivation i) ()
        (dense (θ i) (A.evalPrefix θ x i.castSucc)) := by
  funext j
  simp

/-- Each bias-free prefix step applies the linear layer {name}`Matrix.mulVec` followed by the
coordinatewise layer activation. -/
theorem evalPrefix_zeroBias_succ_eq_activation_mulVec (A : MLPSpec K L) (w : A.Weights)
    (x : Fin (A.width 0) → K) (i : Fin L) :
    A.evalPrefix (A.zeroBias w) x i.succ =
      Neuromanifold.activation (A.layerActivation i) ()
        ((w i).mulVec (A.evalPrefix (A.zeroBias w) x i.castSucc)) := by
  rw [evalPrefix_succ_eq_activation_dense, zeroBias_apply, dense_mk_zero]

/-- In positive depth, hidden layer $`i + 1` applies {name}`dense` followed by the coordinatewise
hidden activation {lean}`A.activation i`. -/
theorem evalPrefix_castSucc_succ_eq_activation_dense (A : MLPSpec K (L + 1)) (θ : A.Parameters)
    (x : Fin (A.width 0) → K) (i : Fin L) :
    A.evalPrefix θ x i.castSucc.succ =
      Neuromanifold.activation (A.activation i) ()
        (dense (θ i.castSucc) (A.evalPrefix θ x i.castSucc.castSucc)) := by
  rw [evalPrefix_succ_eq_activation_dense, layerActivation_castSucc]

/-- In positive depth, bias-free hidden layer $`i + 1` applies {name}`Matrix.mulVec` followed by the
coordinatewise hidden activation {lean}`A.activation i`. -/
theorem evalPrefix_zeroBias_castSucc_succ_eq_activation_mulVec (A : MLPSpec K (L + 1))
    (w : A.Weights) (x : Fin (A.width 0) → K) (i : Fin L) :
    A.evalPrefix (A.zeroBias w) x i.castSucc.succ =
      Neuromanifold.activation (A.activation i) ()
        ((w i.castSucc).mulVec (A.evalPrefix (A.zeroBias w) x i.castSucc.castSucc)) := by
  rw [evalPrefix_zeroBias_succ_eq_activation_mulVec, layerActivation_castSucc]

/-- A one-layer MLP realizes the dense affine layer {lean}`dense (θ 0)`. -/
theorem realize_depth_one_eq_dense (A : MLPSpec K 1) (θ : A.Parameters) :
    A.realize θ = dense (θ 0) := by
  funext x
  rw [realize_depth_one, dense_apply]

end LayerStep

/-! ### Factoring the first layer via {name}`MLPSpec.tail` -/

section TailEvaluation

variable [NonUnitalNonAssocSemiring K]

/-- From layer $`1` onward, the prefixes of {lean}`A` are the prefixes of {lean}`A.tail` evaluated
at the output of layer $`0`. -/
theorem evalPrefix_succ_eq_tail (A : MLPSpec K (L + 1)) (θ : A.Parameters)
    (x : Fin (A.width 0) → K) (i : Fin (L + 1)) :
    A.evalPrefix θ x i.succ =
      A.tail.evalPrefix (Fin.tail θ)
        (Neuromanifold.activation (A.layerActivation 0) () (dense (θ 0) x)) i := by
  induction i using Fin.induction with
  | zero =>
    rw [evalPrefix_succ_eq_activation_dense]
    simp only [Fin.castSucc_zero, evalPrefix_zero]
    exact (A.tail.evalPrefix_zero (Fin.tail θ) _).symm
  | succ i ih =>
    -- `i.succ.castSucc` and `i.castSucc.succ` both have `.val = i.val + 1`, so `ih` applies at the
    -- recursive call of `A.evalPrefix`.
    have ih' : A.evalPrefix θ x i.succ.castSucc = _ := ih
    have h := A.evalPrefix_succ_eq_activation_dense θ x i.succ
    rw [← A.layerActivation_tail i, ih'] at h
    exact h.trans (A.tail.evalPrefix_succ_eq_activation_dense (Fin.tail θ) _ i).symm

/-- From layer $`1` onward, the bias-free prefixes of {lean}`A` are the bias-free prefixes of
{lean}`A.tail` evaluated at {lean}`(w 0).mulVec x` after layer $`0`'s activation. -/
theorem evalPrefix_zeroBias_succ_eq_tail (A : MLPSpec K (L + 1)) (w : A.Weights)
    (x : Fin (A.width 0) → K) (i : Fin (L + 1)) :
    A.evalPrefix (A.zeroBias w) x i.succ =
      A.tail.evalPrefix (A.tail.zeroBias (Fin.tail w))
        (Neuromanifold.activation (A.layerActivation 0) () ((w 0).mulVec x)) i := by
  have hd : dense (A.zeroBias w 0) = (w 0).mulVec := by rw [zeroBias_apply, dense_mk_zero]
  rw [evalPrefix_succ_eq_tail, tail_zeroBias]
  exact congrArg (fun v => A.tail.evalPrefix _ (Neuromanifold.activation _ () v) i)
    (congrFun hd x)

/-- The realization of {lean}`A` factors through its first dense layer, layer $`0`'s activation, and
the realization of {lean}`A.tail`. -/
theorem realize_eq_tail_comp (A : MLPSpec K (L + 1)) (θ : A.Parameters) :
    A.realize θ =
      A.tail.realize (Fin.tail θ) ∘
        Neuromanifold.activation (A.layerActivation 0) () ∘ dense (θ 0) := by
  funext x
  -- `Fin.last (L + 1)` is definitionally `(Fin.last L).succ`.
  exact ((A.realize_def θ x).trans (A.evalPrefix_succ_eq_tail θ x (Fin.last L))).trans
    (A.tail.realize_def (Fin.tail θ) _).symm

/-- On affine parameters assembled by {name}`Fin.cons`, {lean}`A` realizes the composite of
{lean}`dense θ₀`, layer $`0`'s activation, and {lean}`A.tail.realize θ`. -/
theorem realize_cons (A : MLPSpec K (L + 1))
    (θ₀ : Matrix (Fin (A.width 1)) (Fin (A.width 0)) K × (Fin (A.width 1) → K))
    (θ : A.tail.Parameters) :
    A.realize (Fin.cons θ₀ θ) =
      A.tail.realize θ ∘ Neuromanifold.activation (A.layerActivation 0) () ∘ dense θ₀ := by
  rw [realize_eq_tail_comp, Fin.tail_def]
  rfl

/-- Under {name}`Fin.consEquiv`, {lean}`A.realize` is {name}`Neuromanifold.compose` of layer $`0`
(including its activation) and {lean}`A.tail.realize`. -/
theorem realize_comp_consEquiv (A : MLPSpec K (L + 1)) :
    A.realize ∘ Fin.consEquiv _ =
      compose (fun θ₀ => Neuromanifold.activation (A.layerActivation 0) () ∘ dense θ₀)
        A.tail.realize := by
  funext p
  simp only [Function.comp_apply, Fin.consEquiv_apply]
  exact (A.realize_cons p.1 p.2).trans
    (compose_apply (fun θ₀ => Neuromanifold.activation (A.layerActivation 0) () ∘ dense θ₀)
      A.tail.realize p).symm

/-- The bias-free realization of {lean}`A` factors through {lean}`(w 0).mulVec`, layer $`0`'s
activation, and the bias-free realization of {lean}`A.tail`. -/
theorem realizeWeights_eq_tail_comp (A : MLPSpec K (L + 1)) (w : A.Weights) :
    A.realizeWeights w =
      A.tail.realizeWeights (Fin.tail w) ∘
        Neuromanifold.activation (A.layerActivation 0) () ∘ (w 0).mulVec := by
  funext x
  simp only [realizeWeights_def]
  dsimp only [Function.comp_def]
  simp only [realize_def]
  exact A.evalPrefix_zeroBias_succ_eq_tail w x (Fin.last L)

/-- On bias-free parameters assembled by {name}`Fin.cons`, {lean}`A` realizes the composite of
{lean}`w₀.mulVec`, layer $`0`'s activation, and {lean}`A.tail.realizeWeights w`. -/
theorem realizeWeights_cons (A : MLPSpec K (L + 1))
    (w₀ : Matrix (Fin (A.width 1)) (Fin (A.width 0)) K) (w : A.tail.Weights) :
    A.realizeWeights (Fin.cons w₀ w) =
      A.tail.realizeWeights w ∘ Neuromanifold.activation (A.layerActivation 0) () ∘ w₀.mulVec := by
  rw [realizeWeights_eq_tail_comp, Fin.tail_def]
  rfl

/-- Under {name}`Fin.consEquiv`, {lean}`A.realizeWeights` is {name}`Neuromanifold.compose` of
bias-free layer $`0` (including its activation) and {lean}`A.tail.realizeWeights`. -/
theorem realizeWeights_comp_consEquiv (A : MLPSpec K (L + 1)) :
    A.realizeWeights ∘ Fin.consEquiv _ =
      compose (fun w₀ => Neuromanifold.activation (A.layerActivation 0) () ∘ w₀.mulVec)
        A.tail.realizeWeights := by
  funext p
  simp only [Function.comp_apply, Fin.consEquiv_apply]
  exact (A.realizeWeights_cons p.1 p.2).trans
    (compose_apply (fun w₀ => Neuromanifold.activation (A.layerActivation 0) () ∘ w₀.mulVec)
      A.tail.realizeWeights p).symm

end TailEvaluation

/-! ### Iterated composition via {name}`Fin.dfoldl` -/

section IteratedComposition

variable [NonUnitalNonAssocSemiring K]

/-- Every prefix {lean}`A.evalPrefix θ x i` is the {lean}`i.val`-step dependent left fold
{name}`Fin.dfoldl` of the layer maps
{lean}`fun k => Neuromanifold.activation (A.layerActivation k) () ∘ dense (θ k)`. -/
theorem evalPrefix_eq_dfoldl (A : MLPSpec K L) (θ : A.Parameters) (x : Fin (A.width 0) → K)
    (i : Fin (L + 1)) :
    A.evalPrefix θ x i =
      Fin.dfoldl i.val (fun k => Fin (A.width (Fin.castLE i.isLt k)) → K)
        (fun k =>
          Neuromanifold.activation
              (A.layerActivation (Fin.castLE (Nat.le_of_lt_succ i.isLt) k)) () ∘
            dense (θ (Fin.castLE (Nat.le_of_lt_succ i.isLt) k)))
        x := by
  induction i using Fin.induction with
  | zero =>
    exact (A.evalPrefix_zero θ x).trans (Fin.dfoldl_zero
      (α := fun k => Fin (A.width (Fin.castLE (0 : Fin (L + 1)).isLt k)) → K) _ x).symm
  | succ i ih =>
    rw [evalPrefix_succ_eq_activation_dense, ih]
    -- At `i.succ`, `(Fin.dfoldl_succ_last ...).symm` peels off the final step `Fin.last i.val`,
    -- whose `Fin.castLE` image has `.val = i.val` and is definitionally `i`; on the remaining
    -- steps `k.castSucc`, `Fin.castLE` agrees definitionally with the `i.castSucc` fold in `ih`.
    exact (Fin.dfoldl_succ_last
      (α := fun k => Fin (A.width (Fin.castLE i.succ.isLt k)) → K)
      (fun k =>
        Neuromanifold.activation
            (A.layerActivation (Fin.castLE (Nat.le_of_lt_succ i.succ.isLt) k)) () ∘
          dense (θ (Fin.castLE (Nat.le_of_lt_succ i.succ.isLt) k))) x).symm

/-- Every bias-free prefix {lean}`A.evalPrefix (A.zeroBias w) x i` is the {lean}`i.val`-step
dependent left fold {name}`Fin.dfoldl` of the layer maps
{lean}`fun k => Neuromanifold.activation (A.layerActivation k) () ∘ (w k).mulVec`. -/
theorem evalPrefix_zeroBias_eq_dfoldl (A : MLPSpec K L) (w : A.Weights) (x : Fin (A.width 0) → K)
    (i : Fin (L + 1)) :
    A.evalPrefix (A.zeroBias w) x i =
      Fin.dfoldl i.val (fun k => Fin (A.width (Fin.castLE i.isLt k)) → K)
        (fun k =>
          Neuromanifold.activation
              (A.layerActivation (Fin.castLE (Nat.le_of_lt_succ i.isLt) k)) () ∘
            (w (Fin.castLE (Nat.le_of_lt_succ i.isLt) k)).mulVec)
        x := by
  have h := A.evalPrefix_eq_dfoldl (A.zeroBias w) x i
  simp_rw [zeroBias_apply, dense_mk_zero] at h
  exact h

/-- The affine realization of an MLP specification is the {lean}`L`-step dependent fold
{name}`Fin.dfoldl` of
{lean}`fun i => Neuromanifold.activation (A.layerActivation i) () ∘ dense (θ i)`. -/
theorem realize_eq_dfoldl (A : MLPSpec K L) (θ : A.Parameters) :
    A.realize θ =
      Fin.dfoldl L (fun i => Fin (A.width i) → K)
        (fun i => Neuromanifold.activation (A.layerActivation i) () ∘ dense (θ i)) := by
  funext x
  exact (A.realize_def θ x).trans (A.evalPrefix_eq_dfoldl θ x (Fin.last L))

/-- The bias-free realization of an MLP specification is the {lean}`L`-step dependent fold
{name}`Fin.dfoldl` of
{lean}`fun i => Neuromanifold.activation (A.layerActivation i) () ∘ (w i).mulVec`. -/
theorem realizeWeights_eq_dfoldl (A : MLPSpec K L) (w : A.Weights) :
    A.realizeWeights w =
      Fin.dfoldl L (fun i => Fin (A.width i) → K)
        (fun i => Neuromanifold.activation (A.layerActivation i) () ∘ (w i).mulVec) := by
  rw [realizeWeights_def, Function.comp_apply, realize_eq_dfoldl]
  simp_rw [zeroBias_apply, dense_mk_zero]

/-- In positive depth $`L + 1`, the last hidden prefix folds the {lean}`L` hidden layers
{lean}`fun (i : Fin L) => Neuromanifold.activation (A.activation i) () ∘ dense (θ i.castSucc)`. -/
theorem evalPrefix_last_castSucc_eq_dfoldl (A : MLPSpec K (L + 1)) (θ : A.Parameters)
    (x : Fin (A.width 0) → K) :
    A.evalPrefix θ x (Fin.last L).castSucc =
      Fin.dfoldl L (fun i => Fin (A.width i.castSucc) → K)
        (fun i => Neuromanifold.activation (A.activation i) () ∘ dense (θ i.castSucc)) x := by
  -- At `i = (Fin.last L).castSucc`, `Fin.castLE` on both the width indices and the layer indices
  -- has `.val = k.val`, agreeing definitionally with `Fin.castSucc`.
  have h : A.evalPrefix θ x (Fin.last L).castSucc =
      Fin.dfoldl L (fun i => Fin (A.width i.castSucc) → K)
        (fun i =>
          Neuromanifold.activation (A.layerActivation i.castSucc) () ∘ dense (θ i.castSucc)) x :=
    A.evalPrefix_eq_dfoldl θ x (Fin.last L).castSucc
  simpa only [layerActivation_castSucc] using h

/-- In positive depth $`L + 1`, the last bias-free hidden prefix folds the {lean}`L` hidden layers
{lean}`fun (i : Fin L) => Neuromanifold.activation (A.activation i) () ∘ (w i.castSucc).mulVec`. -/
theorem evalPrefix_zeroBias_last_castSucc_eq_dfoldl (A : MLPSpec K (L + 1)) (w : A.Weights)
    (x : Fin (A.width 0) → K) :
    A.evalPrefix (A.zeroBias w) x (Fin.last L).castSucc =
      Fin.dfoldl L (fun i => Fin (A.width i.castSucc) → K)
        (fun i => Neuromanifold.activation (A.activation i) () ∘ (w i.castSucc).mulVec) x := by
  have h := A.evalPrefix_last_castSucc_eq_dfoldl (A.zeroBias w) x
  simp_rw [zeroBias_apply, dense_mk_zero] at h
  exact h

/-- In positive depth $`L + 1`, the affine realization composes the output layer
{lean}`dense (θ (Fin.last L))` with the {lean}`L`-step hidden fold. -/
theorem realize_succ_eq_dense_comp_dfoldl (A : MLPSpec K (L + 1)) (θ : A.Parameters) :
    A.realize θ =
      dense (θ (Fin.last L)) ∘
        Fin.dfoldl L (fun i => Fin (A.width i.castSucc) → K)
          (fun i => Neuromanifold.activation (A.activation i) () ∘ dense (θ i.castSucc)) := by
  funext x
  dsimp only [Function.comp_def]
  rw [realize_succ, dense_apply, evalPrefix_last_castSucc_eq_dfoldl]
  rfl

/-- In positive depth $`L + 1`, the bias-free realization composes the linear output head
{lean}`(w (Fin.last L)).mulVec` with the {lean}`L`-step hidden fold. -/
theorem realizeWeights_succ_eq_mulVec_comp_dfoldl (A : MLPSpec K (L + 1)) (w : A.Weights) :
    A.realizeWeights w =
      (w (Fin.last L)).mulVec ∘
        Fin.dfoldl L (fun i => Fin (A.width i.castSucc) → K)
          (fun i => Neuromanifold.activation (A.activation i) () ∘ (w i.castSucc).mulVec) := by
  have h := A.realize_succ_eq_dense_comp_dfoldl (A.zeroBias w)
  simp_rw [zeroBias_apply, dense_mk_zero] at h
  exact (congrFun A.realizeWeights_def w).trans h

/-- When every hidden activation of {lean}`A` is {name}`id`, its affine realization folds
{name}`dense` directly across all {lean}`L` layers. -/
theorem realize_eq_dfoldl_of_activation_eq_id (A : MLPSpec K L)
    (h : ∀ j, A.activation j = id) (θ : A.Parameters) :
    A.realize θ =
      Fin.dfoldl L (fun i => Fin (A.width i) → K) (fun i => dense (θ i)) := by
  rw [realize_eq_dfoldl]
  simp_rw [A.layerActivation_eq_id_of_activation_eq_id h, activation_id, Function.id_comp]

/-- When every hidden activation of {lean}`A` is {name}`id`, its bias-free realization folds
{name}`Matrix.mulVec` directly across all {lean}`L` layers. -/
theorem realizeWeights_eq_dfoldl_of_activation_eq_id (A : MLPSpec K L)
    (h : ∀ j, A.activation j = id) (w : A.Weights) :
    A.realizeWeights w =
      Fin.dfoldl L (fun i => Fin (A.width i) → K) (fun i => (w i).mulVec) := by
  rw [realizeWeights_eq_dfoldl]
  simp_rw [A.layerActivation_eq_id_of_activation_eq_id h, activation_id, Function.id_comp]

/-- An identity-activation MLP with biases is the {lean}`L`-step fold of its dense affine layers. -/
theorem realize_linear_eq_dfoldl (d : Fin (L + 1) → ℕ) (θ : (linear d : MLPSpec K L).Parameters) :
    (linear d).realize θ =
      Fin.dfoldl L (fun i => Fin ((linear d : MLPSpec K L).width i) → K)
        (fun i => dense (θ i)) :=
  (linear d).realize_eq_dfoldl_of_activation_eq_id (linear_activation d) θ

/-- A bias-free identity-activation MLP is the {lean}`L`-step fold of its linear layers
{name}`Matrix.mulVec`. -/
theorem realizeWeights_linear_eq_dfoldl (d : Fin (L + 1) → ℕ)
    (w : (linear d : MLPSpec K L).Weights) :
    (linear d).realizeWeights w =
      Fin.dfoldl L (fun i => Fin ((linear d : MLPSpec K L).width i) → K)
        (fun i => (w i).mulVec) :=
  (linear d).realizeWeights_eq_dfoldl_of_activation_eq_id (linear_activation d) w

end IteratedComposition

/-! ### Chains of dense and activation layers -/

section LayerChain

variable [NonUnitalNonAssocSemiring K]

/-- The affine realization of an MLP specification is the {name}`chain` whose model at
{forward_lean}`(i : Fin L)` is the composition model of the dense layer and the activation layer of
{lean}`A.layerActivation` at $`i`, after identifying {lean}`A.Parameters` with the chain's
parameters by {lean}`fun (θ : A.Parameters) => (fun i => (θ i, PUnit.unit))`. The activation of the
output layer is the identity. -/
theorem realize_eq_chain (A : MLPSpec K L) :
    A.realize =
      chain (X := fun i => Fin (A.width i) → K)
          (fun i => compose dense (Neuromanifold.activation (A.layerActivation i))) ∘
        Equiv.piCongrRight fun _ => (Equiv.prodPUnit _).symm := by
  funext θ
  simp only [Function.comp_apply, realize_eq_dfoldl, chain_eq_dfoldl, compose_apply,
    Equiv.piCongrRight_apply, Pi.map_apply, Equiv.prodPUnit_symm_apply, activation_def]

/-- The bias-free realization of an MLP specification is the {name}`chain` whose model at
{forward_lean}`(i : Fin L)` is the composition model of the linear layer {name}`Matrix.mulVec` and
the activation layer of {lean}`A.layerActivation` at $`i`, after identifying {lean}`A.Weights` with
the chain's parameters by {lean}`fun (w : A.Weights) => (fun i => (w i, PUnit.unit))`. -/
theorem realizeWeights_eq_chain (A : MLPSpec K L) :
    A.realizeWeights =
      chain (X := fun i => Fin (A.width i) → K)
          (fun i => compose Matrix.mulVec (Neuromanifold.activation (A.layerActivation i))) ∘
        Equiv.piCongrRight fun _ => (Equiv.prodPUnit _).symm := by
  funext w
  simp only [Function.comp_apply, realizeWeights_eq_dfoldl, chain_eq_dfoldl, compose_apply,
    Equiv.piCongrRight_apply, Pi.map_apply, Equiv.prodPUnit_symm_apply, activation_def]

/-- An MLP specification realizes the same functions as the chain of its dense and activation
layers. -/
theorem realizedFunctions_realize_eq_chain (A : MLPSpec K L) :
    realizedFunctions A.realize =
      realizedFunctions (chain (X := fun i => Fin (A.width i) → K)
        (fun i => compose dense (Neuromanifold.activation (A.layerActivation i)))) := by
  rw [realize_eq_chain, realizedFunctions_comp_equiv]

/-- On bias-free parameters, an MLP specification realizes the same functions as the chain of
its linear and activation layers. -/
theorem realizedFunctions_realizeWeights_eq_chain (A : MLPSpec K L) :
    realizedFunctions A.realizeWeights =
      realizedFunctions (chain (X := fun i => Fin (A.width i) → K)
        (fun i => compose Matrix.mulVec (Neuromanifold.activation (A.layerActivation i)))) := by
  rw [realizeWeights_eq_chain, realizedFunctions_comp_equiv]

end LayerChain

/-! ### Monomial specialization -/

/-- Coordinatewise activation by hidden activation {lean}`j` of
{name (full := TauCeti.Neuromanifold.MLPSpec.monomial)}`MLPSpec.monomial` applied to $`d` and $`r`
is the power layer $`\operatorname{powerActivation}(r(j))`. -/
@[simp]
theorem activation_monomial_eq_powerActivation [Monoid K] {ι : Type*} (d : Fin (L + 1) → ℕ)
    (r : Fin (L - 1) → ℕ) (j : Fin (L - 1)) :
    Neuromanifold.activation (ι := ι) ((monomial d r : MLPSpec K L).activation j) =
      powerActivation (r j) := by
  rw [powerActivation_def]
  exact congrArg Neuromanifold.activation (funext (monomial_activation d r j))

section Monomial

variable [Semiring K]

/-- In positive depth $`L + 1`, the last bias-free hidden prefix of
{name (full := TauCeti.Neuromanifold.MLPSpec.monomial)}`MLPSpec.monomial` applied to $`d` and $`r`
folds {lean}`fun (i : Fin L) => powerActivation (r i) () ∘ (w i.castSucc).mulVec` across the
{lean}`L` hidden layers. -/
theorem evalPrefix_zeroBias_monomial_last_castSucc_eq_dfoldl (d : Fin (L + 2) → ℕ) (r : Fin L → ℕ)
    (w : (monomial d r : MLPSpec K (L + 1)).Weights)
    (x : Fin ((monomial d r : MLPSpec K (L + 1)).width 0) → K) :
    (monomial d r).evalPrefix ((monomial d r).zeroBias w) x (Fin.last L).castSucc =
      Fin.dfoldl L (fun i => Fin ((monomial d r : MLPSpec K (L + 1)).width i.castSucc) → K)
        (fun i => powerActivation (r i) () ∘ (w i.castSucc).mulVec) x := by
  simpa only [activation_monomial_eq_powerActivation] using
    (monomial d r).evalPrefix_zeroBias_last_castSucc_eq_dfoldl w x

/-- In positive depth $`L + 1`, the affine realization of
{name (full := TauCeti.Neuromanifold.MLPSpec.monomial)}`MLPSpec.monomial` applied to $`d` and $`r`
composes the output layer {lean}`dense (θ (Fin.last L))` with the {lean}`L`-step fold of
{lean}`fun (i : Fin L) => powerActivation (r i) () ∘ dense (θ i.castSucc)`. -/
theorem realize_monomial_eq_dense_comp_dfoldl (d : Fin (L + 2) → ℕ) (r : Fin L → ℕ)
    (θ : (monomial d r : MLPSpec K (L + 1)).Parameters) :
    (monomial d r).realize θ =
      dense (θ (Fin.last L)) ∘
        Fin.dfoldl L (fun i => Fin ((monomial d r : MLPSpec K (L + 1)).width i.castSucc) → K)
          (fun i => powerActivation (r i) () ∘ dense (θ i.castSucc)) := by
  simpa only [activation_monomial_eq_powerActivation] using
    (monomial d r).realize_succ_eq_dense_comp_dfoldl θ

/-- In positive depth $`L + 1`, the bias-free realization of
{name (full := TauCeti.Neuromanifold.MLPSpec.monomial)}`MLPSpec.monomial` applied to $`d` and $`r`
composes the linear output head {lean}`(w (Fin.last L)).mulVec` with the {lean}`L`-step fold of
{lean}`fun (i : Fin L) => powerActivation (r i) () ∘ (w i.castSucc).mulVec`. For a constant exponent
{forward_lean}`fun _ => r₀`, this is the polynomial network
$`W_{L+1} \circ \sigma_{r_0} \circ \cdots \circ \sigma_{r_0} \circ W_1` of Finkel–Rodriguez–Wu–Yahl,
Definition 1. -/
theorem realizeWeights_monomial_eq_mulVec_comp_dfoldl (d : Fin (L + 2) → ℕ) (r : Fin L → ℕ)
    (w : (monomial d r : MLPSpec K (L + 1)).Weights) :
    (monomial d r).realizeWeights w =
      (w (Fin.last L)).mulVec ∘
        Fin.dfoldl L (fun i => Fin ((monomial d r : MLPSpec K (L + 1)).width i.castSucc) → K)
          (fun i => powerActivation (r i) () ∘ (w i.castSucc).mulVec) := by
  simpa only [activation_monomial_eq_powerActivation] using
    (monomial d r).realizeWeights_succ_eq_mulVec_comp_dfoldl w

end Monomial

/-! ### Realized-function sets -/

section RealizedFunctions

variable [NonUnitalNonAssocSemiring K]

/-- A depth-zero MLP realizes only the identity function. -/
@[simp]
theorem realizedFunctions_realize_depth_zero (A : MLPSpec K 0) :
    realizedFunctions A.realize = {id} := by
  rw [realizedFunctions_unique, funext (A.realize_depth_zero default)]
  rfl

/-- A depth-zero bias-free MLP realizes only the identity function. -/
@[simp]
theorem realizedFunctions_realizeWeights_depth_zero (A : MLPSpec K 0) :
    realizedFunctions A.realizeWeights = {id} := by
  rw [realizedFunctions_unique, funext (A.realizeWeights_depth_zero default)]
  rfl

/-- The affine neuromanifold of {lean}`A : MLPSpec K (L + 1)` consists of the composites
$`g \circ \operatorname{activation}(\operatorname{layerActivation}(A, 0)) \circ f` with $`f` a dense
affine layer and $`g` realized by {lean}`A.tail`. -/
theorem realizedFunctions_realize_succ (A : MLPSpec K (L + 1)) :
    realizedFunctions A.realize =
      Set.image2 (fun f g => g ∘ Neuromanifold.activation (A.layerActivation 0) () ∘ f)
        (realizedFunctions dense) (realizedFunctions A.tail.realize) :=
  realizedFunctions_eq_image2_of_equiv (Fin.consEquiv _).symm _ A.realize_cons

/-- The bias-free neuromanifold of {lean}`A : MLPSpec K (L + 1)` consists of the composites
$`g \circ \operatorname{activation}(\operatorname{layerActivation}(A, 0)) \circ f` with $`f` a
linear layer {name}`Matrix.mulVec` and $`g` realized by {lean}`A.tail` on bias-free parameters. -/
theorem realizedFunctions_realizeWeights_succ (A : MLPSpec K (L + 1)) :
    realizedFunctions A.realizeWeights =
      Set.image2 (fun f g => g ∘ Neuromanifold.activation (A.layerActivation 0) () ∘ f)
        (realizedFunctions Matrix.mulVec) (realizedFunctions A.tail.realizeWeights) :=
  realizedFunctions_eq_image2_of_equiv (Fin.consEquiv _).symm _ A.realizeWeights_cons

/-- A one-layer MLP has the same neuromanifold as {name}`dense`. -/
@[simp]
theorem realizedFunctions_realize_depth_one (A : MLPSpec K 1) :
    realizedFunctions A.realize = realizedFunctions dense := by
  let e : A.Parameters ≃ Matrix (Fin (A.width 1)) (Fin (A.width 0)) K × (Fin (A.width 1) → K) :=
    Equiv.piUnique _
  have h : A.realize = dense ∘ e := funext A.realize_depth_one_eq_dense
  simpa only [realizedFunctions_def, h] using e.surjective.range_comp dense

/-- A one-layer bias-free MLP has the same neuromanifold as {name}`Matrix.mulVec`. -/
@[simp]
theorem realizedFunctions_realizeWeights_depth_one (A : MLPSpec K 1) :
    realizedFunctions A.realizeWeights = realizedFunctions Matrix.mulVec := by
  let e : A.Weights ≃ Matrix (Fin (A.width 1)) (Fin (A.width 0)) K := Equiv.piUnique _
  have h : A.realizeWeights = Matrix.mulVec ∘ e :=
    funext fun w => funext (A.realizeWeights_depth_one w)
  simpa only [realizedFunctions_def, h] using e.surjective.range_comp Matrix.mulVec

/-- In depth at least two, the affine neuromanifold splits off the first hidden layer
$`\operatorname{activation}(\operatorname{activation}(A, 0)) \circ \operatorname{dense}`. -/
theorem realizedFunctions_realize_succ_succ (A : MLPSpec K (L + 2)) :
    realizedFunctions A.realize =
      Set.image2 (fun f g => g ∘ Neuromanifold.activation (A.activation (0 : Fin (L + 1))) () ∘ f)
        (realizedFunctions dense) (realizedFunctions A.tail.realize) := by
  have h0 : A.layerActivation 0 = A.activation (0 : Fin (L + 1)) :=
    A.layerActivation_castSucc (0 : Fin (L + 1))
  rw [realizedFunctions_realize_succ]
  simp_rw [h0]
  rfl

/-- In depth at least two, the bias-free neuromanifold splits off the first hidden layer
$`\operatorname{activation}(\operatorname{activation}(A, 0)) \circ \operatorname{mulVec}`. -/
theorem realizedFunctions_realizeWeights_succ_succ (A : MLPSpec K (L + 2)) :
    realizedFunctions A.realizeWeights =
      Set.image2 (fun f g => g ∘ Neuromanifold.activation (A.activation (0 : Fin (L + 1))) () ∘ f)
        (realizedFunctions Matrix.mulVec) (realizedFunctions A.tail.realizeWeights) := by
  have h0 : A.layerActivation 0 = A.activation (0 : Fin (L + 1)) :=
    A.layerActivation_castSucc (0 : Fin (L + 1))
  rw [realizedFunctions_realizeWeights_succ]
  simp_rw [h0]
  rfl

end RealizedFunctions

/-- In depth $`L + 2`, the affine neuromanifold of
{name (full := TauCeti.Neuromanifold.MLPSpec.monomial)}`MLPSpec.monomial` applied to $`d` and $`r`
consists of the composites $`g \circ \operatorname{powerActivation}(r(0)) \circ f` of a dense affine
layer $`f` and a function $`g` realized by {lean}`(monomial d r : MLPSpec K (L + 2)).tail`. -/
theorem realizedFunctions_realize_monomial_succ_succ [Semiring K] (d : Fin (L + 3) → ℕ)
    (r : Fin (L + 1) → ℕ) :
    realizedFunctions (monomial d r : MLPSpec K (L + 2)).realize =
      Set.image2 (fun f g => g ∘ powerActivation (r 0) () ∘ f)
        (realizedFunctions dense)
        (realizedFunctions (monomial d r : MLPSpec K (L + 2)).tail.realize) := by
  simpa only [activation_monomial_eq_powerActivation] using
    (monomial d r : MLPSpec K (L + 2)).realizedFunctions_realize_succ_succ

/-- In depth $`L + 2`, the bias-free neuromanifold of
{name (full := TauCeti.Neuromanifold.MLPSpec.monomial)}`MLPSpec.monomial` applied to $`d` and $`r`
consists of the composites $`g \circ \operatorname{powerActivation}(r(0)) \circ f` of a linear layer
$`f` and a function $`g` realized by {lean}`(monomial d r : MLPSpec K (L + 2)).tail` on bias-free
parameters. -/
theorem realizedFunctions_realizeWeights_monomial_succ_succ [Semiring K] (d : Fin (L + 3) → ℕ)
    (r : Fin (L + 1) → ℕ) :
    realizedFunctions (monomial d r : MLPSpec K (L + 2)).realizeWeights =
      Set.image2 (fun f g => g ∘ powerActivation (r 0) () ∘ f)
        (realizedFunctions Matrix.mulVec)
        (realizedFunctions (monomial d r : MLPSpec K (L + 2)).tail.realizeWeights) := by
  simpa only [activation_monomial_eq_powerActivation] using
    (monomial d r : MLPSpec K (L + 2)).realizedFunctions_realizeWeights_succ_succ

end MLPSpec

end TauCeti.Neuromanifold
