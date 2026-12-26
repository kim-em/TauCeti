/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

import TauCeti.Combinatorics.Optimization.QuadraticBinary.Exp
import TauCeti.Probability.Distributions.Bernoulli.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricted Boltzmann machines: energy, free energy and the conditional laws

A restricted Boltzmann machine with visible units $`\iota` and hidden units $`\kappa` has binary
configurations $`v : \iota \to \mathrm{Bool}` and $`h : \kappa \to \mathrm{Bool}`, read as
$`\{0, 1\}` vectors through {name}`TauCeti.bit`, and the energy
$`E(v, h) = -\sum_i \sum_j W(i, j) h(i) v(j) - \sum_j b(j) v(j) - \sum_i c(i) h(i)`, with weights
$`W`, visible biases $`b` and hidden biases $`c`; there is no coupling inside a layer. All
parameters form one vector of the Euclidean space
{forward_lean (ns := TauCeti.RestrictedBoltzmannMachine)}`Params ι κ` indexed by
$`(\kappa \times \iota) \oplus \iota \oplus \kappa`. The machine's joint law is proportional to
$`\exp (-E(v, h))`.

Because the energy is affine in each layer separately, it can be written as
$`-\left(\sum_j b(j) v(j)\right) - \sum_i h(i) \cdot \operatorname{hiddenField}(\theta, v, i)`,
where $`\operatorname{hiddenField}(\theta, v, i) = c(i) + \sum_j W(i, j) v(j)` is the input of
hidden unit $`i`, and symmetrically with
$`\operatorname{visibleField}(\theta, h, j) = b(j) + \sum_i W(i, j) h(i)`. Hence, for a fixed
visible configuration, the weights $`\exp (-E(v, h))` factor over the hidden units, and normalising
each factor shows that the hidden units are independent given $`v`, unit $`i` being on with
probability $`\operatorname{sigmoid}(\operatorname{hiddenField}(\theta, v, i))`; symmetrically for
the visible units given $`h`. This file defines these two conditional laws as the kernels
$`\operatorname{hiddenKernel}(\theta)` and $`\operatorname{visibleKernel}(\theta)` (products of
Bernoulli laws) and identifies their masses with the normalised weights,
$`\operatorname{hiddenKernel}(\theta, v)(\{h\}) = \exp(-E(v, h)) / \sum_{h'} \exp(-E(v, h'))` and
symmetrically. Summing the weights over the hidden layer gives the free energy:
$`\sum_h \exp(-E(v, h)) = \exp(-\operatorname{freeEnergy}(\theta, v))`, with
$`\operatorname{freeEnergy}(\theta, v) = -\sum_j b(j) v(j) - \sum_i \log(1 + \exp(\operatorname{hiddenField}(\theta, v, i)))`.

## Main definitions

* {forward}`TauCeti.RestrictedBoltzmannMachine.Params`: the parameter space.
* {forward}`TauCeti.RestrictedBoltzmannMachine.energy`: the energy of a pair of configurations.
* {forward}`TauCeti.RestrictedBoltzmannMachine.suffStat`: the sufficient statistic, with
  $`\operatorname{energy}(\theta, v, h) = -\langle \theta, \operatorname{suffStat}(v, h) \rangle`.
* {forward}`TauCeti.RestrictedBoltzmannMachine.hiddenField`,
  {forward}`TauCeti.RestrictedBoltzmannMachine.visibleField`: the inputs of the units of one layer
  given the other layer.
* {forward}`TauCeti.RestrictedBoltzmannMachine.hiddenKernel`,
  {forward}`TauCeti.RestrictedBoltzmannMachine.visibleKernel`: the conditional laws of one layer
  given the other, as Markov kernels.
* {forward}`TauCeti.RestrictedBoltzmannMachine.freeEnergy`: the free energy of a visible
  configuration.

## Main results

* {forward}`TauCeti.RestrictedBoltzmannMachine.energy_eq_neg_inner_suffStat`: the energy is linear
  in the parameters.
* {forward}`TauCeti.RestrictedBoltzmannMachine.hiddenKernel_real_singleton`,
  {forward}`TauCeti.RestrictedBoltzmannMachine.hiddenKernel_real_setOf_eq_true`: the mass of a
  hidden configuration is
  $`\prod_i \operatorname{sigmoid}(\pm \operatorname{hiddenField}(\theta, v, i))`, and unit $`i` is
  on with probability $`\operatorname{sigmoid}(\operatorname{hiddenField}(\theta, v, i))`; similarly
  for {forward (full := TauCeti.RestrictedBoltzmannMachine.visibleKernel)}`visibleKernel`.
* {forward}`TauCeti.RestrictedBoltzmannMachine.hiddenKernel_real_singleton_eq_exp_div`,
  {forward}`TauCeti.RestrictedBoltzmannMachine.visibleKernel_real_singleton_eq_exp_div`: the kernels
  are the normalised Boltzmann weights of one layer with the other layer fixed.
* {forward}`TauCeti.RestrictedBoltzmannMachine.sum_exp_neg_energy_eq_exp_neg_freeEnergy`: the hidden
  layer sums out to the free energy.

## References

* A. Fischer and C. Igel, _Training restricted Boltzmann machines: an introduction_, Pattern
  Recognition *47* (2014), 25–39, eqs. (18)–(25).
* N. Le Roux and Y. Bengio, *Representational power of restricted Boltzmann machines and deep
  belief networks*, Neural Computation *20* (2008), 1631–1649, §1.1.1.

Prior formalization: M. Cipollina, M. Karatarakis and F. Wiedijk, *Formalized Hopfield Networks and
Boltzmann Machines*, LPAR-26, EPiC Series in Computing *112* (2026), 250–270, doi:10.29007/25fj,
arXiv:2512.07766, with the Lean 4 repository
[mkaratarakis/HNBM](https://github.com/mkaratarakis/HNBM). That development treats fully connected
Boltzmann machines; its parameter space
$`\Theta(U) = \operatorname{EuclideanSpace}(\mathbb{R}, U \times U \oplus U)` has the shape of
{forward_lean (ns := TauCeti.RestrictedBoltzmannMachine)}`Params ι κ` here, a Euclidean space
indexed by a sum type of weights and biases.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.RestrictedBoltzmannMachine

/-- The parameters of a restricted Boltzmann machine with visible units {lean}`ι` and hidden units
{lean}`κ`: the weight between hidden unit $`i` and visible unit $`j` is the coordinate
{forward_lean}`Sum.inl (i, j)`, the bias of visible unit $`j` is {forward_lean}`Sum.inr (Sum.inl j)`
and the bias of hidden unit $`i` is {forward_lean}`Sum.inr (Sum.inr i)`. -/
abbrev Params (ι κ : Type*) : Type _ :=
  EuclideanSpace ℝ ((κ × ι) ⊕ ι ⊕ κ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The energy and the fields -/

/-- The energy $`E(v, h) = -\sum_i \sum_j W(i, j) h(i) v(j) - \sum_j b(j) v(j) - \sum_i c(i) h(i)`
of a visible configuration {lean}`v` and a hidden configuration {lean}`h`. -/
def energy (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) : ℝ :=
  -(∑ i, ∑ j, θ (Sum.inl (i, j)) * bit h i * bit v j) - ∑ j, θ (Sum.inr (Sum.inl j)) * bit v j
    - ∑ i, θ (Sum.inr (Sum.inr i)) * bit h i

/-- The sufficient statistic of a pair of configurations: $`h(i) \cdot v(j)` at the weight
{forward_lean}`Sum.inl (i, j)`, $`v(j)` at the visible bias of $`j` and $`h(i)` at the hidden bias
of $`i`. -/
def suffStat (v : ι → Bool) (h : κ → Bool) : Params ι κ :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ bit h p.1 * bit v p.2) (Sum.elim (bit v) (bit h)))

/-- The input $`c(i) + \sum_j W(i, j) v(j)` of hidden unit {lean}`i` given the visible configuration
{lean}`v`. -/
def hiddenField (θ : Params ι κ) (v : ι → Bool) (i : κ) : ℝ :=
  θ (Sum.inr (Sum.inr i)) + ∑ j, θ (Sum.inl (i, j)) * bit v j

/-- The input $`b(j) + \sum_i W(i, j) h(i)` of visible unit {lean}`j` given the hidden configuration
{lean}`h`. -/
def visibleField (θ : Params ι κ) (h : κ → Bool) (j : ι) : ℝ :=
  θ (Sum.inr (Sum.inl j)) + ∑ i, θ (Sum.inl (i, j)) * bit h i

/-- The free energy
$`F(v) = -\sum_j b(j) v(j) - \sum_i \log(1 + \exp(\operatorname{hiddenField}(\theta, v, i)))` of a
visible configuration: $`\exp (-F(v))` is the total weight $`\sum_h \exp(-E(v, h))` of {lean}`v`
({forward}`sum_exp_neg_energy_eq_exp_neg_freeEnergy`). -/
def freeEnergy (θ : Params ι κ) (v : ι → Bool) : ℝ :=
  -(∑ j, θ (Sum.inr (Sum.inl j)) * bit v j) - ∑ i, log (1 + exp (hiddenField θ v i))

theorem energy_def (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    energy θ v h = -(∑ i, ∑ j, θ (Sum.inl (i, j)) * bit h i * bit v j)
      - ∑ j, θ (Sum.inr (Sum.inl j)) * bit v j - ∑ i, θ (Sum.inr (Sum.inr i)) * bit h i :=
  (rfl)

omit [Fintype κ] in
theorem hiddenField_def (θ : Params ι κ) (v : ι → Bool) (i : κ) :
    hiddenField θ v i = θ (Sum.inr (Sum.inr i)) + ∑ j, θ (Sum.inl (i, j)) * bit v j :=
  (rfl)

omit [Fintype ι] in
theorem visibleField_def (θ : Params ι κ) (h : κ → Bool) (j : ι) :
    visibleField θ h j = θ (Sum.inr (Sum.inl j)) + ∑ i, θ (Sum.inl (i, j)) * bit h i :=
  (rfl)

theorem freeEnergy_def (θ : Params ι κ) (v : ι → Bool) :
    freeEnergy θ v =
      -(∑ j, θ (Sum.inr (Sum.inl j)) * bit v j) - ∑ i, log (1 + exp (hiddenField θ v i)) :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem suffStat_inl (v : ι → Bool) (h : κ → Bool) (i : κ) (j : ι) :
    suffStat v h (Sum.inl (i, j)) = bit h i * bit v j :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem suffStat_inr_inl (v : ι → Bool) (h : κ → Bool) (j : ι) :
    suffStat v h (Sum.inr (Sum.inl j)) = bit v j :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem suffStat_inr_inr (v : ι → Bool) (h : κ → Bool) (i : κ) :
    suffStat v h (Sum.inr (Sum.inr i)) = bit h i :=
  (rfl)

/-- The energy is minus the inner product of the parameters with the sufficient statistic, so the
Boltzmann weight $`\exp (-E(v, h))` is {lean}`exp (inner ℝ θ (suffStat v h))`, exponential-linear in
the parameters. -/
theorem energy_eq_neg_inner_suffStat (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    energy θ v h = -inner ℝ θ (suffStat v h) := by
  simp only [energy_def, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    suffStat_inl, suffStat_inr_inl, suffStat_inr_inr, RCLike.inner_apply, conj_trivial]
  simp only [mul_assoc, mul_comm]
  ring

/-- With the visible configuration fixed, the energy is affine in the hidden units, with
coefficients the hidden fields. -/
theorem energy_eq_sub_sum_bit_mul_hiddenField (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    energy θ v h =
      -(∑ j, θ (Sum.inr (Sum.inl j)) * bit v j) - ∑ i, bit h i * hiddenField θ v i := by
  simp only [energy_def, hiddenField_def, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [mul_comm, mul_left_comm]
  ring

/-- With the hidden configuration fixed, the energy is affine in the visible units, with
coefficients the visible fields. -/
theorem energy_eq_sub_sum_bit_mul_visibleField (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    energy θ v h =
      -(∑ i, θ (Sum.inr (Sum.inr i)) * bit h i) - ∑ j, bit v j * visibleField θ h j := by
  simp only [energy_def, visibleField_def, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ θ (Sum.inl (i, j)) * bit h i * bit v j)]
  simp only [mul_comm]
  ring

omit [Fintype ι] in
/-- Switching on a hidden unit {lean}`i` that is off adds the weight $`W(i, j)` to the field of
every visible unit {lean}`j`. -/
theorem visibleField_update_true [DecidableEq κ] (θ : Params ι κ) {h : κ → Bool} {i : κ}
    (hi : h i = false) (j : ι) :
    visibleField θ (Function.update h i true) j = visibleField θ h j + θ (Sum.inl (i, j)) := by
  have hbit (k : κ) : bit (Function.update h i true) k = bit h k + if k = i then 1 else 0 := by
    rcases eq_or_ne k i with rfl | hk
    · simp [hi]
    · simp [bit_def, hk]
  simp only [visibleField_def, hbit, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_assoc]

/-! ### Summing out one layer -/

/-- Summing the Boltzmann weights over the hidden layer: $`\sum_h \exp(-E(v, h))` is
$`\exp\left(\sum_j b(j) v(j)\right)` times {lean}`∏ i, (1 + exp (hiddenField θ v i))`. -/
theorem sum_exp_neg_energy_eq_mul_prod_hiddenField [DecidableEq κ] (θ : Params ι κ)
    (v : ι → Bool) :
    ∑ h, exp (-energy θ v h) =
      exp (∑ j, θ (Sum.inr (Sum.inl j)) * bit v j) * ∏ i, (1 + exp (hiddenField θ v i)) := by
  simp_rw [energy_eq_sub_sum_bit_mul_hiddenField, neg_sub, sub_neg_eq_add, exp_add,
    ← Finset.sum_mul, ← sum_exp_sum_bit_mul, mul_comm]

/-- Summing the Boltzmann weights over the visible layer: $`\sum_v \exp(-E(v, h))` is
$`\exp\left(\sum_i c(i) h(i)\right)` times {lean}`∏ j, (1 + exp (visibleField θ h j))`. -/
theorem sum_exp_neg_energy_eq_mul_prod_visibleField [DecidableEq ι] (θ : Params ι κ)
    (h : κ → Bool) :
    ∑ v, exp (-energy θ v h) =
      exp (∑ i, θ (Sum.inr (Sum.inr i)) * bit h i) * ∏ j, (1 + exp (visibleField θ h j)) := by
  simp_rw [energy_eq_sub_sum_bit_mul_visibleField, neg_sub, sub_neg_eq_add, exp_add,
    ← Finset.sum_mul, ← sum_exp_sum_bit_mul, mul_comm]

/-- The hidden layer sums out to the free energy: $`\sum_h \exp(-E(v, h)) = \exp(-F(v))`. -/
theorem sum_exp_neg_energy_eq_exp_neg_freeEnergy [DecidableEq κ] (θ : Params ι κ)
    (v : ι → Bool) :
    ∑ h, exp (-energy θ v h) = exp (-freeEnergy θ v) := by
  have hprod :
      ∏ i, (1 + exp (hiddenField θ v i)) = exp (∑ i, log (1 + exp (hiddenField θ v i))) := by
    rw [exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ (exp_log (by positivity)).symm
  rw [sum_exp_neg_energy_eq_mul_prod_hiddenField, hprod, ← exp_add, freeEnergy_def]
  congr 1
  ring

/-! ### The conditional laws -/

/-- The conditional law of the hidden layer given the visible configuration $`v`: the hidden units
are independent, unit $`i` being on with probability
$`\operatorname{sigmoid}(\operatorname{hiddenField}(\theta, v, i))`. -/
def hiddenKernel (θ : Params ι κ) : Kernel (ι → Bool) (κ → Bool) :=
  Kernel.ofFunOfCountable fun v ↦
    Measure.pi fun i ↦ bernoulliMeasure true false (unitInterval.sigmoid (hiddenField θ v i))

/-- The conditional law of the visible layer given the hidden configuration $`h`: the visible units
are independent, unit $`j` being on with probability
$`\operatorname{sigmoid}(\operatorname{visibleField}(\theta, h, j))`. -/
def visibleKernel (θ : Params ι κ) : Kernel (κ → Bool) (ι → Bool) :=
  Kernel.ofFunOfCountable fun h ↦
    Measure.pi fun j ↦ bernoulliMeasure true false (unitInterval.sigmoid (visibleField θ h j))

theorem hiddenKernel_apply (θ : Params ι κ) (v : ι → Bool) :
    hiddenKernel θ v =
      Measure.pi fun i ↦ bernoulliMeasure true false (unitInterval.sigmoid (hiddenField θ v i)) :=
  (rfl)

theorem visibleKernel_apply (θ : Params ι κ) (h : κ → Bool) :
    visibleKernel θ h =
      Measure.pi fun j ↦ bernoulliMeasure true false (unitInterval.sigmoid (visibleField θ h j)) :=
  (rfl)

instance (θ : Params ι κ) : IsMarkovKernel (hiddenKernel θ) :=
  ⟨fun v ↦ by rw [hiddenKernel_apply]; infer_instance⟩

instance (θ : Params ι κ) : IsMarkovKernel (visibleKernel θ) :=
  ⟨fun h ↦ by rw [visibleKernel_apply]; infer_instance⟩

/-- Given {lean}`v`, the hidden configuration {lean}`h` has probability
$`\prod_i \operatorname{sigmoid}(\pm \operatorname{hiddenField}(\theta, v, i))`, with sign $`+`
where $`h(i)` is true. -/
theorem hiddenKernel_real_singleton (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    (hiddenKernel θ v).real {h} =
      ∏ i, sigmoid (if h i then hiddenField θ v i else -hiddenField θ v i) := by
  simp only [measureReal_def, hiddenKernel_apply, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦
    Probability.measureReal_bernoulliMeasure_sigmoid_singleton _ _

/-- Given {lean}`h`, the visible configuration {lean}`v` has probability
$`\prod_j \operatorname{sigmoid}(\pm \operatorname{visibleField}(\theta, h, j))`, with sign $`+`
where $`v(j)` is true. -/
theorem visibleKernel_real_singleton (θ : Params ι κ) (h : κ → Bool) (v : ι → Bool) :
    (visibleKernel θ h).real {v} =
      ∏ j, sigmoid (if v j then visibleField θ h j else -visibleField θ h j) := by
  simp only [measureReal_def, visibleKernel_apply, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    Probability.measureReal_bernoulliMeasure_sigmoid_singleton _ _

/-- Given {lean}`v`, every hidden configuration has positive conditional probability. -/
theorem hiddenKernel_singleton_pos (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    0 < hiddenKernel θ v {h} := by
  have hpos : 0 < (hiddenKernel θ v).real {h} := by
    rw [hiddenKernel_real_singleton]
    exact Finset.prod_pos fun i _ ↦ sigmoid_pos _
  exact (ENNReal.toReal_pos_iff.1 hpos).1

/-- Given {lean}`h`, every visible configuration has positive conditional probability. -/
theorem visibleKernel_singleton_pos (θ : Params ι κ) (h : κ → Bool) (v : ι → Bool) :
    0 < visibleKernel θ h {v} := by
  have hpos : 0 < (visibleKernel θ h).real {v} := by
    rw [visibleKernel_real_singleton]
    exact Finset.prod_pos fun j _ ↦ sigmoid_pos _
  exact (ENNReal.toReal_pos_iff.1 hpos).1

/-- Given {lean}`v`, hidden unit {lean}`i` is on with probability
{lean}`sigmoid (hiddenField θ v i)`. -/
theorem hiddenKernel_real_setOf_eq_true (θ : Params ι κ) (v : ι → Bool) (i : κ) :
    (hiddenKernel θ v).real {h | h i = true} = sigmoid (hiddenField θ v i) := by
  rw [hiddenKernel_apply, Probability.measureReal_pi_bernoulliMeasure_eval_eq_true]
  simp [unitInterval.sigmoid]

/-- Given {lean}`h`, visible unit {lean}`j` is on with probability
{lean}`sigmoid (visibleField θ h j)`. -/
theorem visibleKernel_real_setOf_eq_true (θ : Params ι κ) (h : κ → Bool) (j : ι) :
    (visibleKernel θ h).real {v | v j = true} = sigmoid (visibleField θ h j) := by
  rw [visibleKernel_apply, Probability.measureReal_pi_bernoulliMeasure_eval_eq_true]
  simp [unitInterval.sigmoid]

/-- The conditional law of the hidden layer is the normalised Boltzmann weight with {lean}`v` fixed:
$`\operatorname{hiddenKernel}(\theta, v)(\{h\}) = \exp(-E(v, h)) / \sum_{h'} \exp(-E(v, h'))`. -/
theorem hiddenKernel_real_singleton_eq_exp_div [DecidableEq κ] (θ : Params ι κ) (v : ι → Bool)
    (h : κ → Bool) :
    (hiddenKernel θ v).real {h} = exp (-energy θ v h) / ∑ h', exp (-energy θ v h') := by
  rw [hiddenKernel_real_singleton, prod_sigmoid_ite_eq_exp_div,
    sum_exp_neg_energy_eq_mul_prod_hiddenField, energy_eq_sub_sum_bit_mul_hiddenField]
  have : ∏ i, (1 + exp (hiddenField θ v i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity
  rw [neg_sub, sub_neg_eq_add, exp_add]
  field_simp

/-- The conditional law of the visible layer is the normalised Boltzmann weight with {lean}`h`
fixed:
$`\operatorname{visibleKernel}(\theta, h)(\{v\}) = \exp(-E(v, h)) / \sum_{v'} \exp(-E(v', h))`. -/
theorem visibleKernel_real_singleton_eq_exp_div [DecidableEq ι] (θ : Params ι κ) (h : κ → Bool)
    (v : ι → Bool) :
    (visibleKernel θ h).real {v} = exp (-energy θ v h) / ∑ v', exp (-energy θ v' h) := by
  rw [visibleKernel_real_singleton, prod_sigmoid_ite_eq_exp_div,
    sum_exp_neg_energy_eq_mul_prod_visibleField, energy_eq_sub_sum_bit_mul_visibleField]
  have : ∏ j, (1 + exp (visibleField θ h j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦ by positivity
  rw [neg_sub, sub_neg_eq_add, exp_add]
  field_simp

end TauCeti.RestrictedBoltzmannMachine
