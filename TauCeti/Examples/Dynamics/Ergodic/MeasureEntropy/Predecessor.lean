/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Predecessor
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import TauCeti.Probability.Process.Tail.Basic
import TauCeti.InformationTheory.CondExpPartitionEntropy.Kernel
import TauCeti.Probability.Independence.InfinitePi
import scripts.DocRoles

set_option doc.verso true

/-!
# Worked examples: conditional laws of predecessors

For a measure-preserving map $`T` of a standard Borel probability space $`(X, \mu)`, the conditional
law of a point given its image is the kernel
$`K = \operatorname{condDistrib}(\operatorname{id}, T, \mu)`, characterized by
$`\operatorname{map}(T, \mu) \otimes_m K = \operatorname{map}(x \mapsto (T(x), x), \mu)`. The
entropy of a label given $`T^{-1}\mathfrak{B}` is the average of its entropies under the fibre laws
$`K(y)` ({name}`TauCeti.condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib`), and
uniform fibres of $`d` points give $`\log d \le h_{\mu}(T)`
({name}`TauCeti.ofReal_log_le_measureEntropy_of_ae_condDistrib`).

* *The identity on two equiprobable points.* $`K y = \delta_y`, so the fibre entropy and the entropy
  rate of the identity label are $`0`. The constant kernel $`K y = \mu` reconstructs the product
  measure, which gives the off-diagonal cell {lean}`({(false, true)} : Set (Bool × Bool))` mass
  $`1/4`, so it fails the graph reconstruction identity.
* *A constant map.* For $`T` constant {name}`false` and $`\mu = \delta_{\mathrm{false}}` on
  {name}`Bool`, the graph law is $`\delta_{(\mathrm{false}, \mathrm{false})}` and
  $`K(\mathrm{false}) = \delta_{\mathrm{false}}`. Every kernel $`\eta` with
  $`\eta(\mathrm{false}) = \delta_{\mathrm{false}}` reconstructs the graph law, whatever
  $`\eta(\mathrm{true})` is: the fibre over {name}`true` is empty and {name}`true` is a null point
  of $`\operatorname{map}(T, \mu)`, so concentration on fibres can only hold almost everywhere.
* *The one-sided fair shift.* The predecessors of $`y` are {forward_lean}`Stream'.cons false y` and
  {forward_lean}`Stream'.cons true y`, each of weight $`1/2`
  ({forward (full := TauCeti.MeasureEntropyExamples.fairBernoulliPredecessorKernel)}`fairBernoulliPredecessorKernel`).
  The map is not invertible. The first-symbol label is a fair bit under every fibre law, so it has
  entropy $`\log 2` given $`\operatorname{shift}^{-1}\mathfrak{B}`, equal to its entropy rate.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-! ## The identity on two equiprobable points -/

/-- For the identity on two equiprobable points, the conditional law of a point given its image
is almost everywhere the Dirac mass at the image. -/
theorem condDistrib_id_fairBit :
    condDistrib id (id : Bool → Bool) fairBit =ᵐ[fairBit] Kernel.id := by
  simpa using condDistrib_self (μ := fairBit) (Y := (id : Bool → Bool)) aemeasurable_id

/-- For the identity on two equiprobable points, the identity label has entropy $`0` given the
predecessor σ-algebra: every fibre law is a Dirac mass. -/
theorem condExpCountablePartitionEntropy_comap_id_fairBit :
    condExpCountablePartitionEntropy fairBit
      (MeasurableSpace.comap (id : Bool → Bool) inferInstance) (id : Bool → Bool) = 0 := by
  rw [condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib measurable_id measurable_id,
    Measure.map_id, lintegral_congr_ae (condDistrib_id_fairBit.mono fun y hy ↦ by
      rw [hy, Kernel.id_apply, countablePartitionEntropy_dirac])]
  simp

/-- For the identity on two equiprobable points, the identity label has entropy rate $`0`. -/
theorem partitionEntropyRate_id_fairBit : partitionEntropyRate fairBit id (id : Bool → Bool) = 0 :=
  partitionEntropyRate_id (by simp [countablePartitionEntropy_fairBit_id])

/-- For the identity on two equiprobable points, the constant kernel
{lean}`fun (y : Bool) ↦ fairBit` reconstructs the product measure, which differs from the graph law:
it gives {lean}`({(false, true)} : Set (Bool × Bool))` mass $`1/4`. -/
theorem compProd_const_fairBit_ne :
    fairBit ⊗ₘ Kernel.const Bool fairBit ≠ fairBit.map fun x ↦ (id x, x) := by
  intro h
  have h₁ := congrArg (fun ν : Measure (Bool × Bool) ↦ ν ({false} ×ˢ {true})) h
  simp only [Measure.compProd_const, Measure.prod_prod, fairBit_singleton] at h₁
  have h₂ : (fun x : Bool ↦ (id x, x)) ⁻¹' ({false} ×ˢ {true}) = ∅ := by
    ext x
    cases x <;> simp
  rw [Measure.map_apply (by fun_prop) (by measurability), h₂] at h₁
  simp at h₁

/-! ### A constant map -/

/-- For $`T` constant {name}`false` and $`\mu = \delta_{\mathrm{false}}` on {name}`Bool`, every
kernel {lean}`η` with $`\eta(\mathrm{false}) = \delta_{\mathrm{false}}` reconstructs the graph law
$`\delta_{(\mathrm{false}, \mathrm{false})}`; its value at the null point {name}`true`, whose fibre
is empty, is arbitrary. -/
theorem compProd_eq_map_const_false {η : Kernel Bool Bool} [IsSFiniteKernel η]
    (hη : η false = Measure.dirac false) :
    (Measure.dirac false).map (fun _ : Bool ↦ false) ⊗ₘ η =
      (Measure.dirac false).map fun x : Bool ↦ (false, x) := by
  ext s hs
  rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_compProd_apply s, hη,
    Measure.map_apply (by fun_prop) hs]

/-- For $`T` constant {name}`false` and $`\mu = \delta_{\mathrm{false}}` on {name}`Bool`, the
conditional law of a point given its image {name}`false` is $`\delta_{\mathrm{false}}`. -/
theorem condDistrib_const_false_apply_false :
    condDistrib id (fun _ : Bool ↦ false) (Measure.dirac false) false = Measure.dirac false := by
  ext s
  rw [condDistrib_apply_of_ne_zero measurable_const measurable_id false (by simp)]
  by_cases h : false ∈ s <;> simp [h]

/-- For $`T` constant {name}`false` on {name}`Bool`, the fibre over {name}`true` is empty. -/
theorem preimage_const_false_true : (fun _ : Bool ↦ false) ⁻¹' {true} = ∅ := by
  simp

/-- For $`T` constant {name}`false` and $`\mu = \delta_{\mathrm{false}}` on {name}`Bool`, two
kernels that differ at {name}`true` both reconstruct the graph law. -/
theorem exists_ne_compProd_eq_map_const_false :
    ∃ η₁ η₂ : Kernel Bool Bool, η₁ true ≠ η₂ true ∧
      (Measure.dirac false).map (fun _ : Bool ↦ false) ⊗ₘ η₁ =
        (Measure.dirac false).map (fun x : Bool ↦ (false, x)) ∧
      (Measure.dirac false).map (fun _ : Bool ↦ false) ⊗ₘ η₂ =
        (Measure.dirac false).map (fun x : Bool ↦ (false, x)) := by
  refine ⟨Kernel.id, Kernel.const Bool (Measure.dirac false), ?_,
    compProd_eq_map_const_false (Kernel.id_apply _), compProd_eq_map_const_false
      (Kernel.const_apply _ _)⟩
  rw [Kernel.id_apply, Kernel.const_apply]
  intro h
  simpa using congrArg (fun ν : Measure Bool ↦ ν {true}) h

/-! ### The one-sided fair shift -/

/-- The conditional law of the predecessors of a path $`y` under the one-sided fair shift: the two
paths {forward_lean}`Stream'.cons false y` and {forward_lean}`Stream'.cons true y`, each with weight
$`1/2`. -/
noncomputable def fairBernoulliPredecessorKernel : Kernel (ℕ → Bool) (ℕ → Bool) :=
  (Kernel.const (ℕ → Bool) fairBit ×ₖ Kernel.id).map (processCons Prod.fst Prod.snd)

/-- The predecessor law of {lean}`y` under the one-sided fair shift is the image of the fair bit
under {lean}`fun (b : Bool) ↦ Stream'.cons b y`, written as
{forward_lean}`processCons Prod.fst Prod.snd (b, y)`. -/
theorem fairBernoulliPredecessorKernel_apply (y : ℕ → Bool) :
    fairBernoulliPredecessorKernel y =
      fairBit.map fun b ↦ processCons Prod.fst Prod.snd (b, y) := by
  rw [fairBernoulliPredecessorKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
    Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The predecessor kernel of the one-sided fair shift is a Markov kernel. -/
instance instIsMarkovKernelFairBernoulliPredecessorKernel :
    IsMarkovKernel fairBernoulliPredecessorKernel := by
  rw [fairBernoulliPredecessorKernel]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Under the fair Bernoulli law, the first bit and the shifted path are independent, with laws
{name}`fairBit` and {name}`fairBernoulli`. -/
theorem map_coordZero_shift_fairBernoulli :
    fairBernoulli.map (fun x ↦ (x 0, shift Bool x)) = fairBit.prod fairBernoulli := by
  have h := infinitePi_map_pair_comp (fun _ : ℕ ↦ fairBit) (e := fun _ : Unit ↦ 0)
    (g := Nat.succ) Nat.succ_injective (by
      rw [Set.disjoint_left]
      rintro _ ⟨_, rfl⟩ ⟨k, hk⟩
      exact Nat.succ_ne_zero k hk)
  have h₁ : (fun x : ℕ → Bool ↦ (x 0, shift Bool x)) =
      Prod.map (fun f : Unit → Bool ↦ f ()) id ∘
        fun x ↦ (fun _ : Unit ↦ x 0, fun b ↦ x b.succ) := by
    funext x
    simp only [Function.comp_apply, Prod.map_apply, id_eq, Prod.mk.injEq, true_and]
    funext n
    simp
  have h₂ : ((Measure.infinitePi fun _ : ℕ ↦ fairBit).map
      (fun x _ ↦ x 0 : (ℕ → Bool) → Unit → Bool)).map (fun f ↦ f ()) = fairBit := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ fairBit) 0
  rw [h₁, ← Measure.map_map (by fun_prop) (by fun_prop), h,
    ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id, h₂]

/-- The graph law of the one-sided fair shift disintegrates over the shift through
{name}`fairBernoulliPredecessorKernel`. -/
theorem map_shift_id_fairBernoulli_eq_compProd :
    fairBernoulli.map (fun x ↦ (shift Bool x, x)) =
      fairBernoulli ⊗ₘ fairBernoulliPredecessorKernel := by
  have hm : Measurable fun x : ℕ → Bool ↦ (x 0, shift Bool x) :=
    (measurable_pi_apply 0).prodMk measurable_shift
  have hg : Measurable fun p : Bool × (ℕ → Bool) ↦ (p.2, processCons Prod.fst Prod.snd p) := by
    fun_prop
  calc fairBernoulli.map (fun x ↦ (shift Bool x, x))
      = (fairBernoulli.map fun x ↦ (x 0, shift Bool x)).map
          fun p ↦ (p.2, processCons Prod.fst Prod.snd p) := by
        rw [Measure.map_map hg hm]
        congr 1
        funext x
        refine Prod.ext rfl (funext fun n ↦ ?_)
        cases n <;> simp
    _ = fairBernoulli ⊗ₘ fairBernoulliPredecessorKernel := by
        rw [map_coordZero_shift_fairBernoulli]
        refine Measure.ext_prod fun {A B} hA hB ↦ ?_
        rw [Measure.map_apply hg (hA.prod hB), Measure.compProd_apply_prod hA hB,
          Measure.prod_apply_symm (hg (hA.prod hB))]
        rw [← lintegral_indicator hA]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy, fairBernoulliPredecessorKernel_apply,
            Measure.map_apply (by fun_prop) hB]
          congr 1
          ext b
          simp [hy]
        · rw [Set.indicator_of_notMem hy]
          have h : (fun b : Bool ↦ (b, y)) ⁻¹'
              ((fun p : Bool × (ℕ → Bool) ↦ (p.2, processCons Prod.fst Prod.snd p)) ⁻¹' A ×ˢ B) =
                ∅ :=
            Set.eq_empty_of_forall_notMem fun b hb ↦ hy (Set.mem_prod.1 hb).1
          rw [h, measure_empty]

/-- For the one-sided fair shift, the conditional law of a path given its shift is almost everywhere
{name}`fairBernoulliPredecessorKernel`: the two predecessors of $`y` have weight $`1/2` each. -/
theorem condDistrib_shift_fairBernoulli :
    condDistrib id (shift Bool) fairBernoulli =ᵐ[fairBernoulli]
      fairBernoulliPredecessorKernel := by
  have h := condDistrib_ae_eq_of_measure_eq_compProd (μ := fairBernoulli) (Y := id)
    (κ := fairBernoulliPredecessorKernel) measurable_shift.aemeasurable aemeasurable_id (by
      rw [measurePreserving_shift_fairBernoulli.map_eq]
      exact map_shift_id_fairBernoulli_eq_compProd)
  rwa [measurePreserving_shift_fairBernoulli.map_eq] at h

/-- Under each predecessor law, the first-symbol label is a fair bit, of entropy {lean}`log 2`. -/
theorem countablePartitionEntropy_fairBernoulliPredecessorKernel_coordZero (y : ℕ → Bool) :
    countablePartitionEntropy (fairBernoulliPredecessorKernel y) coordZero =
      ENNReal.ofReal (log 2) := by
  have hmp : MeasurePreserving coordZero (fairBernoulliPredecessorKernel y) fairBit := by
    refine ⟨measurable_coordZero, ?_⟩
    rw [fairBernoulliPredecessorKernel_apply,
      Measure.map_map measurable_coordZero (by fun_prop)]
    have h : coordZero ∘ (fun b ↦ processCons Prod.fst Prod.snd (b, y)) = id := by
      funext b
      simp
    rw [h, Measure.map_id]
  rw [← countablePartitionEntropy_fairBit_id]
  exact countablePartitionEntropy_comp_of_measurePreserving hmp measurable_id

/-- For the one-sided fair shift, the first-symbol label has entropy {lean}`log 2` given the
predecessor σ-algebra $`\operatorname{shift}^{-1}\mathfrak{B}`: every fibre law gives the first
symbol the fair law. -/
theorem condExpCountablePartitionEntropy_comap_shift_fairBernoulli :
    condExpCountablePartitionEntropy fairBernoulli
      (MeasurableSpace.comap (shift Bool) inferInstance) coordZero = ENNReal.ofReal (log 2) := by
  rw [condExpCountablePartitionEntropy_comap_eq_lintegral_condDistrib measurable_shift
      measurable_coordZero, measurePreserving_shift_fairBernoulli.map_eq,
    lintegral_congr_ae (condDistrib_shift_fairBernoulli.mono fun y hy ↦ by
      rw [hy, countablePartitionEntropy_fairBernoulliPredecessorKernel_coordZero]),
    lintegral_const, measure_univ, mul_one]

/-- For the one-sided fair shift, the entropy of the first-symbol label given the predecessor
σ-algebra equals its entropy rate {lean}`log 2` ({name}`partitionEntropyRate_fairBernoulli`). -/
theorem condExpCountablePartitionEntropy_comap_shift_eq_partitionEntropyRate :
    condExpCountablePartitionEntropy fairBernoulli
      (MeasurableSpace.comap (shift Bool) inferInstance) coordZero =
      partitionEntropyRate fairBernoulli (shift Bool) coordZero := by
  rw [condExpCountablePartitionEntropy_comap_shift_fairBernoulli,
    partitionEntropyRate_fairBernoulli]

end TauCeti.MeasureEntropyExamples
