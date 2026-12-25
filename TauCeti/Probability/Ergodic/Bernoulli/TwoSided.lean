/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.MeasureTheory.Constructions.FullShift.Shift
import TauCeti.Probability.Ergodic.Bernoulli.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Ergodicity of the two-sided Bernoulli shift

For a probability measure $`p` on an alphabet $`A`, the two-sided Bernoulli shift is
{lean}`SymbolicDynamics.FullShift.shift 1`, $`x \mapsto (n \mapsto x (n + 1))`, on
$`\mathbb{Z} \to A` with the Bernoulli measure $`p^{\otimes\mathbb{Z}}`
({forward_lean (ns := MeasureTheory.Measure)}`Measure.infinitePi fun _ => p`). Its measure
preservation is {name}`SymbolicDynamics.FullShift.measurePreserving_shift` and its measurable
inverse is {name}`SymbolicDynamics.FullShift.shiftEquiv` (both in
{module}`TauCeti.MeasureTheory.Constructions.FullShift.Shift`).

The two-sided Bernoulli shift is ergodic
({forward}`MeasureTheory.Measure.ergodic_shift_one_infinitePi_const`): a set invariant under
$`\operatorname{shift}(1)` is invariant under every $`\operatorname{shift}(k)`, $`k \in \mathbb{Z}`
({name}`SymbolicDynamics.FullShift.preimage_shift_zsmul_eq_of_preimage_shift_eq`, in
{module}`TauCeti.Dynamics.SymbolicDynamics.Shift`). The shifts $`\operatorname{shift}(k)` form the
Bernoulli action of {lean}`Multiplicative ℤ` on $`\mathbb{Z} \to A`, with $`\mathbb{Z}` acting on
itself by translation ({name}`SymbolicDynamics.FullShift.arrowAction_multiplicative_smul_eq_shift`),
which is ergodic as the Bernoulli action of an infinite group
({name}`TauCeti.Probability.ergodicSMul_arrowAction_multiplicative_infinitePi_const`).

Since the shift by $`-g` is ergodic whenever the shift by $`g` is ({name}`Ergodic.shift_neg`), the
two-sided Bernoulli shift is also ergodic for its inverse $`x \mapsto (n \mapsto x (n - 1))`
({forward}`MeasureTheory.Measure.ergodic_shift_neg_one_infinitePi_const`). Each coordinate of
$`\operatorname{Bern}(s)^{\otimes \mathbb{Z}}` on {lean}`ℤ → Bool` equals {name}`true` with
probability $`s` ({forward}`MeasureTheory.Measure.infinitePi_bernoulli_real_apply_eq_true`).

## Main results

* {forward}`MeasureTheory.Measure.ergodic_shift_one_infinitePi_const`: the two-sided Bernoulli shift
  is ergodic.
* {forward}`MeasureTheory.Measure.ergodic_shift_neg_one_infinitePi_const`: so is its inverse.
* {forward}`MeasureTheory.Measure.infinitePi_bernoulli_real_apply_eq_true`:
  $`\operatorname{Bern}(s)^{\otimes \mathbb{Z}}` has density $`s`.
-/

public section

open MeasureTheory Set

namespace MeasureTheory.Measure

open SymbolicDynamics.FullShift TauCeti.Probability

variable {A : Type*} [MeasurableSpace A]

/-- *The two-sided Bernoulli shift is ergodic.* For a probability measure {lean}`p` on {lean}`A`,
the shift $`x \mapsto (n \mapsto x (n + 1))` on $`\mathbb{Z} \to A` is ergodic for the Bernoulli
measure $`p^{\otimes\mathbb{Z}}`. -/
theorem ergodic_shift_one_infinitePi_const (p : Measure A) [IsProbabilityMeasure p] :
    Ergodic (shift (A := A) (1 : ℤ)) (Measure.infinitePi fun _ : ℤ ↦ p) := by
  let := arrowAction (G := Multiplicative ℤ) (A := ℤ) (B := A)
  have h := ergodicSMul_arrowAction_multiplicative_infinitePi_const (Λ := ℤ) (ν := p)
  refine Ergodic.of_preimage_eq (measurePreserving_shift p 1) fun s hs hinv ↦
    h.aeconst_of_forall_preimage_smul_ae_eq hs fun g ↦ ?_
  have hg : (fun x : ℤ → A ↦ g • x) = shift (-Multiplicative.toAdd g) :=
    funext (arrowAction_multiplicative_smul_eq_shift g)
  have hk := preimage_shift_zsmul_eq_of_preimage_shift_eq hinv (-Multiplicative.toAdd g)
  rw [smul_eq_mul, mul_one] at hk
  rw [hg, hk]

/-- *The two-sided Bernoulli shift is ergodic for its inverse* $`x \mapsto (n \mapsto x (n - 1))`.
-/
theorem ergodic_shift_neg_one_infinitePi_const (p : Measure A) [IsProbabilityMeasure p] :
    Ergodic (shift (A := A) (-1 : ℤ)) (Measure.infinitePi fun _ : ℤ ↦ p) :=
  (ergodic_shift_one_infinitePi_const p).shift_neg

open ProbabilityTheory unitInterval in
/-- $`\operatorname{Bern}(s)^{\otimes \mathbb{Z}}` has density {lean}`s`: each coordinate equals
{name}`true` with probability {lean}`s`. -/
theorem infinitePi_bernoulli_real_apply_eq_true (s : I) (x : ℤ) :
    (Measure.infinitePi fun _ : ℤ => Ber(true, false, s)).real {ε | ε x = true} = s := by
  rw [← preimage_ofPred_eq (p := (· = true)) (f := fun ε : ℤ → Bool => ε x),
    (measurePreserving_eval_infinitePi _ x).measureReal_preimage
      (MeasurableSet.of_discrete).nullMeasurableSet]
  simp

end MeasureTheory.Measure
