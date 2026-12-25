/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Dynamics.Ergodic.Action.Mixing
public import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Algebra.Group.Action.End
import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Order.Filter.AtTopBot.Translate
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.Tail.ProperAction
import TauCeti.Probability.ProductMeasure
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixing of Bernoulli shifts and Bernoulli actions

Let $`\nu` be a probability measure on a measurable space $`S` and let $`\nu^{\otimes\iota}` be the
product measure {forward_lean (ns := MeasureTheory.Measure)}`Measure.infinitePi fun _ : ι => ν` on
$`\iota \to S`. An action of $`M` on $`\iota \to S` that acts by reindexing,
$`m \cdot x = x \circ \sigma m` for injective maps $`\sigma m : \iota \to \iota`, preserves
$`\nu^{\otimes\iota}`. If moreover, along a filter $`l` on $`M`, the maps $`\sigma m` eventually
move every finite set of indices off every other finite set, then the action is mixing along $`l`
({forward}`TauCeti.Probability.mixingAlong_infinitePi_const_of_reindex`): for cylinders $`A` and
$`B` over finite index sets $`I` and $`J`, the event $`(m \cdot {\cdot})^{-1}(B)` is determined by
the coordinates $`\sigma m '' J`, eventually disjoint from $`I`, so under the product measure it is
independent of $`A` and the correlation $`\nu^{\otimes\iota}(A \cap (m \cdot {\cdot})^{-1}(B))` is
eventually equal to $`\nu^{\otimes\iota}(A) \nu^{\otimes\iota}(B)`. Cylinders form a π-system
generating the product σ-algebra, so the π-system test for mixing applies. If every finite set of
indices can be moved off every finite set by some $`\sigma m`, the sets of such $`m` form a filter
base, so the action is weakly mixing, hence ergodic ({name}`TauCeti.WeakMixingSMul.ergodicSMul`).

This covers:

* the Bernoulli action $`(g \cdot x) i = x (g^{-1} \cdot i)` (Mathlib's {name}`arrowAction`) of a
  group $`\Gamma` acting properly on $`\iota`, which is mixing along
  {forward_lean (ns := MeasureTheory.Measure)}`cofinite`
  ({forward}`TauCeti.Probability.mixingAlong_arrowAction_infinitePi_const_of_proper`); in particular
  the Bernoulli action of any group on $`\Gamma \to S`
  ({forward}`TauCeti.Probability.mixingAlong_arrowAction_self_infinitePi_const`) and that of an
  additive group $`\Lambda`, through {forward_lean}`Multiplicative Λ`, on $`\Lambda \to S`
  ({forward}`TauCeti.Probability.mixingAlong_arrowAction_multiplicative_infinitePi_const`); these
  are weakly mixing when the group is infinite;
* the one-sided Bernoulli shift {forward_lean (ns := TauCeti.Probability)}`shift α` on
  $`\mathbb{N} \to \alpha`, which is strongly mixing
  ({forward}`MeasureTheory.Measure.tendsto_measureReal_inter_preimage_iterate_shift_infinitePi_const`);
* the two-sided Bernoulli shift {lean}`SymbolicDynamics.FullShift.shift 1` on $`\mathbb{Z} \to A`,
  which is strongly mixing
  ({forward}`MeasureTheory.Measure.tendsto_measureReal_inter_preimage_iterate_shift_one_infinitePi_const`).

No countability or other hypothesis on the index set or the alphabet is needed.

## Main results

* {forward}`TauCeti.Probability.measurePreserving_smul_infinitePi_const_of_reindex`,
  {forward}`TauCeti.Probability.smulInvariantMeasure_infinitePi_const_of_reindex`: actions by
  injective reindexing preserve the product measure.
* {forward}`TauCeti.Probability.mixingAlong_infinitePi_const_of_reindex`,
  {forward}`TauCeti.Probability.weakMixingSMul_infinitePi_const_of_reindex`: reindexing actions
  moving finite sets off finite sets are mixing and weakly mixing.
* {forward}`TauCeti.Probability.mixingAlong_arrowAction_infinitePi_const`: the Bernoulli action of a
  group is mixing along every filter along which it moves finite sets off finite sets.
* {forward}`TauCeti.Probability.weakMixingSMul_arrowAction_self_infinitePi_const`: the Bernoulli
  action of an infinite group is weakly mixing.
* {forward}`MeasureTheory.Measure.mixingAlong_iterateMulAct_shift_infinitePi_const`,
  {forward}`MeasureTheory.Measure.weakMixingSMul_iterateMulAct_shift_infinitePi_const`: the
  one-sided Bernoulli shift is mixing and weakly mixing.
* {forward}`MeasureTheory.Measure.mixingAlong_iterateMulAct_shift_one_infinitePi_const`,
  {forward}`MeasureTheory.Measure.weakMixingSMul_iterateMulAct_shift_one_infinitePi_const`: the
  two-sided Bernoulli shift is mixing and weakly mixing.

## References

* Peter Walters, _An Introduction to Ergodic Theory_, Graduate Texts in Mathematics 79, Springer,
  1982, Chapter 1 (strong mixing of Bernoulli shifts, by approximation with cylinders).
* M. Einsiedler and T. Ward, _Ergodic Theory with a view towards Number Theory_, Springer, 2011,
  §2.7 (mixing of Bernoulli shifts).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti

namespace TauCeti

namespace Probability

variable {ι S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]

section Reindex

variable {M : Type*} [SMul M (ι → S)] {σ : M → ι → ι}

/-- Each map of an action by injective reindexing, $`m \cdot x = x \circ \sigma m`, preserves the
product measure $`\nu^{\otimes\iota}`. -/
theorem measurePreserving_smul_infinitePi_const_of_reindex
    (hσ : ∀ m, Function.Injective (σ m)) (hsmul : ∀ (m : M) (x : ι → S), m • x = x ∘ σ m)
    (m : M) :
    MeasurePreserving (m • · : (ι → S) → ι → S) (Measure.infinitePi fun _ => ν)
      (Measure.infinitePi fun _ => ν) := by
  rw [show (m • · : (ι → S) → ι → S) = fun x i => x (σ m i) from funext (hsmul m)]
  exact measurePreserving_infinitePi_comp_of_injective (fun _ => ν) (hσ m)

/-- An action by injective reindexing, $`m \cdot x = x \circ \sigma m`, leaves the product measure
$`\nu^{\otimes\iota}` invariant. -/
theorem smulInvariantMeasure_infinitePi_const_of_reindex (hσ : ∀ m, Function.Injective (σ m))
    (hsmul : ∀ (m : M) (x : ι → S), m • x = x ∘ σ m) :
    SMulInvariantMeasure M (ι → S) (Measure.infinitePi fun _ => ν) :=
  ⟨fun m _ hs => (measurePreserving_smul_infinitePi_const_of_reindex hσ hsmul m).measure_preimage
    hs.nullMeasurableSet⟩

/-- *Reindexing actions on a product measure are mixing.* Let {lean}`M` act on $`\iota \to S` by
reindexing, $`m \cdot x = x \circ \sigma m` with each $`\sigma m` injective, and let {lean}`l` be a
filter on {lean}`M` along which, for all finite sets of indices $`I` and $`J`, eventually no
$`\sigma m j` with $`j \in J` lies in $`I`. Then the action is mixing along {lean}`l` for the
product $`\nu^{\otimes\iota}` of a probability measure {lean}`ν`. -/
theorem mixingAlong_infinitePi_const_of_reindex (hσ : ∀ m, Function.Injective (σ m))
    (hsmul : ∀ (m : M) (x : ι → S), m • x = x ∘ σ m) {l : Filter M}
    (hl : ∀ I J : Finset ι, ∀ᶠ m in l, ∀ j ∈ J, σ m j ∉ I) :
    MixingAlong M (ι → S) (Measure.infinitePi fun _ => ν) l := by
  have hmp := measurePreserving_smul_infinitePi_const_of_reindex (ν := ν) hσ hsmul
  have := measurableConstSMul_of_reindex hsmul
  have := smulInvariantMeasure_infinitePi_const_of_reindex (ν := ν) hσ hsmul
  refine .of_isPiSystem generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  intro _ hA _ hB
  obtain ⟨I, s, hs, rfl⟩ := (mem_measurableCylinders _).1 hA
  obtain ⟨J, t, ht, rfl⟩ := (mem_measurableCylinders _).1 hB
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hl I J] with m hm
  -- The translated cylinder reads the coordinates `σ m j`, `j ∈ J`, which avoid `I`.
  have hpre : (m • ·) ⁻¹' cylinder J t = (fun (x : ι → S) (j : J) => x (σ m j)) ⁻¹' t := by
    ext x
    simp [hsmul, Finset.restrict_def]
  have hind : IndepFun I.restrict (fun (x : ι → S) (j : J) => x (σ m j))
      (Measure.infinitePi fun _ => ν) := by
    rw [Finset.restrict_def]
    refine indepFun_comp_infinitePi _ (Set.disjoint_left.2 fun a ha hb => ?_)
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, hj⟩ := hb
    have hji : σ m j = i := hj
    exact hm j j.property (hji ▸ i.property)
  have h : (Measure.infinitePi fun _ => ν) (cylinder I s ∩ (m • ·) ⁻¹' cylinder J t) =
      (Measure.infinitePi fun _ => ν) (cylinder I s) *
        (Measure.infinitePi fun _ => ν) (cylinder J t) := by
    rw [← (hmp m).measure_preimage (MeasurableSet.cylinder J ht).nullMeasurableSet, hpre]
    exact hind.measure_inter_preimage_eq_mul s t hs ht
  simp only [measureReal_def, h, ENNReal.toReal_mul]

/-- *Reindexing actions on a product measure are weakly mixing.* An action by injective reindexing,
$`m \cdot x = x \circ \sigma m`, such that for all finite sets of indices $`I` and $`J` some
$`\sigma m` sends no $`j \in J` into $`I`, is weakly mixing for the product $`\nu^{\otimes\iota}` of
a probability measure {lean}`ν`. -/
theorem weakMixingSMul_infinitePi_const_of_reindex (hσ : ∀ m, Function.Injective (σ m))
    (hsmul : ∀ (m : M) (x : ι → S), m • x = x ∘ σ m)
    (hmove : ∀ I J : Finset ι, ∃ m, ∀ j ∈ J, σ m j ∉ I) :
    WeakMixingSMul M (ι → S) (Measure.infinitePi fun _ => ν) := by
  classical
  have := measurableConstSMul_of_reindex hsmul
  have := smulInvariantMeasure_infinitePi_const_of_reindex (ν := ν) hσ hsmul
  -- The sets of `m` sending no `j ∈ J` into `I` form a filter base: the set for
  -- `(I₁ ∪ I₂, J₁ ∪ J₂)` lies in those for `(I₁, J₁)` and `(I₂, J₂)`.
  let l := ⨅ p : Finset ι × Finset ι, 𝓟 {m | ∀ j ∈ p.2, σ m j ∉ p.1}
  have : l.NeBot := iInf_neBot_of_directed'
    (fun p q => ⟨(p.1 ∪ q.1, p.2 ∪ q.2),
      principal_mono.2 fun _ hm j hj hjI =>
        hm j (Finset.mem_union_left _ hj) (Finset.mem_union_left _ hjI),
      principal_mono.2 fun _ hm j hj hjI =>
        hm j (Finset.mem_union_right _ hj) (Finset.mem_union_right _ hjI)⟩)
    fun p => principal_neBot_iff.2 (hmove p.1 p.2)
  exact (mixingAlong_infinitePi_const_of_reindex (l := l) hσ hsmul
    fun I J => mem_iInf_of_mem (I, J) (mem_principal_self _)).weakMixingSMul

end Reindex

section Group

variable {Γ : Type*} [Group Γ] [MulAction Γ ι]

/-- If {lean}`g` moves {lean}`I` off {lean}`J`, then $`g^{-1}` moves {lean}`J` off {lean}`I`. -/
private theorem forall_inv_smul_notMem {g : Γ} {I J : Finset ι} (hg : ∀ i ∈ I, g • i ∉ J) :
    ∀ j ∈ J, g⁻¹ • j ∉ I :=
  fun j hj hjI => hg _ hjI (by simpa using hj)

/-- *Bernoulli actions are mixing.* Let a group {lean}`Γ` act on {lean}`ι` and on configurations by
$`(g \cdot x) i = x (g^{-1} \cdot i)` (Mathlib's {name}`arrowAction`). If, along a filter {lean}`l`
on {lean}`Γ`, every finite set of indices is eventually moved off every finite set, then this action
is mixing along {lean}`l` for the Bernoulli measure $`\nu^{\otimes\iota}`. -/
theorem mixingAlong_arrowAction_infinitePi_const {l : Filter Γ}
    (hl : ∀ F Λ : Finset ι, ∀ᶠ g in l, ∀ i ∈ F, g • i ∉ Λ) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    MixingAlong Γ (ι → S) (Measure.infinitePi fun _ => ν) l := by
  let := arrowAction (G := Γ) (A := ι) (B := S)
  exact mixingAlong_infinitePi_const_of_reindex (σ := fun g i => g⁻¹ • i)
    (fun g => MulAction.injective g⁻¹) arrowAction_smul_eq_comp
    fun I J => (hl I J).mono fun _ => forall_inv_smul_notMem

/-- *Bernoulli actions are weakly mixing.* If every finite set of indices can be moved off every
finite set by some element of {lean}`Γ`, then the Bernoulli action
$`(g \cdot x) i = x (g^{-1} \cdot i)` is weakly mixing for $`\nu^{\otimes\iota}`. -/
theorem weakMixingSMul_arrowAction_infinitePi_const
    (hmove : ∀ F Λ : Finset ι, ∃ g : Γ, ∀ i ∈ F, g • i ∉ Λ) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    WeakMixingSMul Γ (ι → S) (Measure.infinitePi fun _ => ν) := by
  let := arrowAction (G := Γ) (A := ι) (B := S)
  exact weakMixingSMul_infinitePi_const_of_reindex (σ := fun g i => g⁻¹ • i)
    (fun g => MulAction.injective g⁻¹) arrowAction_smul_eq_comp
    fun I J => (hmove I J).imp fun _ => forall_inv_smul_notMem

/-- *Bernoulli actions of proper actions are mixing along {name}`cofinite`.* If {lean}`Γ` acts
properly on {lean}`ι` (for finite $`F, F' \subseteq \iota`, only finitely many $`g` move a point of
$`F` into $`F'`), then the Bernoulli action {name}`arrowAction` is mixing along {name}`cofinite` for
$`\nu^{\otimes\iota}`. -/
theorem mixingAlong_arrowAction_infinitePi_const_of_proper
    (hproper : ∀ F F' : Finset ι, {g : Γ | ∃ i ∈ F, g • i ∈ F'}.Finite) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    MixingAlong Γ (ι → S) (Measure.infinitePi fun _ => ν) cofinite :=
  mixingAlong_arrowAction_infinitePi_const
    (eventually_cofinite_forall_smul_notMem_of_proper hproper)

/-- *Bernoulli actions of proper actions of infinite groups are weakly mixing.* If an infinite group
{lean}`Γ` acts properly on {lean}`ι`, then the Bernoulli action {name}`arrowAction` is weakly mixing
for $`\nu^{\otimes\iota}`. -/
theorem weakMixingSMul_arrowAction_infinitePi_const_of_proper [Infinite Γ]
    (hproper : ∀ F F' : Finset ι, {g : Γ | ∃ i ∈ F, g • i ∈ F'}.Finite) :
    letI := arrowAction (G := Γ) (A := ι) (B := S)
    WeakMixingSMul Γ (ι → S) (Measure.infinitePi fun _ => ν) :=
  weakMixingSMul_arrowAction_infinitePi_const (exists_forall_smul_notMem_of_proper hproper)

/-- *The Bernoulli action of a group is mixing along {name}`cofinite`.* For a probability measure
{lean}`ν` on {lean}`S`, the action $`(g \cdot x)(h) = x(g^{-1} \cdot h)` of a group {lean}`Γ` on
$`\Gamma \to S` is mixing along {name}`cofinite` for the Bernoulli measure $`\nu^{\otimes\Gamma}`.
-/
theorem mixingAlong_arrowAction_self_infinitePi_const :
    letI := arrowAction (G := Γ) (A := Γ) (B := S)
    MixingAlong Γ (Γ → S) (Measure.infinitePi fun _ => ν) cofinite :=
  mixingAlong_arrowAction_infinitePi_const_of_proper
    (finite_setOf_exists_smul_mem_of_injective fun i => mul_left_injective i)

/-- *The Bernoulli action of an infinite group is weakly mixing.* For a probability measure
{lean}`ν` on {lean}`S`, the action $`(g \cdot x)(h) = x(g^{-1} \cdot h)` of an infinite group
{lean}`Γ` on $`\Gamma \to S` is weakly mixing for the Bernoulli measure $`\nu^{\otimes\Gamma}`. -/
theorem weakMixingSMul_arrowAction_self_infinitePi_const [Infinite Γ] :
    letI := arrowAction (G := Γ) (A := Γ) (B := S)
    WeakMixingSMul Γ (Γ → S) (Measure.infinitePi fun _ => ν) :=
  weakMixingSMul_arrowAction_infinitePi_const_of_proper
    (finite_setOf_exists_smul_mem_of_injective fun i => mul_left_injective i)

end Group

section Multiplicative

variable {Λ : Type*} [AddGroup Λ]

/-- *The Bernoulli action of an additive group is mixing along {name}`cofinite`.* For an additive
group {lean}`Λ` acting on itself by translation, and a probability measure {lean}`ν` on {lean}`S`,
the action $`(g \cdot x)(n) = x(-\operatorname{toAdd}(g) + n)` of {lean}`Multiplicative Λ` on
$`\Lambda \to S` is mixing along {name}`cofinite` for $`\nu^{\otimes\Lambda}`. -/
theorem mixingAlong_arrowAction_multiplicative_infinitePi_const :
    letI := arrowAction (G := Multiplicative Λ) (A := Λ) (B := S)
    MixingAlong (Multiplicative Λ) (Λ → S) (Measure.infinitePi fun _ => ν) cofinite :=
  mixingAlong_arrowAction_infinitePi_const_of_proper finite_setOf_exists_multiplicative_smul_mem

/-- *The Bernoulli action of an infinite additive group is weakly mixing.* For an infinite additive
group {lean}`Λ` acting on itself by translation, and a probability measure {lean}`ν` on {lean}`S`,
the action $`(g \cdot x)(n) = x(-\operatorname{toAdd}(g) + n)` of {lean}`Multiplicative Λ` on
$`\Lambda \to S` is weakly mixing for $`\nu^{\otimes\Lambda}`. -/
theorem weakMixingSMul_arrowAction_multiplicative_infinitePi_const [Infinite Λ] :
    letI := arrowAction (G := Multiplicative Λ) (A := Λ) (B := S)
    WeakMixingSMul (Multiplicative Λ) (Λ → S) (Measure.infinitePi fun _ => ν) :=
  weakMixingSMul_arrowAction_infinitePi_const_of_proper finite_setOf_exists_multiplicative_smul_mem

end Multiplicative

end Probability

end TauCeti

namespace MeasureTheory.Measure

section OneSided

open TauCeti.Probability

variable {α : Type*} [MeasurableSpace α]

/-- *The one-sided Bernoulli shift is mixing.* For a probability measure {lean}`μ` on {lean}`α`, the
action of the iterates of the shift on $`\mathbb{N} \to \alpha` is mixing along {name}`atTop` for
the Bernoulli measure $`\mu^{\otimes\mathbb{N}}`. -/
theorem mixingAlong_iterateMulAct_shift_infinitePi_const (μ : Measure α) [IsProbabilityMeasure μ] :
    MixingAlong (IterateMulAct (shift α)) (ℕ → α) (Measure.infinitePi fun _ : ℕ => μ)
      (Filter.map IterateMulAct.mk atTop) :=
  mixingAlong_infinitePi_const_of_reindex (σ := fun n k => k + n.val)
    (fun _ => add_left_injective _) iterateMulAct_shift_smul_eq_comp
    fun I J => eventually_map.2 (TauCeti.eventually_forall_add_notMem_nat I J)

/-- *The one-sided Bernoulli shift is strongly mixing.* For a probability measure {lean}`μ` on
{lean}`α` and measurable sets {lean}`A`, {lean}`B` of one-sided sequences,
$`\mu^{\otimes\mathbb{N}}(A \cap (\operatorname{shift}^{[n]})^{-1}(B))` tends to
$`\mu^{\otimes\mathbb{N}}(A) \mu^{\otimes\mathbb{N}}(B)` as $`n \to \infty`. -/
theorem tendsto_measureReal_inter_preimage_iterate_shift_infinitePi_const (μ : Measure α)
    [IsProbabilityMeasure μ] {A B : Set (ℕ → α)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => μ).real (A ∩ (shift α)^[n] ⁻¹' B))
      atTop (𝓝 ((Measure.infinitePi fun _ : ℕ => μ).real A *
        (Measure.infinitePi fun _ : ℕ => μ).real B)) :=
  mixingAlong_iterateMulAct_iff.1 (mixingAlong_iterateMulAct_shift_infinitePi_const μ) hA hB

/-- *The one-sided Bernoulli shift is weakly mixing.* For a probability measure {lean}`μ` on
{lean}`α`, the action of the iterates of the shift on $`\mathbb{N} \to \alpha` is weakly mixing for
$`\mu^{\otimes\mathbb{N}}`. -/
theorem weakMixingSMul_iterateMulAct_shift_infinitePi_const (μ : Measure α)
    [IsProbabilityMeasure μ] :
    WeakMixingSMul (IterateMulAct (shift α)) (ℕ → α) (Measure.infinitePi fun _ : ℕ => μ) :=
  weakMixingSMul_infinitePi_const_of_reindex (σ := fun n k => k + n.val)
    (fun _ => add_left_injective _) iterateMulAct_shift_smul_eq_comp
    fun I J => (eventually_map.2 (TauCeti.eventually_forall_add_notMem_nat I J)).exists

end OneSided

section TwoSided

open SymbolicDynamics.FullShift TauCeti.Probability

variable {A : Type*} [MeasurableSpace A]

/-- *The two-sided Bernoulli shift is mixing.* For a probability measure {lean}`p` on {lean}`A`, the
action of the iterates of the shift $`x \mapsto (n \mapsto x (1 + n))` on $`\mathbb{Z} \to A` is
mixing along {name}`atTop` for the Bernoulli measure $`p^{\otimes\mathbb{Z}}`. -/
theorem mixingAlong_iterateMulAct_shift_one_infinitePi_const (p : Measure A)
    [IsProbabilityMeasure p] :
    MixingAlong (IterateMulAct (shift (A := A) (1 : ℤ))) (ℤ → A)
      (Measure.infinitePi fun _ : ℤ => p) (Filter.map IterateMulAct.mk atTop) :=
  mixingAlong_infinitePi_const_of_reindex (σ := fun n k => n.val • (1 : ℤ) + k)
    (fun _ => add_right_injective _) SymbolicDynamics.FullShift.iterateMulAct_shift_smul_eq_comp
    fun I J => eventually_map.2 <| by
      simpa only [nsmul_one] using TauCeti.eventually_forall_add_notMem_int I J

/-- *The two-sided Bernoulli shift is strongly mixing.* For a probability measure {lean}`p` on
{lean}`A` and measurable sets {lean}`B`, {lean}`C` of two-sided sequences,
$`p^{\otimes\mathbb{Z}}(B \cap (\operatorname{shift}(1)^{[n]})^{-1}(C))` tends to
$`p^{\otimes\mathbb{Z}}(B) p^{\otimes\mathbb{Z}}(C)` as $`n \to \infty`. -/
theorem tendsto_measureReal_inter_preimage_iterate_shift_one_infinitePi_const (p : Measure A)
    [IsProbabilityMeasure p] {B C : Set (ℤ → A)} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Tendsto (fun n : ℕ =>
        (Measure.infinitePi fun _ : ℤ => p).real (B ∩ (shift (A := A) (1 : ℤ))^[n] ⁻¹' C))
      atTop (𝓝 ((Measure.infinitePi fun _ : ℤ => p).real B *
        (Measure.infinitePi fun _ : ℤ => p).real C)) :=
  mixingAlong_iterateMulAct_iff.1 (mixingAlong_iterateMulAct_shift_one_infinitePi_const p) hB hC

/-- *The two-sided Bernoulli shift is weakly mixing.* For a probability measure {lean}`p` on
{lean}`A`, the action of the iterates of the shift $`x \mapsto (n \mapsto x (1 + n))` on
$`\mathbb{Z} \to A` is weakly mixing for $`p^{\otimes\mathbb{Z}}`. -/
theorem weakMixingSMul_iterateMulAct_shift_one_infinitePi_const (p : Measure A)
    [IsProbabilityMeasure p] :
    WeakMixingSMul (IterateMulAct (shift (A := A) (1 : ℤ))) (ℤ → A)
      (Measure.infinitePi fun _ : ℤ => p) :=
  weakMixingSMul_infinitePi_const_of_reindex (σ := fun n k => n.val • (1 : ℤ) + k)
    (fun _ => add_right_injective _) SymbolicDynamics.FullShift.iterateMulAct_shift_smul_eq_comp
    fun I J => (eventually_map.2 <| by
      simpa only [nsmul_one] using TauCeti.eventually_forall_add_notMem_int I J).exists

end TwoSided

end MeasureTheory.Measure
