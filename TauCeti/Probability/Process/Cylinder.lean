/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.PathLaw.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# Block cylinders and their indicator products

For a process $`X : \mathbb{N} \to \Omega \to \alpha` and a finite coordinate selection
$`k : \operatorname{Fin}(m) \to \mathbb{N}`:

* {forward_lean (ns := TauCeti.Probability)}`blockCylinder X k C = {ω | ∀ i, X (k i) ω ∈ C i}` — the
  cylinder event on the selected coordinates (matching the {name}`TauCeti.Probability.blockLaw`
  selection vocabulary; the first-$`r` prefix is the case $`k = (i \mapsto i)`, the coercion
  $`k(i) = i`);
* $`\operatorname{blockIndicatorProd}(X, k, C, \omega) = \prod_i \mathbf{1}_{C(i)}(X(k(i), \omega))`
  — its ($`\mathbb{R}`-valued) indicator product.

These events and integrands describe finite-dimensional rectangles for arbitrary measurable
sequences, without any symmetry assumption. They are used in finite-block factorization arguments.
{forward (full := TauCeti.Probability.blockCylinder_eq_preimage_univ_pi)}`blockCylinder_eq_preimage_univ_pi`
and {forward (full := TauCeti.Probability.blockLaw_blockCylinder)}`blockLaw_blockCylinder` bridge
the cylinder to the existing rectangle/{name}`TauCeti.Probability.blockLaw` interface, while
{forward (full := TauCeti.Probability.blockCylinder_eq_iInter)}`blockCylinder_eq_iInter` gives the
intersection form, which is what a proof meeting the cylinder with another event wants.
{forward (full := TauCeti.Probability.blockIndicatorProd_eq_indicator)}`blockIndicatorProd_eq_indicator`
identifies the product with the cylinder indicator, and
{forward (full := TauCeti.Probability.integrable_blockIndicatorProd)}`integrable_blockIndicatorProd`
records integrability under a finite measure.
{forward (full := TauCeti.Probability.toReal_measure_inter_blockCylinder_eq_setIntegral_blockIndicatorProd)}`toReal_measure_inter_blockCylinder_eq_setIntegral_blockIndicatorProd`
expresses the mass of the intersection of a set with a cylinder as the integral of the indicator
product over the set.

Adapted from [cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability)
(PathSpace/CylinderHelpers.lean, DeFinetti/ViaMartingale/IndicatorAlgebra.lean, pin
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22)).

The prefix events $`\{\omega \mid \forall i : \operatorname{Fin}(n),\ X(i, \omega) = w(i)\}`, on
which the first $`n` values of the process spell the word $`w`, are treated at the end:
{forward (full := TauCeti.Probability.measurableSet_setOf_forall_fin_eq)}`measurableSet_setOf_forall_fin_eq`
gives their measurability,
{forward (full := TauCeti.Probability.setOf_inter_prefix_eq_prefix_snoc)}`setOf_inter_prefix_eq_prefix_snoc`
their extension by one letter, and {forward}`AEMeasurable.setIntegral_indicator_prefix` the integral
over one of them of the indicator of $`X(n) = c`.
-/

public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace TauCeti

namespace Probability

variable {Ω α : Type*}

/-- The block cylinder event on the selected coordinates: {lean}`{ω | ∀ i, X (k i) ω ∈ C i}`. -/
def blockCylinder (X : ℕ → Ω → α) {m : ℕ} (k : Fin m → ℕ) (C : Fin m → Set α) : Set Ω :=
  {ω | ∀ i, X (k i) ω ∈ C i}

/-- Membership in the block cylinder: {lean}`ω` lies in {lean}`blockCylinder X k C` iff every
selected coordinate $`X(k(i), \omega)` lies in its set $`C(i)`. -/
@[simp]
theorem mem_blockCylinder {X : ℕ → Ω → α} {m : ℕ} {k : Fin m → ℕ} {C : Fin m → Set α} {ω : Ω} :
    ω ∈ blockCylinder X k C ↔ ∀ i, X (k i) ω ∈ C i :=
  Iff.rfl

/-- The block cylinder is the preimage of the rectangle {lean}`Set.univ.pi C` under the
selected-coordinate map $`\omega \mapsto (X (k \cdot) \omega)`. -/
theorem blockCylinder_eq_preimage_univ_pi (X : ℕ → Ω → α) {m : ℕ} (k : Fin m → ℕ)
    (C : Fin m → Set α) :
    blockCylinder X k C = (fun ω i => X (k i) ω) ⁻¹' Set.univ.pi C := by
  ext ω
  simp only [mem_blockCylinder, Set.mem_preimage, Set.mem_univ_pi]

/-- The block cylinder is the intersection of the selected coordinates' preimages. This is the
$`\bigcap` counterpart of {name}`blockCylinder_eq_preimage_univ_pi`: the rectangle form suits
pushforwards and block laws, this one suits intersections with another event. -/
theorem blockCylinder_eq_iInter (X : ℕ → Ω → α) {m : ℕ} (k : Fin m → ℕ) (C : Fin m → Set α) :
    blockCylinder X k C = ⋂ i, X (k i) ⁻¹' C i := by
  ext ω
  simp only [mem_blockCylinder, Set.mem_iInter, Set.mem_preimage]

section Measurable

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- The block cylinder of a process with measurable selected coordinates on measurable sets is
measurable. -/
theorem measurableSet_blockCylinder {X : ℕ → Ω → α} {m : ℕ} {k : Fin m → ℕ} {C : Fin m → Set α}
    (hX : ∀ i, Measurable (X (k i))) (hC : ∀ i, MeasurableSet (C i)) :
    MeasurableSet (blockCylinder X k C) := by
  simp only [blockCylinder, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (hX i) (hC i)

/-- The block law evaluated on a measurable rectangle is the measure of the block cylinder:
{lean}`blockLaw μ X k (Set.univ.pi C) = μ (blockCylinder X k C)`. A {name}`blockCylinder`-named
restatement of {name}`blockLaw_apply_rectangle`. -/
@[grind =>]
theorem blockLaw_blockCylinder {μ : Measure Ω} (X : ℕ → Ω → α) {m : ℕ} {k : Fin m → ℕ}
    {C : Fin m → Set α} (hX : ∀ i, AEMeasurable (X (k i)) μ) (hC : ∀ i, MeasurableSet (C i)) :
    blockLaw μ X k (Set.univ.pi C) = μ (blockCylinder X k C) := by
  rw [blockLaw_apply_rectangle μ X k hX C hC, blockCylinder]

end Measurable

/-- *A block cylinder is invariant under permuting the selection.* Reordering the coordinates of
a block, and the sets along with them, describes the same event: membership is a conjunction over
the index set, which a permutation does not change.

This is what lets a proof supply only _strictly monotone_ selections: {name}`Tuple.sort` permutes an
arbitrary injective {lean}`k` into increasing order, and this lemma says the event is unaffected. -/
theorem blockCylinder_comp_perm (X : ℕ → Ω → α) {m : ℕ} (k : Fin m → ℕ) (C : Fin m → Set α)
    (e : Equiv.Perm (Fin m)) :
    blockCylinder X k C = blockCylinder X (k ∘ e) fun i => C (e i) := by
  ext ω
  simp only [mem_blockCylinder, Function.comp_apply]
  exact ⟨fun h i => h (e i), fun h j => by
    have := h (e.symm j); rwa [e.apply_symm_apply] at this⟩

/-- *Sorting an injective block selection.* Any injective {lean}`k` can be permuted into strictly
increasing order without changing the block event or any product over the selected sets.

This packages the whole reduction that lets a proof handle only the _monotone_ case, and the name
records all three parts: {name}`Tuple.sort` supplies the permutation,
{name}`blockCylinder_comp_perm` says the block event is unchanged ({lit}`_blockCylinder_eq`), and
the final clause says a product over the selected sets is unchanged ({lit}`_and_prod_eq`), for any
commutative monoid. Callers that establish an identity for strictly monotone selections get the
injective case by {tactic}`obtain`ing this and rewriting. -/
theorem exists_perm_strictMono_comp_blockCylinder_eq_and_prod_eq (X : ℕ → Ω → α) {m : ℕ}
    {k : Fin m → ℕ} (hk : Function.Injective k) (B : Fin m → Set α) :
    ∃ e : Equiv.Perm (Fin m), StrictMono (k ∘ e) ∧
      blockCylinder X k B = blockCylinder X (k ∘ e) (fun i => B (e i)) ∧
      ∀ {M : Type*} [CommMonoid M] (g : Set α → M), ∏ i, g (B (e i)) = ∏ i, g (B i) :=
  ⟨Tuple.sort k,
    (Tuple.monotone_sort k).strictMono_of_injective (hk.comp (Equiv.injective _)),
    blockCylinder_comp_perm X k B _, fun g => Equiv.prod_comp _ fun i => g (B i)⟩

/-- The product of the selected coordinate indicators,
$`\prod_i \mathbf{1}_{C(i)}(X(k(i), \omega))`. -/
def blockIndicatorProd (X : ℕ → Ω → α) {m : ℕ} (k : Fin m → ℕ) (C : Fin m → Set α) : Ω → ℝ :=
  fun ω => ∏ i, (C i).indicator (fun _ => (1 : ℝ)) (X (k i) ω)

/-- Pointwise value of the indicator product: the product of the selected coordinate indicators. -/
@[simp]
theorem blockIndicatorProd_apply (X : ℕ → Ω → α) {m : ℕ} (k : Fin m → ℕ) (C : Fin m → Set α)
    (ω : Ω) :
    blockIndicatorProd X k C ω = ∏ i, (C i).indicator (fun _ => (1 : ℝ)) (X (k i) ω) := by
  simp only [blockIndicatorProd]

/-- The indicator product is the indicator of the block cylinder. -/
theorem blockIndicatorProd_eq_indicator (X : ℕ → Ω → α) {m : ℕ} (k : Fin m → ℕ)
    (C : Fin m → Set α) :
    blockIndicatorProd X k C = (blockCylinder X k C).indicator (fun _ => (1 : ℝ)) := by
  funext ω
  rw [blockIndicatorProd_apply]
  by_cases h : ω ∈ blockCylinder X k C
  · rw [Set.indicator_of_mem h]
    exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (mem_blockCylinder.mp h i) _
  · rw [Set.indicator_of_notMem h]
    obtain ⟨i, hi⟩ := not_forall.1 (mem_blockCylinder.not.mp h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

/-- The empty (zero-coordinate) indicator product is the constant-one function. -/
@[simp]
theorem blockIndicatorProd_empty (X : ℕ → Ω → α) (k : Fin 0 → ℕ) (C : Fin 0 → Set α) :
    blockIndicatorProd X k C = fun _ => 1 := by
  funext ω
  simp [blockIndicatorProd]

-- Adapted from `cameronfreer/exchangeability` (`DeFinetti/ViaMartingale/IndicatorAlgebra.lean`,
-- pin `e0532e59ceff23edab44dda9ab0655debbc9cc22`), matching this file's module-level credit.
/-- *Successor split of the indicator product.* Splitting off the last selected coordinate, the
length-$`r+1` indicator product equals the indicator of the length-{lean}`r` prefix cylinder
intersected with the last coordinate's preimage. The {lean}`Fin 0` companion is
{name}`blockIndicatorProd_empty`. -/
theorem blockIndicatorProd_succ_eq_indicator_inter (X : ℕ → Ω → α) {r : ℕ} (k : Fin (r + 1) → ℕ)
    (C : Fin (r + 1) → Set α) :
    blockIndicatorProd X k C
      = (blockCylinder X (fun i : Fin r => k i.castSucc) (fun j => C j.castSucc)
          ∩ X (k (Fin.last r)) ⁻¹' C (Fin.last r)).indicator (fun _ => (1 : ℝ)) := by
  have hsplit : blockIndicatorProd X k C
      = fun ω => blockIndicatorProd X (fun i : Fin r => k i.castSucc) (fun j => C j.castSucc) ω
          * (C (Fin.last r)).indicator (fun _ => (1 : ℝ)) (X (k (Fin.last r)) ω) := by
    funext ω
    simp only [blockIndicatorProd_apply]
    rw [Fin.prod_univ_castSucc]
  rw [hsplit, blockIndicatorProd_eq_indicator]
  funext ω
  by_cases hc : ω ∈ blockCylinder X (fun i : Fin r => k i.castSucc) (fun j => C j.castSucc) <;>
    by_cases hp : X (k (Fin.last r)) ω ∈ C (Fin.last r) <;> simp [hc, hp]

section Integral

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- The block cylinder is null-measurable when the selected coordinates are a.e. measurable. -/
theorem nullMeasurableSet_blockCylinder {μ : Measure Ω} {X : ℕ → Ω → α} {m : ℕ} {k : Fin m → ℕ}
    {C : Fin m → Set α} (hX : ∀ i, AEMeasurable (X (k i)) μ) (hC : ∀ i, MeasurableSet (C i)) :
    NullMeasurableSet (blockCylinder X k C) μ := by
  rw [blockCylinder, Set.ofPred_forall]
  exact NullMeasurableSet.iInter fun i => (hX i).nullMeasurableSet_preimage (hC i)

/-- The indicator product is integrable under a finite measure (a.e.-measurable coordinates). -/
theorem integrable_blockIndicatorProd {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α} {m : ℕ}
    {k : Fin m → ℕ} {C : Fin m → Set α} (hX : ∀ i, AEMeasurable (X (k i)) μ)
    (hC : ∀ i, MeasurableSet (C i)) : Integrable (blockIndicatorProd X k C) μ := by
  rw [blockIndicatorProd_eq_indicator]
  exact (integrable_const (1 : ℝ)).indicator₀ (nullMeasurableSet_blockCylinder hX hC)

/-- A product of indicators along any selection {lean}`s` of a process with a.e. measurable selected
coordinates is integrable under a finite measure: {name}`integrable_blockIndicatorProd` read through
{name}`blockIndicatorProd_apply`. -/
theorem integrable_prod_indicator_comp {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → α}
    {r : ℕ} {s : Fin r → ℕ} (hX : ∀ i, AEMeasurable (X (s i)) μ) {B : Fin r → Set α}
    (hB : ∀ i, MeasurableSet (B i)) :
    Integrable (fun ω => ∏ i, (B i).indicator (fun _ => (1 : ℝ)) (X (s i) ω)) μ :=
  (integrable_blockIndicatorProd hX hB).congr
    (ae_of_all _ fun ω => blockIndicatorProd_apply X s B ω)

/-- *The block law of a rectangle is the lintegral of the block-cylinder indicator.* For
a.e.-measurable selected coordinates,
$`\int^{-} \mathbf{1}_{\operatorname{blockCylinder}(X, k, C)}(\omega)\, d\mu = \operatorname{blockLaw}(\mu, X, k, \prod_i C(i))`.
Being an $`\mathbb{R}\ge0\infty` lintegral, this is the honest identity for an *arbitrary* measure
(no finiteness needed). -/
@[grind =>]
theorem lintegral_blockCylinder_indicator {μ : Measure Ω} {X : ℕ → Ω → α} {m : ℕ}
    {k : Fin m → ℕ} {C : Fin m → Set α} (hX : ∀ i, AEMeasurable (X (k i)) μ)
    (hC : ∀ i, MeasurableSet (C i)) :
    ∫⁻ ω, (blockCylinder X k C).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
      = blockLaw μ X k (Set.univ.pi C) := by
  rw [lintegral_indicator_const₀ (nullMeasurableSet_blockCylinder hX hC), one_mul,
    blockLaw_blockCylinder X hX hC]

/-- The real (Bochner) integral of the indicator product is the block law of the rectangle:
$`\int \prod_i \mathbf{1}_{C(i)}(X(k(i), \omega))\, d\mu = \operatorname{toReal}(\operatorname{blockLaw}(\mu, X, k, \prod_i C(i)))`
— the real ({name}`ENNReal.toReal`) form of the $`\mathbb{R}\ge0\infty` identity
{name}`lintegral_blockCylinder_indicator` (integrability under a finite measure is
{name}`integrable_blockIndicatorProd`). -/
@[grind =>]
theorem integral_blockIndicatorProd {μ : Measure Ω} {X : ℕ → Ω → α} {m : ℕ}
    {k : Fin m → ℕ} {C : Fin m → Set α} (hX : ∀ i, AEMeasurable (X (k i)) μ)
    (hC : ∀ i, MeasurableSet (C i)) :
    ∫ ω, blockIndicatorProd X k C ω ∂μ = (blockLaw μ X k (Set.univ.pi C)).toReal := by
  rw [blockIndicatorProd_eq_indicator,
    integral_indicator₀ (nullMeasurableSet_blockCylinder hX hC), setIntegral_const,
    blockLaw_blockCylinder X hX hC]
  simp [Measure.real]

/-- The mass of the intersection of a set with a block cylinder is the integral over the set of the
indicator product of the selected coordinates:
$`\operatorname{toReal}(\mu(A \cap \operatorname{blockCylinder}(X, k, C))) = \int_{A} \prod_i \mathbf{1}_{C(i)}(X(k(i), \omega))\, d\mu`.
-/
theorem toReal_measure_inter_blockCylinder_eq_setIntegral_blockIndicatorProd {μ : Measure Ω}
    {X : ℕ → Ω → α} {m : ℕ} {k : Fin m → ℕ} {C : Fin m → Set α}
    (A : Set Ω) (hX : ∀ i, AEMeasurable (X (k i)) μ) (hC : ∀ i, MeasurableSet (C i)) :
    (μ (A ∩ blockCylinder X k C)).toReal = ∫ ω in A, blockIndicatorProd X k C ω ∂μ := by
  have hX' : ∀ i, AEMeasurable (X (k i)) (μ.restrict A) := fun i =>
    (hX i).mono_measure Measure.restrict_le_self
  rw [integral_blockIndicatorProd hX' hC, blockLaw_blockCylinder X hX' hC,
    Measure.restrict_apply₀ (nullMeasurableSet_blockCylinder hX' hC), Set.inter_comm]

end Integral

/-! ## Prefix events

The event that the first $`n` values of a process spell a word
$`w : \operatorname{Fin}(n) \to \alpha` is the block cylinder of the singletons $`\{w(i)\}` on the
first $`n` coordinates. It is stated below as a set-builder, the form in which laws of words are
given. -/

/-- The event $`X(n) = c` within the prefix event of a word {lean}`w` of length {lean}`n` is the
prefix event of the word {forward_lean}`Fin.snoc w c`. -/
theorem setOf_inter_prefix_eq_prefix_snoc (X : ℕ → Ω → α) {n : ℕ} (w : Fin n → α) (c : α) :
    {ω | X n ω = c} ∩ {ω | ∀ i : Fin n, X i ω = w i} =
      {ω | ∀ i : Fin (n + 1), X i ω = (Fin.snoc w c : Fin (n + 1) → α) i} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  exact and_comm

/-- The prefix event of a word of length {lean}`n` is measurable for every σ-algebra for which the
first {lean}`n` values of the process are measurable. -/
theorem measurableSet_setOf_forall_fin_eq [MeasurableSpace α] [MeasurableSingletonClass α]
    {X : ℕ → Ω → α} {m : MeasurableSpace Ω} {n : ℕ} (hX : ∀ i : Fin n, Measurable[m] (X i))
    (w : Fin n → α) : MeasurableSet[m] {ω | ∀ i : Fin n, X i ω = w i} := by
  simpa only [blockCylinder, Set.mem_singleton_iff] using
    measurableSet_blockCylinder hX fun i => measurableSet_singleton (w i)

/-- On the prefix event of a word {lean}`w` of length {lean}`n`, the indicator of $`X(n) = c`
integrates to {lean}`μ.real` of the prefix event of {forward_lean}`Fin.snoc w c`, the real-valued
measure ($`0` if the event has infinite measure). -/
theorem _root_.AEMeasurable.setIntegral_indicator_prefix [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ}
    (hX : AEMeasurable (X n) μ) (w : Fin n → α) (c : α) :
    ∫ ω in {ω | ∀ i : Fin n, X i ω = w i}, {ω | X n ω = c}.indicator (fun _ => (1 : ℝ)) ω ∂μ =
      μ.real {ω | ∀ i : Fin (n + 1), X i ω = (Fin.snoc w c : Fin (n + 1) → α) i} := by
  have hm : NullMeasurableSet {ω | X n ω = c} (μ.restrict {ω | ∀ i : Fin n, X i ω = w i}) :=
    (hX.nullMeasurableSet_preimage (measurableSet_singleton c)).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  rw [integral_indicator₀ hm, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.real,
    Measure.restrict_apply₀ hm, setOf_inter_prefix_eq_prefix_snoc]

end Probability

end TauCeti
