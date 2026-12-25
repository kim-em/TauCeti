/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Measure.IntegerValued.Configuration
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Factorial powers of a measure

The $`n`th factorial power $`\mu^{(n)}` of a finite counting measure $`\mu = \sum_i \delta_{x_i}`, a
sum over a finite index type $`\iota`, is the measure on {forward_lean}`Fin n → X` that counts the
ordered $`n`-tuples of distinct points of $`\mu`, a point of mass $`m` counting as $`m` separate
points: it is the sum of $`\delta_{(x_{\sigma(0)}, \ldots, x_{\sigma(n - 1)})}` over the injective
maps $`\sigma : \operatorname{Fin}(n) \hookrightarrow \iota`. Its values on products of disjoint
windows are the factorial moments $`\prod_j \mu(B_j)^{(n_j)}` of the counts, and its expectations
along a point process are the factorial moment measures.

Following Last and Penrose, {forward_lean}`MeasureTheory.Measure.factorialMeasure μ n` is defined
by the recursion of their Lemma 4.2, which makes sense for every measure: $`\mu^{(0)}` is the point
mass at the empty tuple and
$`\mu^{(n+1)} = (\mu^{(n)} \otimes \mu) \circ \operatorname{snoc}^{-1} - \sum_{j < n} \mu^{(n)} \circ (x \mapsto \operatorname{snoc}(x, x_j))^{-1}`,
where {name}`Fin.snoc` appends an entry and the subtraction is
{name}`MeasureTheory.Measure.instSub`. The first term appends every point of $`\mu` to every tuple
of $`\mu^{(n)}`, and the subtracted terms are the appended points that repeat an entry of the
tuple. For a finite counting measure the subtracted measure lies
below the first term, and {forward}`MeasureTheory.Measure.factorialMeasure_sum_dirac` identifies the
recursion with the sum over injective tuples. For other measures the recursion still defines a
measure, but it need not carry this combinatorial meaning: for an infinite point measure such as
$`\sum_{i : \mathbb{N}} \delta_a = \infty \cdot \delta_a` both terms are
$`\infty \cdot \delta_{(a, a)}`, so the subtraction gives $`\mu^{(2)} = 0`.

## Main definitions

* {forward_lean}`MeasureTheory.Measure.factorialMeasure μ n`: the $`n`th factorial power of
  $`\mu`, a measure on {forward_lean}`Fin n → X`.

## Main statements

* {forward}`MeasureTheory.Measure.factorialMeasure_restrict`: for s-finite $`\mu` and measurable
  $`W`, the factorial powers of $`\mu` restricted to $`W` are the factorial powers of $`\mu`
  restricted to $`W^n`.
* {forward}`MeasureTheory.Measure.factorialMeasure_sum_dirac`: the factorial powers of
  $`\sum_i \delta_{x_i}` over a finite index type are the sums of $`\delta_{x \circ \sigma}` over
  the injective tuples $`\sigma` of indices.
* {forward}`TauCeti.factorialMeasure_configurationMeasure`: the same formula for the measure
  {name}`TauCeti.configurationMeasure` $`\langle k, x \rangle` of a configuration
  {forward_lean}`x : Fin k → X`.
* {forward}`MeasureTheory.Measure.factorialMeasure_sum_dirac_univ`: the $`n`th factorial power of a
  sum of $`k` point masses has total mass $`k^{(n)} = k (k - 1) \cdots (k - n + 1)`.

## References

* G. Last and M. Penrose, _Lectures on the Poisson Process_, Cambridge University Press, 2018,
  (4.4)–(4.7), p. 28, and Lemma 4.2 and Proposition 4.3, p. 29.
-/

public section

noncomputable section

open Set TauCeti.MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The {lean}`n`th *factorial power* $`\mu^{(n)}` of a measure {lean}`μ`, a measure on
{lean}`Fin n → X`, by the recursion $`\mu^{(0)} = \delta_\emptyset` and
$`\mu^{(n+1)} = (\mu^{(n)} \otimes \mu) \circ \operatorname{snoc}^{-1} - \sum_{j < n} \mu^{(n)} \circ (x \mapsto \operatorname{snoc}(x, x_j))^{-1}`
of Last and Penrose. For a finite sum $`\sum_i \delta_{x_i}` over a finite index type it counts the
ordered tuples of distinct indices, that is, of distinct points with multiplicity, a point of mass
$`m` counting as $`m` separate points ({forward}`MeasureTheory.Measure.factorialMeasure_sum_dirac`).
-/
def factorialMeasure (μ : Measure X) : (n : ℕ) → Measure (Fin n → X)
  | 0 => dirac finZeroElim
  | n + 1 =>
      ((factorialMeasure μ n).prod μ).map (fun p ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) -
        ∑ j : Fin n, (factorialMeasure μ n).map (fun x ↦ Fin.snoc (α := fun _ ↦ X) x (x j))

variable (μ : Measure X)

/-- The zeroth factorial power is the point mass at the empty tuple. -/
@[simp]
theorem factorialMeasure_zero : factorialMeasure μ 0 = dirac finZeroElim := by
  rw [factorialMeasure]

/-- The recursion defining the factorial powers: append every point of {lean}`μ` to every tuple of
$`\mu^{(n)}`, then remove the appended points that repeat an entry of the tuple. -/
theorem factorialMeasure_succ (n : ℕ) :
    factorialMeasure μ (n + 1) =
      ((factorialMeasure μ n).prod μ).map (fun p ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) -
        ∑ j : Fin n, (factorialMeasure μ n).map (fun x ↦ Fin.snoc (α := fun _ ↦ X) x (x j)) := by
  rw [factorialMeasure]

/-- The factorial powers of an s-finite measure are s-finite: each lies below the image of a
product of s-finite measures. -/
instance [SFinite μ] (n : ℕ) : SFinite (factorialMeasure μ n) := by
  induction n with
  | zero => rw [factorialMeasure_zero]; infer_instance
  | succ n ih =>
    rw [factorialMeasure_succ]
    exact sfinite_of_absolutelyContinuous (absolutelyContinuous_of_le sub_le)

/-- The first factorial power is {lean}`μ` itself, carried to the one-entry tuples. -/
@[simp]
theorem factorialMeasure_one [SFinite μ] : factorialMeasure μ 1 = μ.map fun x _ ↦ x := by
  rw [factorialMeasure_succ, factorialMeasure_zero, dirac_prod, Finset.univ_eq_empty,
    Finset.sum_empty, Measure.sub_zero, map_map (measurable_finSnoc _) measurable_prodMk_left]
  simp only [Function.comp_def, Fin.snoc_zero]

/-- *Restriction.* The factorial powers of {lean}`μ` restricted to a measurable window {lean}`W` are
the factorial powers of {lean}`μ` restricted to the tuples with all entries in {lean}`W`. -/
theorem factorialMeasure_restrict [SFinite μ] {W : Set X} (hW : MeasurableSet W) (n : ℕ) :
    factorialMeasure (μ.restrict W) n = (factorialMeasure μ n).restrict (univ.pi fun _ ↦ W) := by
  induction n with
  | zero =>
    rw [show (univ.pi fun _ : Fin 0 ↦ W) = univ from eq_univ_of_forall fun _ i ↦ i.elim0,
      restrict_univ, factorialMeasure_zero, factorialMeasure_zero]
  | succ n ih =>
    have hWn : MeasurableSet (univ.pi fun _ : Fin (n + 1) ↦ W) := .univ_pi fun _ ↦ hW
    have hpre : (fun p : (Fin n → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) ⁻¹'
        univ.pi (fun _ ↦ W) = univ.pi (fun _ ↦ W) ×ˢ W := by
      ext p
      simp [Fin.forall_fin_succ', and_comm]
    have hpre' (j : Fin n) : (fun x : Fin n → X ↦ Fin.snoc (α := fun _ ↦ X) x (x j)) ⁻¹'
        univ.pi (fun _ ↦ W) = univ.pi fun _ ↦ W := by
      ext x
      simp only [mem_preimage, mem_univ_pi, Fin.forall_fin_succ', Fin.snoc_castSucc,
        Fin.snoc_last, and_iff_left_iff_imp]
      exact fun h ↦ h j
    simp_rw [factorialMeasure_succ, ih, restrict_sub_eq_restrict_sub_restrict hWn,
      restrict_map (measurable_finSnoc _) hWn, hpre, prod_restrict,
      ← sum_fintype, restrict_sum_of_countable,
      restrict_map (measurable_finSnoc_apply_self _) hWn, hpre']

/-- *Factorial powers of a counting measure.* The {lean}`n`th factorial power of
$`\sum_i \delta_{x_i}` is the sum of the point masses at the tuples $`x \circ \sigma` over the
injective tuples $`\sigma` of indices: it counts the ordered {lean}`n`-tuples of distinct points, a
repeated point $`x_i = x_j` with $`i \ne j` counting as two points. -/
@[simp]
theorem factorialMeasure_sum_dirac {ι : Type*} [Fintype ι] (x : ι → X) (n : ℕ) :
    factorialMeasure (∑ i, dirac (x i)) n = ∑ σ : Fin n ↪ ι, dirac (x ∘ σ) := by
  classical
  induction n with
  | zero =>
    rw [factorialMeasure_zero, Fintype.sum_subsingleton _ Function.Embedding.ofIsEmpty]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    let y (σ : Fin n ↪ ι) (i : ι) : Fin (n + 1) → X := Fin.snoc (α := fun _ ↦ X) (x ∘ σ) (x i)
    -- appending every point of `μ` to every injective `n`-tuple
    have hA : ((∑ σ : Fin n ↪ ι, dirac (x ∘ σ)).prod (∑ i, dirac (x i))).map
        (fun p ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) = ∑ σ : Fin n ↪ ι, ∑ i, dirac (y σ i) := by
      rw [← sum_fintype, ← sum_fintype, prod_sum, map_sum (measurable_finSnoc _).aemeasurable,
        sum_fintype, Fintype.sum_prod_type]
      simp [y, dirac_prod_dirac, map_dirac' (measurable_finSnoc _)]
    -- appending an entry of the tuple
    have hD : ∑ j : Fin n, (∑ σ : Fin n ↪ ι, dirac (x ∘ σ)).map
        (fun z ↦ Fin.snoc (α := fun _ ↦ X) z (z j)) =
        ∑ σ : Fin n ↪ ι, ∑ j, dirac (y σ (σ j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_finset_sum' (measurable_finSnoc_apply_self j).aemeasurable]
      simp [y, map_dirac' (measurable_finSnoc_apply_self j)]
    -- the appended point is a new point or an entry of the tuple
    have hsplit (σ : Fin n ↪ ι) : ∑ i, dirac (y σ i) =
        ∑ i ∈ ({i | i ∉ range σ} : Finset ι), dirac (y σ i) + ∑ j, dirac (y σ (σ j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∉ range σ),
        ← Finset.sum_map Finset.univ σ fun i ↦ dirac (y σ i)]
      congr 2
      ext i
      simp
    rw [factorialMeasure_succ, ih, hA, hD, Finset.sum_congr rfl fun σ _ ↦ hsplit σ,
      Finset.sum_add_distrib, Measure.add_sub_cancel,
      Fintype.sum_embedding_snoc n fun τ ↦ dirac (x ∘ τ)]
    simp only [y, Fin.comp_snoc]

/-- The {lean}`n`th factorial power of $`\sum_i \delta_{x_i}` gives a measurable set {lean}`s` of
tuples the number of injective tuples $`\sigma` of indices with $`x \circ \sigma \in s`. -/
theorem factorialMeasure_sum_dirac_apply {ι : Type*} [Fintype ι] (x : ι → X) (n : ℕ)
    {s : Set (Fin n → X)} (hs : MeasurableSet s) :
    factorialMeasure (∑ i, dirac (x i)) n s = Nat.card {σ : Fin n ↪ ι // x ∘ σ ∈ s} := by
  classical
  rw [factorialMeasure_sum_dirac]
  simp [dirac_apply' _ hs, indicator_apply, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- On a product of measurable windows $`s(i)`, the {lean}`n`th factorial power of
$`\sum_i \delta_{x_i}` is the number of injective tuples $`\sigma` of indices whose $`i`th point
$`x(\sigma(i))` lies in $`s(i)`. -/
theorem factorialMeasure_sum_dirac_univ_pi {ι : Type*} [Fintype ι] (x : ι → X) {n : ℕ}
    {s : Fin n → Set X} (hs : ∀ i, MeasurableSet (s i)) :
    factorialMeasure (∑ i, dirac (x i)) n (univ.pi s) =
      Nat.card {σ : Fin n ↪ ι // ∀ i, x (σ i) ∈ s i} := by
  rw [factorialMeasure_sum_dirac_apply x n (.univ_pi hs)]
  simp

/-- The {lean}`n`th factorial power of a sum of $`k` point masses has total mass the falling
factorial $`k^{(n)} = k (k - 1) \cdots (k - n + 1)`, which vanishes for $`n > k`. -/
theorem factorialMeasure_sum_dirac_univ {ι : Type*} [Fintype ι] (x : ι → X) (n : ℕ) :
    factorialMeasure (∑ i, dirac (x i)) n univ = (Fintype.card ι).descFactorial n := by
  rw [factorialMeasure_sum_dirac_apply x n .univ]
  simp [Fintype.card_embedding_eq]

/-- A point of mass {lean}`k` has as {lean}`n`th factorial power the point mass at the constant
tuple, with weight the falling factorial $`k^{(n)}`; for instance
$`(3\delta_a)^{(3)} = 6 \delta_{(a, a, a)}`. -/
@[simp]
theorem factorialMeasure_nsmul_dirac (k : ℕ) (a : X) (n : ℕ) :
    factorialMeasure (k • dirac a) n = k.descFactorial n • dirac fun _ ↦ a := by
  have h : k • dirac a = ∑ _ : Fin k, dirac a := by simp
  rw [h, factorialMeasure_sum_dirac (fun _ : Fin k ↦ a)]
  simp [Function.comp_def, Fintype.card_embedding_eq]

end MeasureTheory.Measure

namespace TauCeti

/-- *Factorial powers of a configuration.* The {lean}`n`th factorial power of the measure
$`\sum_i \delta_{x_i}` of a configuration {lean}`x : Fin k → X` is the sum of the point masses at
its injective subtuples $`x \circ \sigma`. -/
@[simp]
theorem factorialMeasure_configurationMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (x : Fin k → X) (n : ℕ) :
    (configurationMeasure ⟨k, x⟩).factorialMeasure n =
      ∑ σ : Fin n ↪ Fin k, MeasureTheory.Measure.dirac (x ∘ σ) := by
  rw [configurationMeasure_def, MeasureTheory.Measure.factorialMeasure_sum_dirac]

end TauCeti
