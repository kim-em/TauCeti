/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.AEMeasurable
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Tactic.Measurability
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-dimensional and path laws of a process

For a process $`X : \mathbb{N} \to \Omega \to \alpha` on a measure space $`(\Omega, \mu)`, this file
defines its laws as measures on finite tuples and on path space $`\mathbb{N} \to \alpha`, together
with the elementary path-space maps used to compare them:

* {forward (full := TauCeti.Probability.blockLaw)}`blockLaw` $`\mu\,X\,k` — the law of the finite
  selection $`(X (k 0), \ldots, X (k (m - 1)))`, for an arbitrary index type;
* {forward (full := TauCeti.Probability.prefixLaw)}`prefixLaw` $`\mu\,X\,n` — the law of the first
  $`n` coordinates;
* {forward (full := TauCeti.Probability.pathLaw)}`pathLaw` $`\mu\,X` — the law of the whole path
  $`\omega \mapsto (i \mapsto X i \omega)`;
* {forward (full := TauCeti.Probability.blockLaw_congr)}`blockLaw_congr`,
  {forward (full := TauCeti.Probability.prefixLaw_congr)}`prefixLaw_congr`,
  {forward (full := TauCeti.Probability.pathLaw_congr)}`pathLaw_congr` — invariance of these laws
  under coordinatewise almost-everywhere equality;
* {forward (full := TauCeti.Probability.prefixLaw_singleton_eq_measure)}`prefixLaw_singleton_eq_measure`,
  {forward (full := TauCeti.Probability.prefixLaw_singleton_cond_initial_mem)}`prefixLaw_singleton_cond_initial_mem`
  — the mass of a finite path, and its mass after conditioning on an event of the initial state;
* {forward_lean (ns := TauCeti.Probability)}`prefixProj α n`,
  {forward_lean (ns := TauCeti.Probability)}`shift α`,
  {forward_lean (ns := TauCeti.Probability)}`permReindex π` — the prefix projection, the one-sided
  left shift, and reindexing by a permutation of time; the left shift is the one-step symbolic shift
  ({forward (full := TauCeti.Probability.fullShift_shift_one_eq_shift)}`fullShift_shift_one_eq_shift`);
* {forward (full := TauCeti.Probability.prefixSplitEquiv)}`prefixSplitEquiv` $`r` — the measurable
  equivalence splitting a path into its length-$`r` prefix and its tail from index $`r`;
* {forward (full := TauCeti.Probability.map_finSnoc_map_prefix_eval)}`map_finSnoc_map_prefix_eval` —
  appending the coordinate at time $`n` to the first $`n` coordinates with {name}`Fin.snoc` turns
  their joint law into the law of the first $`n + 1`.

The definitions are hypothesis-light; measurability hypotheses enter only in the lemmas that compose
{name (full := MeasureTheory.Measure.map)}`Measure.map`s
({forward (full := TauCeti.Probability.map_prefixProj_pathLaw)}`map_prefixProj_pathLaw`,
{forward (full := TauCeti.Probability.map_blockLaw)}`map_blockLaw`,
{forward (full := TauCeti.Probability.map_reindex_pathLaw)}`map_reindex_pathLaw`,
{forward}`MeasureTheory.Measure.map_permReindex_pathLaw`, …). Nothing here mentions a symmetry of
the process: the exchangeability predicates built on these laws live in
{module -checked}`TauCeti.Probability.Exchangeability.Basic`.

The laws and path-space maps are adapted from the
[cameronfreer/exchangeability](https://github.com/cameronfreer/exchangeability) sources pinned at
[e0532e59ceff23edab44dda9ab0655debbc9cc22](https://github.com/cameronfreer/exchangeability/commit/e0532e59ceff23edab44dda9ab0655debbc9cc22),
with Tau Ceti API names and hypotheses;
{forward (full := TauCeti.Probability.prefixSplitEquiv)}`prefixSplitEquiv` is not taken from those
sources.
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace Probability

variable {Ω α β ι : Type*}

section

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- The finite-dimensional law of a family along a coordinate selection {lean}`k`.

The index type is arbitrary: nothing about a finite selection needs the indices to be natural
numbers, so families over an arbitrary index type can select from it. Sequence-level users get
the $`\iota = \mathbb{N}` case by unification. -/
def blockLaw (μ : Measure Ω) (X : ι → Ω → α) {m : ℕ} (k : Fin m → ι) :
    Measure (Fin m → α) :=
  μ.map fun ω i => X (k i) ω

/-- The law of the first {lean}`n` coordinates of a process. -/
@[expose]
def prefixLaw (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ) : Measure (Fin n → α) :=
  blockLaw μ X fun i : Fin n => i.val

/-- The law of the whole process as a measure on path space. -/
@[expose]
def pathLaw (μ : Measure Ω) (X : ℕ → Ω → α) : Measure (ℕ → α) :=
  μ.map fun ω i => X i ω

@[simp]
theorem blockLaw_def (μ : Measure Ω) (X : ι → Ω → α) {m : ℕ} (k : Fin m → ι) :
    blockLaw μ X k = μ.map (fun ω i => X (k i) ω) := by
  rfl

-- Annotated `@[grind =>]` rather than `@[simp]`: `blockLaw_def` already simp-normalizes
-- `blockLaw μ X k` to `μ.map …` (so a `@[simp]` here would be shadowed), and the preimage form
-- needs the a.e.-measurability side condition `hXk`, which `simp` cannot discharge.
/-- The block law of {lean}`X` along {lean}`k`, evaluated on any measurable set {lean}`S`, is the
measure of its coordinate-wise preimage. This is the characteristic evaluation of {name}`blockLaw`
as a pushforward; {forward}`blockLaw_apply_rectangle` is the rectangle specialization. -/
@[grind =>]
theorem blockLaw_apply_of_measurable (μ : Measure Ω) (X : ι → Ω → α) {m : ℕ} (k : Fin m → ι)
    (hXk : ∀ i, AEMeasurable (X (k i)) μ) {S : Set (Fin m → α)} (hS : MeasurableSet S) :
    blockLaw μ X k S = μ ((fun ω i => X (k i) ω) ⁻¹' S) := by
  rw [blockLaw_def, Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hXk) hS]

/-- The block law of {lean}`X` along {lean}`k`, evaluated on a measurable rectangle
{lean}`Set.univ.pi B`, is the measure of the coordinate-wise preimage
{lean}`{ω | ∀ i, X (k i) ω ∈ B i}` — the rectangle specialization of
{name}`blockLaw_apply_of_measurable`. -/
@[grind =>]
theorem blockLaw_apply_rectangle (μ : Measure Ω) (X : ι → Ω → α) {m : ℕ} (k : Fin m → ι)
    (hXk : ∀ i, AEMeasurable (X (k i)) μ) (B : Fin m → Set α) (hB : ∀ i, MeasurableSet (B i)) :
    blockLaw μ X k (Set.univ.pi B) = μ {ω | ∀ i, X (k i) ω ∈ B i} := by
  rw [blockLaw_apply_of_measurable μ X k hXk (MeasurableSet.univ_pi hB)]
  exact congrArg μ (Set.ext fun ω => by simp)

@[simp]
theorem prefixLaw_def (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ) :
    prefixLaw μ X n = blockLaw μ X (fun i : Fin n => i.val) :=
  rfl

/-- A block law of a family under a finite measure is finite. -/
instance isFiniteMeasure_blockLaw (μ : Measure Ω) [IsFiniteMeasure μ] (X : ι → Ω → α) {m : ℕ}
    (k : Fin m → ι) : IsFiniteMeasure (blockLaw μ X k) := by
  rw [blockLaw_def]
  infer_instance

/-- A prefix law of a process under a finite measure is finite. -/
instance isFiniteMeasure_prefixLaw (μ : Measure Ω) [IsFiniteMeasure μ] (X : ℕ → Ω → α)
    (n : ℕ) : IsFiniteMeasure (prefixLaw μ X n) :=
  isFiniteMeasure_blockLaw μ X _

/-- A block law of a family under a probability measure is a probability measure. -/
instance isProbabilityMeasure_blockLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → α)
    {m : ℕ} (k : Fin m → ι) : IsProbabilityMeasure (blockLaw μ X k) := by
  rw [blockLaw_def]
  infer_instance

/-- A prefix law of a process under a probability measure is a probability measure. -/
instance isProbabilityMeasure_prefixLaw (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → α)
    (n : ℕ) : IsProbabilityMeasure (prefixLaw μ X n) :=
  isProbabilityMeasure_blockLaw μ X _

/-- The mass of a finite path, as the measure of the event that the process spells it out:
{lean}`prefixLaw μ X n {w} = μ {ω | ∀ i, X i.val ω = w i}`. The singleton specialization of
{name}`blockLaw_apply_of_measurable` along the prefix selection. -/
theorem prefixLaw_singleton_eq_measure [MeasurableSingletonClass α] {μ : Measure Ω}
    {X : ℕ → Ω → α} {n : ℕ} (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) (w : Fin n → α) :
    prefixLaw μ X n {w} = μ {ω | ∀ i : Fin n, X i.val ω = w i} := by
  rw [prefixLaw_def, blockLaw_apply_of_measurable μ X (fun i : Fin n => i.val) hX
    (measurableSet_singleton w)]
  exact congrArg μ (Set.ext fun ω => by simp [funext_iff, eq_comm])

/-- The law of the first {lean}`n` states at a single finite path {lean}`w` is the measure of the
event that the process follows any sequence {lean}`w'` extending that path. -/
theorem prefixLaw_singleton_eq_measure_setOf [MeasurableSingletonClass α] {μ : Measure Ω}
    {X : ℕ → Ω → α} {n : ℕ} (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) (w : Fin n → α)
    (w' : ℕ → α) (hfin : ∀ (j : ℕ) (hj : j < n), w' j = w ⟨j, hj⟩) :
    prefixLaw μ X n {w} = μ {ω | ∀ j < n, X j ω = w' j} := by
  rw [prefixLaw_singleton_eq_measure hX w]
  exact congrArg μ (Set.ext fun ω => Fin.forall_iff.trans (forall₂_congr fun j hj => by
    rw [hfin j hj]))

open Classical ProbabilityTheory in
/-- The mass of a finite path after conditioning on an initial-state event. Paths whose initial
state lies outside the conditioning set have zero mass, including when the conditioning event
itself has zero mass. -/
theorem prefixLaw_singleton_cond_initial_mem [MeasurableSingletonClass α] {μ : Measure Ω}
    {X : ℕ → Ω → α} {S : Set α} (n : ℕ) (hX : ∀ i : Fin (n + 1), AEMeasurable (X i.val) μ)
    (w : Fin (n + 1) → α) :
    prefixLaw μ[|{ω | X 0 ω ∈ S}] X (n + 1) {w} =
      (μ {ω | X 0 ω ∈ S})⁻¹ *
        (if w 0 ∈ S then prefixLaw μ X (n + 1) {w} else 0) := by
  let s : Set Ω := {ω | X 0 ω ∈ S}
  have hXcond : ∀ i : Fin (n + 1), AEMeasurable (X i.val) μ[|s] := fun i =>
    (hX i).mono_ac cond_absolutelyContinuous
  -- `ProbabilityTheory.cond_apply` asks for a measurable conditioning event; instead the
  -- set of paths is null measurable, being a finite intersection of coordinate preimages
  have hpath : NullMeasurableSet {ω | ∀ i : Fin (n + 1), X i.val ω = w i} (μ.restrict s) := by
    rw [Set.ofPred_forall]
    exact (NullMeasurableSet.iInter fun i =>
      (hX i).nullMeasurableSet_preimage (measurableSet_singleton (w i))).mono_ac
        Measure.restrict_le_self.absolutelyContinuous
  rw [prefixLaw_singleton_eq_measure hXcond, ProbabilityTheory.cond, _root_.smul_apply,
    Measure.restrict_apply₀ hpath, smul_eq_mul, prefixLaw_singleton_eq_measure hX]
  -- a path spelling out `w` starts at `w 0`, so it lies in `s` exactly when `w 0 ∈ S`
  have h0 : ∀ ω ∈ {ω | ∀ i : Fin (n + 1), X i.val ω = w i}, X 0 ω = w 0 := fun ω hp => hp 0
  split_ifs with hw
  · rw [Set.inter_eq_left.2 fun ω hp => by simpa [s, h0 ω hp] using hw]
  · rw [Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_left.2 fun ω hp (hs : ω ∈ s) =>
      hw (by simpa [s, h0 ω hp] using hs)), measure_empty]

@[simp]
theorem pathLaw_def (μ : Measure Ω) (X : ℕ → Ω → α) :
    pathLaw μ X = μ.map (fun ω i => X i ω) :=
  rfl

/-! ## Congruence -/

/-- Coordinatewise a.e. equal families have the same finite-dimensional block laws. -/
theorem blockLaw_congr {μ : Measure Ω} {X Y : ι → Ω → α} (h : ∀ i, X i =ᵐ[μ] Y i) {m : ℕ}
    (k : Fin m → ι) : blockLaw μ X k = blockLaw μ Y k := by
  rw [blockLaw_def, blockLaw_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 fun i : Fin m => h (k i)] with ω hω using funext hω

/-- Coordinatewise a.e. equal processes have the same prefix laws. -/
theorem prefixLaw_congr {μ : Measure Ω} {X Y : ℕ → Ω → α} (h : ∀ i, X i =ᵐ[μ] Y i) (n : ℕ) :
    prefixLaw μ X n = prefixLaw μ Y n := by
  rw [prefixLaw_def, prefixLaw_def]
  exact blockLaw_congr h _

/-- Coordinatewise a.e. equal processes have the same path law. -/
theorem pathLaw_congr {μ : Measure Ω} {X Y : ℕ → Ω → α} (h : ∀ i, X i =ᵐ[μ] Y i) :
    pathLaw μ X = pathLaw μ Y := by
  rw [pathLaw_def, pathLaw_def]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 h] with ω hω using funext hω

/-- The path law of the coordinate process on path space is the law itself. -/
theorem pathLaw_coord (ρ : Measure (ℕ → α)) : pathLaw ρ (fun i (x : ℕ → α) => x i) = ρ := by
  rw [pathLaw_def]; exact Measure.map_id'

end

/-- Projection from path space to the first {lean}`n` coordinates. -/
@[expose]
def prefixProj (α : Type*) (n : ℕ) (x : ℕ → α) : Fin n → α :=
  fun i => x i.val

@[simp]
theorem prefixProj_apply (n : ℕ) (x : ℕ → α) (i : Fin n) :
    prefixProj α n x i = x i.val :=
  rfl

/-- The left shift on one-sided path space. -/
@[expose]
def shift (α : Type*) (x : ℕ → α) : ℕ → α :=
  fun n => x (n + 1)

@[simp]
theorem shift_apply (x : ℕ → α) (n : ℕ) : shift α x n = x (n + 1) :=
  rfl

/-- The one-step symbolic shift on one-sided sequences is the shift on process paths. -/
theorem fullShift_shift_one_eq_shift :
    (SymbolicDynamics.FullShift.shift (1 : ℕ) : (ℕ → α) → ℕ → α) = shift α := by
  funext x k
  simp only [SymbolicDynamics.FullShift.shift_apply, shift_apply, Nat.add_comm 1 k]

/-- Reindex a one-sided path by a permutation of time. -/
@[expose]
def permReindex (π : Equiv.Perm ℕ) (x : ℕ → α) : ℕ → α :=
  fun n => x (π n)

@[simp]
theorem permReindex_apply (π : Equiv.Perm ℕ) (x : ℕ → α) (n : ℕ) :
    permReindex π x n = x (π n) :=
  rfl

/-- Composing {lean}`permReindex π` after {lean}`permReindex σ` reindexes by $`\sigma \cdot \pi`. -/
@[simp]
theorem permReindex_permReindex (π σ : Equiv.Perm ℕ) (x : ℕ → α) :
    permReindex π (permReindex σ x) = permReindex (σ * π) x :=
  rfl

variable [MeasurableSpace Ω] [MeasurableSpace α]

/-- The prefix projection is measurable. -/
theorem measurable_prefixProj (n : ℕ) : Measurable (prefixProj α n) := by
  unfold prefixProj
  measurability

/-- The one-sided path-space shift is measurable. -/
theorem measurable_shift : Measurable (shift α) := by
  unfold shift
  measurability

/-- Split a sequence into its length-{lean}`r` prefix {lean}`Fin r → α` and the tail
$`\mathbb{N} \to \alpha` from index {lean}`r`, as a measurable equivalence. The forward map sends
$`f` to $`(i \mapsto f(i), j \mapsto f(r + j))`; its inverse glues a prefix/tail pair back into a
sequence, taking coordinates below {lean}`r` from the prefix and the rest (reindexed by
$`\cdot - r`) from the tail. -/
def prefixSplitEquiv (r : ℕ) : (ℕ → α) ≃ᵐ (Fin r → α) × (ℕ → α) :=
  (MeasurableEquiv.arrowCongr' (finSumNatEquiv r).symm (.refl α)).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => α)

/-- *Applying {name}`prefixSplitEquiv`*: it reads off the length-{lean}`r` prefix and the tail from
index {lean}`r`. -/
-- This is the one place that depends on the definitional form of `MeasurableEquiv.arrowCongr'` and
-- `sumPiEquivProdPi`, neither of which exposes an apply lemma. Everything else about the
-- equivalence is derived from here, so the fragile step is isolated rather than repeated.
@[simp]
theorem prefixSplitEquiv_apply (r : ℕ) (f : ℕ → α) :
    prefixSplitEquiv r f = (fun i : Fin r => f (i : ℕ), fun j : ℕ => f (r + j)) := by
  rfl

/-- The inverse of {name}`prefixSplitEquiv` glues a prefix/tail pair into a sequence: coordinates
below {lean}`r` come from the prefix {lean}`p.1`, the rest (reindexed by $`\cdot - r`) from the tail
{lean}`p.2`. -/
@[simp]
theorem prefixSplitEquiv_symm_apply (r : ℕ) (p : (Fin r → α) × (ℕ → α)) (n : ℕ) :
    (prefixSplitEquiv r).symm p n = if h : n < r then p.1 ⟨n, h⟩ else p.2 (n - r) := by
  suffices (prefixSplitEquiv r).symm p = fun n => if h : n < r then p.1 ⟨n, h⟩ else p.2 (n - r)
    from congrFun this n
  rw [MeasurableEquiv.symm_apply_eq, prefixSplitEquiv_apply]
  ext <;> simp

/-- The prefix law is the pushforward of the path law by {name}`prefixProj`. -/
theorem map_prefixProj_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : AEMeasurable (fun ω => fun i => X i ω) μ) (n : ℕ) :
    (pathLaw μ X).map (prefixProj α n) = prefixLaw μ X n := by
  rw [pathLaw_def, prefixLaw_def, blockLaw_def]
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_prefixProj n).aemeasurable hX,
    Function.comp_def]
  rfl

/-- The prefix laws of a path law are the prefix laws of the process. -/
theorem prefixLaw_pathLaw {μ : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ i, AEMeasurable (X i) μ)
    (n : ℕ) : prefixLaw (pathLaw μ X) (fun n (x : ℕ → α) => x n) n = prefixLaw μ X n := by
  rw [prefixLaw_def, blockLaw_def,
    ← map_prefixProj_pathLaw μ (AEMeasurable.of_eval hX) n]
  rfl

/-- Appending the coordinate at time {lean}`n` to the first {lean}`n` coordinates with
{name}`Fin.snoc` turns their joint law into the law of the first $`n + 1` coordinates. -/
theorem map_finSnoc_map_prefix_eval (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (n : ℕ) :
    (μ.map fun ω ↦ ((fun i : Fin n ↦ X i ω), X n ω)).map
        (fun p ↦ (Fin.snoc p.1 p.2 : Fin (n + 1) → α)) =
      μ.map fun ω (i : Fin (n + 1)) ↦ X i ω := by
  rw [AEMeasurable.map_map_of_aemeasurable (MeasureTheory.measurable_finSnoc n).aemeasurable
    ((AEMeasurable.of_eval fun i : Fin n ↦ hX i).prodMk (hX n))]
  congr 1
  funext ω
  exact (congrFun (MeasureTheory.prefix_succ_eq_finSnoc_comp n) fun k ↦ X k ω).symm

/-- A coordinatewise measurable map sends block laws to block laws. -/
theorem map_blockLaw (μ : Measure Ω) {X : ι → Ω → α} {m : ℕ} (k : Fin m → ι)
    {f : α → β} [MeasurableSpace β] (hf : Measurable f)
    (hXk : ∀ i : Fin m, AEMeasurable (X (k i)) μ) :
    (blockLaw μ X k).map (fun x : Fin m → α => fun i => f (x i)) =
      blockLaw μ (fun n ω => f (X n ω)) k := by
  rw [blockLaw_def, blockLaw_def]
  rw [AEMeasurable.map_map_of_aemeasurable]
  · rfl
  · exact (Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)).aemeasurable
  · exact AEMeasurable.of_eval hXk

/-- A coordinatewise measurable map sends prefix laws to prefix laws. -/
theorem map_prefixLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    {f : α → β} [MeasurableSpace β] (hf : Measurable f)
    (n : ℕ) (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) :
    (prefixLaw μ X n).map (fun x : Fin n → α => fun i => f (x i)) =
      prefixLaw μ (fun n ω => f (X n ω)) n :=
  map_blockLaw μ (fun i : Fin n => i.val) hf hX

/-- A coordinatewise measurable map sends path laws to path laws. -/
theorem map_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    {f : α → β} [MeasurableSpace β] (hf : Measurable f)
    (hX : ∀ i, AEMeasurable (X i) μ) :
    (pathLaw μ X).map (fun x : ℕ → α => fun i => f (x i)) =
      pathLaw μ (fun n ω => f (X n ω)) := by
  rw [pathLaw_def, pathLaw_def]
  rw [AEMeasurable.map_map_of_aemeasurable]
  · rfl
  · exact (Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)).aemeasurable
  · exact AEMeasurable.of_eval hX

/-- Push a block law forward along a coordinate reindexing: selecting the coordinates of
{lean}`blockLaw μ X k` through {lean}`g : Fin p → Fin n` yields the block law along $`k \circ g`. -/
theorem map_blockLaw_reindex (μ : Measure Ω) {X : ι → Ω → α} {n p : ℕ}
    (k : Fin n → ι) (g : Fin p → Fin n) (hXk : ∀ j : Fin n, AEMeasurable (X (k j)) μ) :
    (blockLaw μ X k).map (fun x : Fin n → α => fun i : Fin p => x (g i)) =
      blockLaw μ X (k ∘ g) := by
  rw [blockLaw_def, blockLaw_def,
    AEMeasurable.map_map_of_aemeasurable
      ((Measurable.of_eval fun i => measurable_pi_apply (g i)).aemeasurable)
      (AEMeasurable.of_eval hXk)]
  rfl

/-- Reindexing the coordinates of path space along {lean}`φ` is measurable. -/
theorem measurable_reindex (φ : ℕ → ℕ) :
    Measurable (fun x : ℕ → α => fun k => x (φ k)) :=
  Measurable.of_eval fun k => measurable_pi_apply (φ k)

/-- Reindexing a path law gives the path law of the reindexed process. -/
theorem map_reindex_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (φ : ℕ → ℕ) :
    (pathLaw μ X).map (fun x : ℕ → α => fun k => x (φ k)) =
      pathLaw μ (fun k ω => X (φ k) ω) := by
  rw [pathLaw_def, pathLaw_def]
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_reindex φ).aemeasurable
    (AEMeasurable.of_eval hX)]
  rfl

/-- Reindexing a path law by a time permutation gives the path law of the permuted process. -/
theorem _root_.MeasureTheory.Measure.map_permReindex_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (π : Equiv.Perm ℕ) :
    (pathLaw μ X).map (permReindex (α := α) π) =
      pathLaw μ (fun k ω => X (π k) ω) := by
  have hperm :
      permReindex (α := α) π = (fun x : ℕ → α => fun k => x (π k)) := by
    funext x k
    rw [permReindex_apply]
  rw [hperm]
  exact map_reindex_pathLaw μ hX π

/-- The first-{lean}`n` prefix marginal of a path-space measure reindexed by
$`\varphi : \mathbb{N} \to \mathbb{N}` is its finite coordinate marginal along
$`i \mapsto \varphi i`. This only uses coordinate reindexing, so it holds for an arbitrary function
{lean}`φ`, not just a permutation. -/
theorem _root_.MeasureTheory.Measure.map_reindex_prefixProj
    (ρ : Measure (ℕ → α)) (φ : ℕ → ℕ) (n : ℕ) :
    (ρ.map (fun x : ℕ → α => fun k => x (φ k))).map (prefixProj α n) =
      ρ.map (fun x : ℕ → α => fun i : Fin n => x (φ i.val)) := by
  rw [Measure.map_map (measurable_prefixProj n) (measurable_reindex φ)]
  rfl

/-- Projecting the {lean}`φ`-reindexed path law onto its first {lean}`n` coordinates gives the law
of the block $`(X (\varphi 0), \ldots, X (\varphi (n-1)))`. -/
theorem map_reindex_prefixProj_pathLaw (μ : Measure Ω) {X : ℕ → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) (φ : ℕ → ℕ) (n : ℕ) :
    ((pathLaw μ X).map (fun x : ℕ → α => fun k => x (φ k))).map (prefixProj α n) =
      blockLaw μ X (fun i : Fin n => φ i.val) := by
  rw [map_reindex_pathLaw μ hX φ,
    map_prefixProj_pathLaw μ (AEMeasurable.of_eval fun i => hX (φ i)) n]
  rw [prefixLaw_def, blockLaw_def, blockLaw_def]

/-- Projecting the prefix law on {lean}`Fin n` onto its first $`m \le n` coordinates (via
{name}`Fin.castLE`) gives the prefix law on {lean}`Fin m`. -/
theorem map_prefixLaw_castLE (μ : Measure Ω) {X : ℕ → Ω → α} {m n : ℕ} (hmn : m ≤ n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) :
    (prefixLaw μ X n).map (fun x : Fin n → α => fun i : Fin m => x (Fin.castLE hmn i)) =
      prefixLaw μ X m := by
  have hidx : (fun i : Fin n => i.val) ∘ Fin.castLE hmn = fun i : Fin m => i.val := by
    funext i; simp
  rw [prefixLaw_def, map_blockLaw_reindex μ _ (Fin.castLE hmn) hX, hidx]
  exact (prefixLaw_def μ X m).symm

end Probability

end TauCeti
