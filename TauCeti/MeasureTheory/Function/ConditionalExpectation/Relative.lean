/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.L1Projection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Group.NullSequence
import TauCeti.Analysis.Normed.Module.Dual.Norming
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.MeasurableSpace.Comap
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite
import TauCeti.Order.ConditionallyCompleteLattice.Indexed
import TauCeti.Topology.Algebra.InfiniteSum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative σ-integrability and relative conditional expectations

Mathlib's conditional expectation {name}`MeasureTheory.condExp` is defined for integrable functions
and a sub-σ-algebra $`m` whose trimmed measure $`\operatorname{trim}(\mu, hm)` is σ-finite. This
file sets up the notions needed to condition functions that are only integrable _locally_ with
respect to $`m`, on a general measure space: for instance a function in $`L^p(\mu)` for
$`1 < p < \infty` on an infinite measure space when $`m` is the full σ-algebra, or a constant
function when $`\operatorname{trim}(\mu, hm)` is σ-finite.

A function $`f` is _σ-integrable with respect to $`m`_ ({forward}`TauCeti.SigmaIntegrable`) if the
space is covered by countably many $`m`-measurable sets on each of which $`f` is integrable. For the
full σ-algebra this holds for every almost everywhere finitely strongly measurable function
({forward}`MeasureTheory.AEFinStronglyMeasurable.sigmaIntegrable`), in particular for every function
in $`L^p(\mu)` with $`1 \le p < \infty`. More generally it holds with respect to $`m` for every
function that is almost everywhere finitely strongly measurable for $`\operatorname{trim}(\mu, hm)`
({forward}`TauCeti.sigmaIntegrable_of_aefinStronglyMeasurable_trim`). Conversely, a strongly
$`m`-measurable function that is σ-integrable with respect to $`m` is finitely strongly measurable
for $`\operatorname{trim}(\mu, hm)` ({forward}`TauCeti.SigmaIntegrable.finStronglyMeasurable_trim`).
σ-integrability can be checked separately on the sets of a countable $`m`-measurable cover
({forward}`TauCeti.sigmaIntegrable_of_iUnion_eq_univ`).

A function $`g` is a _relative conditional expectation_ of $`f` with respect to $`m`
({forward}`TauCeti.IsRelativeCondExp`) if $`g` is $`\mu`-almost everywhere equal to a function that
is finitely strongly measurable for $`\operatorname{trim}(\mu, hm)`, that is, strongly
$`m`-measurable with σ-finite support, and $`\int_s g = \int_s f` for every $`m`-measurable set $`s`
on which both $`f` and $`g` are integrable. No σ-finiteness of $`\operatorname{trim}(\mu, hm)` is
assumed. On every $`m`-measurable set on which $`f` is integrable, so is $`g`
({forward}`TauCeti.IsRelativeCondExp.integrableOn`), and their integrals agree. If $`f` is
σ-integrable with respect to $`m`, then:

* $`g` satisfies $`\int^{-}_s \|g\|_{e} \le \int^{-}_s \|f\|_{e}` on every $`m`-measurable set $`s`
  ({forward}`TauCeti.IsRelativeCondExp.setLIntegral_eNorm_le`);
* any two relative conditional expectations of $`f` agree almost everywhere
  ({forward}`TauCeti.IsRelativeCondExp.ae_eq`).

For integrable $`f` and σ-finite $`\operatorname{trim}(\mu, hm)`, Mathlib's $`\mu[f | m]` is a
relative conditional expectation ({forward}`MeasureTheory.Integrable.isRelativeCondExp_condExp`), so
every relative conditional expectation of $`f` agrees with it almost everywhere
({forward}`TauCeti.IsRelativeCondExp.ae_eq_condExp`).

On a piece where both $`f` and $`g` are integrable, $`g` is identified with the conditional
expectation {name}`TauCeti.condExpL1Proj` on $`L^1(\mu)`, which exists for an arbitrary measure; the
global statements follow by summing over a common disjoint $`m`-measurable cover.

Relative conditional expectations commute with restriction to $`m`-measurable sets
({forward}`TauCeti.IsRelativeCondExp.indicator`), are linear on σ-integrable functions
({forward}`TauCeti.IsRelativeCondExp.add`, {forward}`TauCeti.IsRelativeCondExp.smul`), and may be
tested on the $`m`-measurable subsets of the pieces of a single cover
({forward}`TauCeti.isRelativeCondExp_iff_forall_subset_setIntegral_eq`).

If $`\operatorname{trim}(\mu, hm)` is σ-finite, they exist for every σ-integrable $`f`
({forward}`TauCeti.SigmaIntegrable.exists_isRelativeCondExp`): on each set $`A(n)` of a disjoint
$`m`-measurable cover on which $`f` is integrable, take Mathlib's conditional expectation of
$`\mathbf{1}_{A(n)} f` and paste the restrictions to $`A(n)`
({forward}`TauCeti.isRelativeCondExp_tsum_indicator_condExp`). Any two such pastings agree almost
everywhere by uniqueness. On every $`m`-measurable set $`s` on which $`f` is integrable, the
{name}`Set.indicator` of $`g` on $`s` is Mathlib's $`\mu[\mathbf{1}_s f \mid m]`
({forward}`TauCeti.IsRelativeCondExp.indicator_ae_eq_condExp`). Every function in $`L^p(\mu)`,
$`1 \le p \le \infty`, is σ-integrable ({forward}`MeasureTheory.MemLp.sigmaIntegrable`), and the
relative conditional expectation contracts the $`L^p` seminorm
({forward}`TauCeti.IsRelativeCondExp.eLpNorm_le`), also on an infinite ambient measure. Consequently
a function that is a relative conditional expectation of every term of a sequence converging in
$`L^p` is one of its limit ({forward}`TauCeti.IsRelativeCondExp.of_tendsto_eLpNorm`). When
$`\operatorname{trim}(\mu, hm)` is σ-finite, every almost everywhere strongly $`m`-measurable
function is σ-integrable with respect to $`m`
({forward}`MeasureTheory.AEStronglyMeasurable.sigmaIntegrable`), so a bound $`\|f\| \le r` by such a
real function $`r` passes to the relative conditional expectation
({forward}`TauCeti.IsRelativeCondExp.ae_norm_le_of_ae_norm_le`).

Conversely, these indicator identities along a single cover characterize relative conditional
expectations. Let $`\operatorname{trim}(\mu, hm)` be σ-finite and let $`A(n)` be $`m`-measurable
sets, whose union has null complement, on each of which $`f` is integrable. Then $`g` is a relative
conditional expectation of $`f` exactly when
$`\mathbf{1}_{A(n)} g = \mu[\mathbf{1}_{A(n)} f \mid m]` almost everywhere for every $`n`
({forward}`TauCeti.isRelativeCondExp_iff_forall_indicator_ae_eq_condExp`); no measurability of $`g`
is assumed. So these identities have a strongly $`m`-measurable solution
({forward}`TauCeti.exists_stronglyMeasurable_forall_indicator_ae_eq_condExp`), and solutions along
any two such covers agree almost everywhere
({forward}`TauCeti.ae_eq_of_forall_indicator_ae_eq_condExp`).

Without σ-finiteness a relative conditional expectation need not exist. For the σ-algebra of a
countable partition into the fibres of a map $`\operatorname{cell}`, σ-integrability means
integrability on each fibre ({forward}`TauCeti.sigmaIntegrable_comap_iff`). For such $`f` a relative
conditional expectation exists exactly when $`f` has integral zero on every fibre of infinite
measure, and it is then the average of $`f` over each fibre
({forward}`TauCeti.isRelativeCondExp_comap_iff`).

Order and limits are also tested on a common cover. A real function that is a.e. strongly
$`m`-measurable and integrable on the pieces of a countable $`m`-measurable cover is a.e.
nonnegative as soon as its integrals over the $`m`-measurable subsets of the pieces are
({name}`TauCeti.ae_nonneg_of_forall_subset_setIntegral_nonneg`). Without any σ-finiteness of
$`\operatorname{trim}(\mu, hm)`, this gives for relative conditional expectations of σ-integrable
functions:

* order preservation and positivity for real functions ({forward}`TauCeti.IsRelativeCondExp.ae_le`,
  {forward}`TauCeti.IsRelativeCondExp.ae_nonneg`);
* the norm inequality $`\|g\| \le k` when $`k` is a relative conditional expectation of $`\|f\|`
  ({forward}`TauCeti.IsRelativeCondExp.ae_norm_le`), by testing countably many functionals norming
  the separable range of $`g`;
* conditional monotone convergence
  ({forward}`TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`).

If $`\operatorname{trim}(\mu, hm)` is σ-finite, the tail infima of a nonnegative sequence and the
tail suprema $`\sup_j \|f(n + j) - F\|` of a dominated sequence have relative conditional
expectations, and monotone convergence applied to them gives the conditional Fatou lemma
({forward}`TauCeti.IsRelativeCondExp.ae_ofReal_le_liminf`) and conditional dominated convergence
({forward}`TauCeti.IsRelativeCondExp.ae_tendsto_of_dominated_convergence`). The dominating function
need only be σ-integrable with respect to $`m` ({forward}`TauCeti.SigmaIntegrable.mono'`).

When $`\operatorname{trim}(\mu, hm)` is σ-finite, conditional Jensen holds for convex lower
semicontinuous functions ({forward}`TauCeti.IsRelativeCondExp.ae_comp_le_of_convexOn`): on each
piece of a common cover, $`g` and $`k` agree with Mathlib's conditional expectations of $`f` and
$`\varphi \circ f` for the restricted measure, and Mathlib's conditional Jensen inequality compares
$`\varphi \circ g` with $`k`.

For nested σ-algebras $`m_1 \le m` and $`f` σ-integrable with respect to $`m_1`, conditioning on
$`m` and then on $`m_1` is conditioning on $`m_1`
({forward}`TauCeti.IsRelativeCondExp.isRelativeCondExp_of_le`).

## Main definitions

* {forward}`TauCeti.SigmaIntegrable`: $`f` is integrable on each set of a countable $`m`-measurable
  cover of the space.
* {forward}`TauCeti.IsRelativeCondExp`: $`g` is a relative conditional expectation of $`f` with
  respect to $`m`.

## Main results

* {forward}`TauCeti.sigmaIntegrable_iff_exists_pairwise_disjoint`: the cover may be taken pairwise
  disjoint and covering the space up to a null set.
* {forward}`TauCeti.SigmaIntegrable.exists_pairwise_disjoint_integrableOn`: two σ-integrable
  functions have a common disjoint $`m`-measurable cover.
* {forward}`TauCeti.IsRelativeCondExp.setLIntegral_eNorm_le`,
  {forward}`TauCeti.IsRelativeCondExp.integrableOn`: inheritance of integrability.
* {forward}`TauCeti.IsRelativeCondExp.ae_eq`: uniqueness.
* {forward}`TauCeti.SigmaIntegrable.exists_isRelativeCondExp`: existence when
  $`\operatorname{trim}(\mu, hm)` is σ-finite.
* {forward}`TauCeti.IsRelativeCondExp.indicator_ae_eq_condExp`: agreement with Mathlib's conditional
  expectation on sets where $`f` is integrable.
* {forward}`TauCeti.IsRelativeCondExp.ofReal_ae_eq_condLExp`: agreement with Mathlib's nonnegative
  conditional expectation {name}`MeasureTheory.condLExp` for nonnegative real functions.
* {forward}`TauCeti.isRelativeCondExp_iff_forall_indicator_ae_eq_condExp`: the indicator identities
  along one cover characterize relative conditional expectations.
* {forward}`TauCeti.IsRelativeCondExp.add`, {forward}`TauCeti.IsRelativeCondExp.smul`: linearity.
* {forward}`TauCeti.IsRelativeCondExp.eLpNorm_le`: $`L^p` contraction, and its localized form
  {forward}`TauCeti.IsRelativeCondExp.setLIntegral_eNorm_rpow_le` for $`p`-th powers on
  $`m`-measurable sets.
* {forward}`TauCeti.isRelativeCondExp_comap_iff`: countable partitions.
* {forward}`TauCeti.IsRelativeCondExp.ae_le`, {forward}`TauCeti.IsRelativeCondExp.ae_norm_le`: order
  preservation and the norm inequality.
* {forward}`TauCeti.IsRelativeCondExp.ae_norm_le_of_ae_norm_le`: a norm bound by an $`m`-measurable
  function is preserved.
* {forward}`TauCeti.IsRelativeCondExp.ae_eNorm_rpow_le_condLExp`: conditional Jensen for
  $`\|\cdot\|^p`, $`1 \le p`, against Mathlib's nonnegative conditional expectation.
* {forward}`TauCeti.IsRelativeCondExp.ae_monotone_and_tendsto_of_monotone`: conditional monotone
  convergence.
* {forward}`TauCeti.IsRelativeCondExp.ae_ofReal_le_liminf`: conditional Fatou lemma.
* {forward}`TauCeti.IsRelativeCondExp.ae_tendsto_of_dominated_convergence`: conditional dominated
  convergence.
* {forward}`TauCeti.IsRelativeCondExp.ae_comp_le_of_convexOn`: conditional Jensen inequality.
* {forward}`TauCeti.IsRelativeCondExp.isRelativeCondExp_of_le`: the tower property.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, §2.6 (σ-integrability and conditional expectations on general measure spaces).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {α E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

section SigmaIntegrable

/-- A function {lean}`f` is *σ-integrable with respect to a σ-algebra {lean}`m`* if the space is
covered by countably many {lean}`m`-measurable sets on each of which {lean}`f` is integrable. -/
def SigmaIntegrable (m : MeasurableSpace α) {m0 : MeasurableSpace α} (f : α → E)
    (μ : Measure[m0] α) : Prop :=
  ∃ A : ℕ → Set α, (∀ n, MeasurableSet[m] (A n)) ∧ ⋃ n, A n = univ ∧ ∀ n, IntegrableOn f (A n) μ

variable {m m0 : MeasurableSpace α} {μ : Measure α} {f g : α → E}

theorem sigmaIntegrable_def : SigmaIntegrable m f μ ↔ ∃ A : ℕ → Set α,
    (∀ n, MeasurableSet[m] (A n)) ∧ ⋃ n, A n = univ ∧ ∀ n, IntegrableOn f (A n) μ :=
  Iff.rfl

/-- An integrable function is σ-integrable with respect to every σ-algebra. -/
theorem _root_.MeasureTheory.Integrable.sigmaIntegrable (hf : Integrable f μ) :
    SigmaIntegrable m f μ :=
  ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, iUnion_const _, fun _ ↦ hf.integrableOn⟩

/-- σ-integrability is invariant under almost everywhere equality. -/
theorem SigmaIntegrable.congr (hf : SigmaIntegrable m f μ) (hfg : f =ᵐ[μ] g) :
    SigmaIntegrable m g μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).congr_fun_ae (ae_restrict_of_ae hfg)⟩

theorem sigmaIntegrable_congr (hfg : f =ᵐ[μ] g) : SigmaIntegrable m f μ ↔ SigmaIntegrable m g μ :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Enlarging the conditioning σ-algebra preserves σ-integrability. -/
theorem SigmaIntegrable.mono_measurableSpace {m' : MeasurableSpace α}
    (hf : SigmaIntegrable m f μ) (hmm' : m ≤ m') : SigmaIntegrable m' f μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, fun n ↦ hmm' _ (hA n), hAU, hfA⟩

/-- A function that is integrable on each set of a sequence of {lean}`m`-measurable sets whose union
has null complement is σ-integrable with respect to {lean}`m`. -/
theorem sigmaIntegrable_of_measure_compl_iUnion_eq_zero {A : ℕ → Set α}
    (hA : ∀ n, MeasurableSet[m] (A n)) (hA0 : μ (⋃ n, A n)ᶜ = 0)
    (hfA : ∀ n, IntegrableOn f (A n) μ) : SigmaIntegrable m f μ :=
  -- The null complement of the union is `m`-measurable; add it to every set of the cover.
  ⟨fun n ↦ A n ∪ (⋃ k, A k)ᶜ, fun n ↦ (hA n).union (MeasurableSet.iUnion hA).compl,
    by rw [← iUnion_union, union_compl_self],
    fun n ↦ (hfA n).union (IntegrableOn.of_measure_zero hA0)⟩

/-- σ-integrability is local on a countable {lean}`m`-measurable cover: a function that agrees on
each set of the cover with a function σ-integrable with respect to {lean}`m` is σ-integrable with
respect to {lean}`m`. -/
theorem sigmaIntegrable_of_iUnion_eq_univ (hm : m ≤ m0) {κ : Type*} [Countable κ]
    {s : κ → Set α} {g : κ → α → E} (hs : ∀ k, MeasurableSet[m] (s k)) (hsU : ⋃ k, s k = univ)
    (hg : ∀ k, SigmaIntegrable m (g k) μ) (hfg : ∀ k, EqOn f (g k) (s k)) :
    SigmaIntegrable m f μ := by
  choose A hA hAU hgA using hg
  -- The sets `s k ∩ A k n` form a countable `m`-measurable cover on which `f` is integrable.
  set B : κ × ℕ → Set α := fun q ↦ s q.1 ∩ A q.1 q.2
  have hBU : ⋃ q, B q = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hsU ▸ mem_univ x)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU k ▸ mem_univ x)
    exact mem_iUnion.2 ⟨(k, n), hk, hn⟩
  have hBm (q : κ × ℕ) : MeasurableSet[m] (B q) := (hs q.1).inter (hA q.1 q.2)
  have hfB (q : κ × ℕ) : IntegrableOn f (B q) μ :=
    ((hgA q.1 q.2).mono_set inter_subset_right).congr_fun
      ((hfg q.1).mono inter_subset_left).symm (hm _ (hBm q))
  rcases isEmpty_or_nonempty (κ × ℕ) with hκ | hκ
  · have huniv : (univ : Set α) = ∅ := hBU.symm.trans (iUnion_of_empty B)
    exact ⟨fun _ ↦ ∅, fun _ ↦ @MeasurableSet.empty α m, by simp [huniv], fun _ ↦ integrableOn_empty⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat (κ × ℕ)
    exact ⟨B ∘ e, fun n ↦ hBm (e n), (he.iUnion_comp B).trans hBU, fun n ↦ hfB (e n)⟩

/-- A function is σ-integrable with respect to {lean}`m` if and only if it is integrable on each set
of a pairwise disjoint sequence of {lean}`m`-measurable sets whose union has null complement. -/
theorem sigmaIntegrable_iff_exists_pairwise_disjoint :
    SigmaIntegrable m f μ ↔ ∃ A : ℕ → Set α, (∀ n, MeasurableSet[m] (A n)) ∧
      Pairwise (Disjoint on A) ∧ μ (⋃ n, A n)ᶜ = 0 ∧ ∀ n, IntegrableOn f (A n) μ :=
  ⟨fun ⟨A, hA, hAU, hfA⟩ ↦ ⟨disjointed A, MeasurableSet.disjointed hA,
    disjoint_disjointed A, by simp [iUnion_disjointed, hAU],
    fun n ↦ (hfA n).mono_set (disjointed_subset A n)⟩,
    fun ⟨_, hA, _, hA0, hfA⟩ ↦ sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA⟩

/-- *Common refinement.* Two functions that are σ-integrable with respect to {lean}`m` are both
integrable on each set of a single pairwise disjoint {lean}`m`-measurable cover of the space. -/
theorem SigmaIntegrable.exists_pairwise_disjoint_integrableOn {g : α → F}
    (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) :
    ∃ C : ℕ → Set α, (∀ n, MeasurableSet[m] (C n)) ∧ Pairwise (Disjoint on C) ∧
      ⋃ n, C n = univ ∧ ∀ n, IntegrableOn f (C n) μ ∧ IntegrableOn g (C n) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  obtain ⟨B, hB, hBU, hgB⟩ := hg
  -- The intersections `A i ∩ B j`, enumerated through `Nat.unpair`, and then disjointed.
  set D : ℕ → Set α := fun n ↦ A n.unpair.1 ∩ B n.unpair.2
  have hDU : ⋃ n, D n = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hAU ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hBU ▸ mem_univ x)
    exact mem_iUnion.2 ⟨Nat.pair i j, by simp [D, hi, hj]⟩
  exact ⟨disjointed D, MeasurableSet.disjointed fun n ↦ (hA _).inter (hB _),
    disjoint_disjointed D, by rw [iUnion_disjointed, hDU], fun n ↦
      ⟨(hfA _).mono_set ((disjointed_subset D n).trans inter_subset_left),
        (hgB _).mono_set ((disjointed_subset D n).trans inter_subset_right)⟩⟩

theorem SigmaIntegrable.add (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) :
    SigmaIntegrable m (f + g) μ := by
  obtain ⟨C, hC, -, hCU, hfgC⟩ := hf.exists_pairwise_disjoint_integrableOn hg
  exact ⟨C, hC, hCU, fun n ↦ (hfgC n).1.add (hfgC n).2⟩

theorem SigmaIntegrable.neg (hf : SigmaIntegrable m f μ) : SigmaIntegrable m (-f) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).neg⟩

theorem SigmaIntegrable.sub (hf : SigmaIntegrable m f μ) (hg : SigmaIntegrable m g μ) :
    SigmaIntegrable m (f - g) μ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem SigmaIntegrable.smul {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] (c : 𝕜) (hf : SigmaIntegrable m f μ) : SigmaIntegrable m (c • f) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ Integrable.smul c (hfA n)⟩

theorem SigmaIntegrable.norm (hf : SigmaIntegrable m f μ) :
    SigmaIntegrable m (fun x ↦ ‖f x‖) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).norm⟩

/-- Multiplying by the indicator of a measurable set preserves σ-integrability. -/
theorem SigmaIntegrable.indicator (hf : SigmaIntegrable m f μ) {s : Set α} (hs : MeasurableSet s) :
    SigmaIntegrable m (s.indicator f) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).indicator hs⟩

/-- σ-integrability passes to restrictions of the measure. -/
theorem SigmaIntegrable.restrict (hf : SigmaIntegrable m f μ) (s : Set α) :
    SigmaIntegrable m f (μ.restrict s) := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ (hfA n).restrict⟩

/-- A σ-integrable function is almost everywhere strongly measurable. -/
theorem SigmaIntegrable.aestronglyMeasurable (hf : SigmaIntegrable m f μ) :
    AEStronglyMeasurable f μ := by
  obtain ⟨A, -, hAU, hfA⟩ := hf
  rw [← Measure.restrict_univ (μ := μ), ← hAU]
  exact aestronglyMeasurable_iUnion_iff.2 fun n ↦ (hfA n).aestronglyMeasurable

/-- An almost everywhere strongly measurable function whose norm is almost everywhere bounded by a
real function σ-integrable with respect to {lean}`m` is σ-integrable with respect to {lean}`m`. -/
theorem SigmaIntegrable.mono' {b : α → ℝ} (hb : SigmaIntegrable m b μ)
    (hf : AEStronglyMeasurable f μ) (hfb : ∀ᵐ x ∂μ, ‖f x‖ ≤ b x) : SigmaIntegrable m f μ := by
  obtain ⟨A, hA, hAU, hbA⟩ := hb
  exact ⟨A, hA, hAU, fun n ↦ (hbA n).mono' hf.restrict (ae_restrict_of_ae hfb)⟩

/-- A function that is almost everywhere finitely strongly measurable for the trimmed measure
{lean}`μ.trim hm`, that is, equal outside an {lean}`m`-measurable {lean}`μ`-null set (i.e.
{lean}`μ.trim hm`-a.e.) to a strongly {lean}`m`-measurable function supported on a countable union
of {lean}`m`-measurable sets of finite measure, is σ-integrable with respect to {lean}`m`. -/
theorem sigmaIntegrable_of_aefinStronglyMeasurable_trim (hm : m ≤ m0)
    (hf : AEFinStronglyMeasurable f (μ.trim hm)) : SigmaIntegrable m f μ := by
  -- `letI := m` makes instance synthesis use `m`, the σ-algebra of the trimmed measure, not `m0`.
  obtain ⟨D, hD, -, hf0, hfD⟩ := letI := m; hf.exists_pairwise_disjoint_integrableOn
  have hDc : MeasurableSet[m] (⋃ n, D n)ᶜ := (MeasurableSet.iUnion hD).compl
  -- `f` vanishes almost everywhere off `⋃ n, D n`; add that set to every `D n`.
  refine ⟨fun n ↦ D n ∪ (⋃ k, D k)ᶜ, fun n ↦ (hD n).union hDc,
    by rw [← iUnion_union, union_compl_self], fun n ↦ IntegrableOn.union ?_ ?_⟩
  · have := hfD n
    rw [IntegrableOn, restrict_trim hm μ (hD n)] at this
    exact integrable_of_integrable_trim hm this
  · rw [restrict_trim hm μ hDc] at hf0
    exact integrableOn_zero.congr_fun_ae (ae_eq_of_ae_eq_trim hf0).symm

/-- A strongly {lean}`m`-measurable function that is σ-integrable with respect to {lean}`m` is
finitely strongly measurable for the trimmed measure {lean}`μ.trim hm`. This is the converse of
{name}`TauCeti.sigmaIntegrable_of_aefinStronglyMeasurable_trim`. -/
theorem SigmaIntegrable.finStronglyMeasurable_trim (hm : m ≤ m0) (hf : SigmaIntegrable m f μ)
    (hfm : StronglyMeasurable[m] f) : FinStronglyMeasurable f (μ.trim hm) := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  -- On each piece the restriction of `f` is integrable, also for the trimmed measure, so `f`
  -- vanishes outside a countable union of sets with σ-finite trimmed measure.
  have hfin (n : ℕ) : FinStronglyMeasurable ((A n).indicator f) (μ.trim hm) :=
    (memLp_one_iff_integrable.2 (((hfA n).integrable_indicator (hm _ (hA n))).trim hm
      (hfm.indicator (hA n)))).finStronglyMeasurable_of_stronglyMeasurable
        (hfm.indicator (hA n)) ENNReal.one_ne_top
  choose t ht htf hσ using fun n ↦ (hfin n).exists_set_sigmaFinite
  refine hfm.finStronglyMeasurable_of_set_sigmaFinite (t := ⋃ n, t n ∩ A n)
    (.iUnion fun n ↦ (ht n).inter (hA n)) (fun x hx ↦ ?_) ?_
  · -- A point outside every `t n ∩ A n` lies in some `A n` but not in `t n`.
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU.symm ▸ mem_univ x : x ∈ ⋃ n, A n)
    have hxt : x ∉ t n := fun h ↦ (mem_compl_iff _ _).1 hx (mem_iUnion.2 ⟨n, h, hn⟩)
    simpa [indicator_of_mem hn] using htf n x hxt
  · -- `letI := m` makes instance synthesis use the σ-algebra of the trimmed measure.
    let := m
    have := hσ
    infer_instance

/-- An almost everywhere finitely strongly measurable function, such as a function in $`L^p` for
$`1 \le p < \infty`, is σ-integrable with respect to the full σ-algebra. The measure is arbitrary.
-/
theorem _root_.MeasureTheory.AEFinStronglyMeasurable.sigmaIntegrable
    (hf : AEFinStronglyMeasurable f μ) : SigmaIntegrable m0 f μ :=
  sigmaIntegrable_of_aefinStronglyMeasurable_trim le_rfl (by rwa [trim_eq_self])

/-- If the trimmed measure {lean}`μ.trim hm` is σ-finite, then every function in $`L^p(\mu)` with
$`1 \le p \le \infty` is σ-integrable with respect to {lean}`m`: it is integrable on each of the
spanning sets of {lean}`μ.trim hm`, which have finite measure. -/
theorem _root_.MeasureTheory.MemLp.sigmaIntegrable (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) : SigmaIntegrable m f μ := by
  refine ⟨spanningSets (μ.trim hm), measurableSet_spanningSets _, iUnion_spanningSets _,
    fun n ↦ ?_⟩
  have : IsFiniteMeasure (μ.restrict (spanningSets (μ.trim hm) n)) := by
    rw [isFiniteMeasure_restrict, ← trim_measurableSet_eq hm (measurableSet_spanningSets _ n)]
    exact (measure_spanningSets_lt_top _ n).ne
  exact (hf.restrict _).integrable hp

/-- If the trimmed measure {lean}`μ.trim hm` is σ-finite, then every function that is almost
everywhere equal to a strongly {lean}`m`-measurable function is σ-integrable with respect to
{lean}`m`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.sigmaIntegrable (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] (hf : AEStronglyMeasurable[m] f μ) : SigmaIntegrable m f μ := by
  obtain ⟨f₀, hf₀, hff₀⟩ := hf
  exact (sigmaIntegrable_of_aefinStronglyMeasurable_trim hm
    (hf₀.finStronglyMeasurable (μ.trim hm)).aefinStronglyMeasurable).congr hff₀.symm

/-- If {lean}`f` is σ-integrable with respect to {lean}`m` and {lean}`a` is strongly
{lean}`m`-measurable, then the space is covered by countably many {lean}`m`-measurable sets $`A(n)`
on each of which {lean}`f` is integrable and $`\|a\| \le n`. -/
theorem SigmaIntegrable.exists_integrableOn_and_norm_le (hf : SigmaIntegrable m f μ)
    {a : α → F} (ha : StronglyMeasurable[m] a) :
    ∃ A : ℕ → Set α, (∀ n, MeasurableSet[m] (A n)) ∧ ⋃ n, A n = univ ∧
      ∀ n, IntegrableOn f (A n) μ ∧ ∀ x ∈ A n, ‖a x‖ ≤ n := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  -- Intersect the cover with the sublevel sets of `‖a‖`, enumerated through `Nat.unpair`.
  refine ⟨fun n ↦ A n.unpair.1 ∩ {x | ‖a x‖ ≤ n.unpair.2},
    fun n ↦ (hA _).inter (ha.norm.measurable measurableSet_Iic), eq_univ_of_forall fun x ↦ ?_,
    fun n ↦ ⟨(hfA _).mono_set inter_subset_left,
      fun x hx ↦ hx.2.trans (by exact_mod_cast Nat.unpair_right_le n)⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hAU ▸ mem_univ x)
  exact mem_iUnion.2 ⟨Nat.pair i ⌈‖a x‖⌉₊, by simp [hi, Nat.le_ceil]⟩

section Bilinear

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℝ E]
  [NormedSpace ℝ F] {a : α → F}

/-- If {lean}`f` is σ-integrable with respect to {lean}`m` and {lean}`a` is almost everywhere
strongly {lean}`m`-measurable, then {lean}`fun x ↦ B (a x) (f x)` is σ-integrable with respect to
{lean}`m` for every continuous bilinear map {lean}`B`. -/
theorem SigmaIntegrable.bilin_of_aestronglyMeasurable_left (hm : m ≤ m0)
    (B : F →L[ℝ] E →L[ℝ] G) (hf : SigmaIntegrable m f μ) (ha : AEStronglyMeasurable[m] a μ) :
    SigmaIntegrable m (fun x ↦ B (a x) (f x)) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf.exists_integrableOn_and_norm_le ha.stronglyMeasurable_mk
  refine ⟨A, hA, hAU, fun n ↦ B.integrable_of_bilin_of_bdd_left n (ha.mono hm).restrict ?_
    (hfA n).1⟩
  filter_upwards [ae_restrict_mem (hm _ (hA n)), ae_restrict_of_ae ha.ae_eq_mk] with x hx hax
  exact hax ▸ (hfA n).2 x hx

/-- If {lean}`f` is σ-integrable with respect to {lean}`m` and {lean}`a` is almost everywhere
strongly {lean}`m`-measurable, then {lean}`fun x ↦ B (f x) (a x)` is σ-integrable with respect to
{lean}`m` for every continuous bilinear map {lean}`B`. -/
theorem SigmaIntegrable.bilin_of_aestronglyMeasurable_right (hm : m ≤ m0)
    (B : E →L[ℝ] F →L[ℝ] G) (hf : SigmaIntegrable m f μ) (ha : AEStronglyMeasurable[m] a μ) :
    SigmaIntegrable m (fun x ↦ B (f x) (a x)) μ := by
  simpa only [ContinuousLinearMap.flip_apply] using
    hf.bilin_of_aestronglyMeasurable_left hm B.flip ha

end Bilinear

end SigmaIntegrable

section IsRelativeCondExp

variable [NormedSpace ℝ E] {m m0 : MeasurableSpace α}

/-- A function {lean}`g` is a *relative conditional expectation* of {lean}`f` with respect to a
sub-σ-algebra {lean}`m` if {lean}`g` is {lean}`μ`-almost everywhere equal to a strongly
{lean}`m`-measurable function supported on a countable union of {lean}`m`-measurable sets of finite
measure, and $`\int_s g = \int_s f` for every {lean}`m`-measurable set $`s` on which both {lean}`f`
and {lean}`g` are integrable. The trimmed measure need not be σ-finite, and {lean}`f` need not be
integrable. -/
structure IsRelativeCondExp (hm : m ≤ m0) (μ : Measure α) (f g : α → E) : Prop where
  /-- The candidate is {lean}`μ`-a.e. equal to a strongly {lean}`m`-measurable function with
  σ-finite support for the trimmed measure. -/
  exists_finStronglyMeasurable_trim_ae_eq :
    ∃ g₀ : α → E, FinStronglyMeasurable g₀ (μ.trim hm) ∧ g =ᵐ[μ] g₀
  /-- The candidate has the same integral as {lean}`f` over every {lean}`m`-measurable set on which
  both are integrable. -/
  setIntegral_eq ⦃s : Set α⦄ : MeasurableSet[m] s → IntegrableOn f s μ → IntegrableOn g s μ →
    ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ

variable {hm : m ≤ m0} {μ : Measure α} {f f' g g' : α → E}

/-- A function that is almost everywhere finitely strongly measurable for the trimmed measure
{lean}`μ.trim hm` is its own relative conditional expectation. -/
theorem _root_.MeasureTheory.AEFinStronglyMeasurable.isRelativeCondExp_self
    (hf : AEFinStronglyMeasurable f (μ.trim hm)) :
    IsRelativeCondExp hm μ f f :=
  ⟨⟨hf.mk f, hf.finStronglyMeasurable_mk, ae_eq_of_ae_eq_trim hf.ae_eq_mk⟩, fun _ _ _ _ ↦ rfl⟩

/-- A σ-integrable function that is almost everywhere equal to a strongly {lean}`m`-measurable
function is its own relative conditional expectation. The trimmed measure need not be σ-finite. -/
theorem SigmaIntegrable.isRelativeCondExp_self (hf : SigmaIntegrable m f μ)
    (hfm : AEStronglyMeasurable[m] f μ) : IsRelativeCondExp hm μ f f := by
  obtain ⟨f₀, hf₀, hff₀⟩ := hfm
  exact ⟨⟨f₀, (hf.congr hff₀).finStronglyMeasurable_trim hm hf₀, hff₀⟩, fun _ _ _ _ ↦ rfl⟩

/-- For an integrable function and a σ-algebra on which the trimmed measure is σ-finite, Mathlib's
conditional expectation is a relative conditional expectation. -/
theorem _root_.MeasureTheory.Integrable.isRelativeCondExp_condExp [CompleteSpace E]
    [SigmaFinite (μ.trim hm)] (hf : Integrable f μ) : IsRelativeCondExp hm μ f (μ[f | m]) :=
  ⟨⟨_, stronglyMeasurable_condExp.finStronglyMeasurable _, .rfl⟩,
    fun _ hs _ _ ↦ setIntegral_condExp hm hf hs⟩

namespace IsRelativeCondExp

/-- A relative conditional expectation is almost everywhere equal to a strongly {lean}`m`-measurable
function. -/
theorem aestronglyMeasurable (h : IsRelativeCondExp hm μ f g) : AEStronglyMeasurable[m] g μ :=
  have ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  ⟨g₀, hg₀.stronglyMeasurable, hgg₀⟩

/-- A relative conditional expectation is σ-integrable with respect to {lean}`m`. -/
theorem sigmaIntegrable (h : IsRelativeCondExp hm μ f g) : SigmaIntegrable m g μ :=
  have ⟨_, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  (sigmaIntegrable_of_aefinStronglyMeasurable_trim hm hg₀.aefinStronglyMeasurable).congr hgg₀.symm

/-- Relative conditional expectations are unchanged when {lean}`f` is changed on a null set. -/
theorem congr_left (h : IsRelativeCondExp hm μ f g) (hff' : f =ᵐ[μ] f') :
    IsRelativeCondExp hm μ f' g :=
  ⟨h.exists_finStronglyMeasurable_trim_ae_eq, fun s hs hf's hgs ↦ by
    rw [h.setIntegral_eq hs (hf's.congr_fun_ae (ae_restrict_of_ae hff'.symm)) hgs,
      integral_congr_ae (ae_restrict_of_ae hff')]⟩

/-- A relative conditional expectation may be changed on a null set. -/
theorem congr_right (h : IsRelativeCondExp hm μ f g) (hgg' : g =ᵐ[μ] g') :
    IsRelativeCondExp hm μ f g' :=
  have ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  ⟨⟨g₀, hg₀, hgg'.symm.trans hgg₀⟩, fun s hs hfs hg's ↦ by
    rw [← h.setIntegral_eq hs hfs (hg's.congr_fun_ae (ae_restrict_of_ae hgg'.symm)),
      integral_congr_ae (ae_restrict_of_ae hgg')]⟩

/-- A relative conditional expectation for {lean}`μ` is also one for the restriction of {lean}`μ` to
an {lean}`m`-measurable set. -/
theorem restrict (h : IsRelativeCondExp hm μ f g) {s : Set α} (hs : MeasurableSet[m] s) :
    IsRelativeCondExp hm (μ.restrict s) f g := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  -- The trim of the restriction is the restriction of the trim, which is smaller.
  have hle : (μ.restrict s).trim hm ≤ μ.trim hm := by
    rw [← restrict_trim hm μ hs]
    exact Measure.restrict_le_self
  -- The measurable space of the trimmed measures is `m`, not the ambient instance `m0`.
  refine ⟨⟨g₀, @FinStronglyMeasurable.mono_measure _ _ m _ _ _ _ _ hg₀ hle,
    ae_restrict_of_ae hgg₀⟩, fun t ht hft hgt ↦ ?_⟩
  rw [IntegrableOn, Measure.restrict_restrict (hm _ ht)] at hft hgt
  rw [Measure.restrict_restrict (hm _ ht)]
  exact h.setIntegral_eq (ht.inter hs) hft hgt

/-- Restricting to an {lean}`m`-measurable set commutes with relative conditional expectations: if
{lean}`g` is a relative conditional expectation of {lean}`f`, then {lean}`s.indicator g` is one of
{lean}`s.indicator f`. -/
theorem indicator (h : IsRelativeCondExp hm μ f g) {s : Set α} (hs : MeasurableSet[m] s) :
    IsRelativeCondExp hm μ (s.indicator f) (s.indicator g) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨s.indicator g₀, hg₀.indicator hs, hgg₀.mono fun x hx ↦ by simp only [Set.indicator, hx]⟩,
    fun t ht hft hgt ↦ ?_⟩
  rw [integrableOn_indicator_iff (hm s hs).nullMeasurableSet, inter_comm] at hft hgt
  rw [setIntegral_indicator (hm s hs), setIntegral_indicator (hm s hs)]
  exact h.setIntegral_eq (ht.inter hs) hft hgt

/-- The negative of a relative conditional expectation of {lean}`f` is one of $`-f`. -/
theorem neg (h : IsRelativeCondExp hm μ f g) : IsRelativeCondExp hm μ (-f) (-g) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨-g₀, hg₀.neg, hgg₀.neg⟩, fun s hs hfs hgs ↦ ?_⟩
  simp only [Pi.neg_apply, integral_neg,
    h.setIntegral_eq hs (by simpa using hfs.neg) (by simpa using hgs.neg)]

/-- A scalar multiple of a relative conditional expectation of {lean}`f` is one of the same multiple
of {lean}`f`. -/
theorem smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (h : IsRelativeCondExp hm μ f g) :
    IsRelativeCondExp hm μ (c • f) (c • g) := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨c • g₀, hg₀.const_smul c, hgg₀.const_smul c⟩, fun s hs hfs hgs ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [IntegrableOn, integrable_smul_iff hc] at hfs hgs
  simp only [Pi.smul_apply, integral_smul, h.setIntegral_eq hs hfs hgs]

end IsRelativeCondExp

/-- The zero function is its own relative conditional expectation. -/
@[simp]
theorem isRelativeCondExp_zero : IsRelativeCondExp hm μ (0 : α → E) 0 :=
  ⟨⟨0, finStronglyMeasurable_zero, .rfl⟩, fun _ _ _ _ ↦ rfl⟩

/-- *Testing on a cover.* Let {lean}`g` be {lean}`μ`-a.e. equal to a function that is finitely
strongly measurable for {lean}`μ.trim hm`, and let $`A(n)` be {lean}`m`-measurable sets covering the
space on each of which {lean}`f` and {lean}`g` are integrable. Then {lean}`g` is a relative
conditional expectation of {lean}`f` if and only if $`\int_s g = \int_s f` for every
{lean}`m`-measurable subset $`s` of some $`A(n)`. -/
theorem isRelativeCondExp_iff_forall_subset_setIntegral_eq
    (hg : ∃ g₀ : α → E, FinStronglyMeasurable g₀ (μ.trim hm) ∧ g =ᵐ[μ] g₀)
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet[m] (A n)) (hAU : ⋃ n, A n = univ)
    (hfA : ∀ n, IntegrableOn f (A n) μ) (hgA : ∀ n, IntegrableOn g (A n) μ) :
    IsRelativeCondExp hm μ f g ↔ ∀ n ⦃s : Set α⦄, MeasurableSet[m] s → s ⊆ A n →
      ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ := by
  refine ⟨fun h n s hs hsA ↦ h.setIntegral_eq hs ((hfA n).mono_set hsA) ((hgA n).mono_set hsA),
    fun H ↦ ⟨hg, fun s hs hfs hgs ↦ ?_⟩⟩
  -- Split `s` along the disjointed cover; each piece lies in some `A n`.
  have hD : ∀ n, MeasurableSet[m] (disjointed A n) := MeasurableSet.disjointed hA
  have hsD : s = ⋃ n, s ∩ disjointed A n := by
    rw [← inter_iUnion, iUnion_disjointed, hAU, inter_univ]
  have hsplit (u : α → E) (hu : IntegrableOn u s μ) :
      ∫ x in s, u x ∂μ = ∑' n, ∫ x in s ∩ disjointed A n, u x ∂μ := by
    conv_lhs => rw [hsD]
    exact integral_iUnion (fun n ↦ hm _ (hs.inter (hD n)))
      ((disjoint_disjointed A).mono fun _ _ hij ↦ hij.mono inter_subset_right inter_subset_right)
      (hsD ▸ hu)
  rw [hsplit g hgs, hsplit f hfs]
  exact tsum_congr fun n ↦
    H n (hs.inter (hD n)) (inter_subset_right.trans (disjointed_subset A n))

namespace IsRelativeCondExp

variable [CompleteSpace E]

/-- On an {lean}`m`-measurable set {lean}`s` on which {lean}`f` and {lean}`g` are both integrable,
the restriction of {lean}`g` to {lean}`s` is the conditional expectation on $`L^1(\mu)` of the
restriction of {lean}`f` to {lean}`s`. -/
private theorem toL1_indicator_eq_condExpL1Proj (h : IsRelativeCondExp hm μ f g) {s : Set α}
    (hs : MeasurableSet[m] s) (hfs : IntegrableOn f s μ) (hgs : IntegrableOn g s μ) :
    (hgs.integrable_indicator (hm s hs)).toL1 _ =
      condExpL1Proj E hm μ ((hfs.integrable_indicator (hm s hs)).toL1 _) := by
  have hgm : AEStronglyMeasurable[m] (s.indicator g) μ := h.aestronglyMeasurable.indicator' hs
  refine (condExpL1Proj_eq_iff.2 ⟨hgm.congr (Integrable.coeFn_toL1 _).symm,
    fun t ht _ ↦ ?_⟩).symm
  rw [integral_congr_ae (ae_restrict_of_ae (Integrable.coeFn_toL1 _)),
    integral_congr_ae (ae_restrict_of_ae (Integrable.coeFn_toL1 _)),
    setIntegral_indicator (hm s hs), setIntegral_indicator (hm s hs)]
  exact h.setIntegral_eq (ht.inter hs) (hfs.mono_set inter_subset_right)
    (hgs.mono_set inter_subset_right)

/-- *Inheritance of integrability, quantitatively.* Let {lean}`s` be an {lean}`m`-measurable set
such that {lean}`f` is σ-integrable with respect to {lean}`m` for the restriction of {lean}`μ` to
{lean}`s`; for instance {lean}`f` is σ-integrable ({name}`TauCeti.SigmaIntegrable.restrict`) or
integrable on {lean}`s`. Then a relative conditional expectation {lean}`g` of {lean}`f` satisfies
$`\int^{-}_s \|g\|_{e} \le \int^{-}_s \|f\|_{e}`. -/
theorem setLIntegral_eNorm_le (h : IsRelativeCondExp hm μ f g) {s : Set α}
    (hs : MeasurableSet[m] s) (hf : SigmaIntegrable m f (μ.restrict s)) :
    ∫⁻ x in s, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
  obtain ⟨C, hC, hCd, hCU, hfgC⟩ :=
    hf.exists_pairwise_disjoint_integrableOn (h.sigmaIntegrable.restrict s)
  -- The bound on each piece `C n ∩ s`, where both functions are integrable, is the contractivity
  -- of the conditional expectation on `L¹(μ)`.
  have hpiece : ∀ n, ∫⁻ x in C n ∩ s, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in C n ∩ s, ‖f x‖ₑ ∂μ := fun n ↦ by
    have hCs := (hC n).inter hs
    have hfC : IntegrableOn f (C n ∩ s) μ := by
      rw [IntegrableOn, ← Measure.restrict_restrict (hm _ (hC n))]
      exact (hfgC n).1
    have hgC : IntegrableOn g (C n ∩ s) μ := by
      rw [IntegrableOn, ← Measure.restrict_restrict (hm _ (hC n))]
      exact (hfgC n).2
    have hle := norm_condExpL1Proj_apply_le (hm := hm)
      ((hfC.integrable_indicator (hm _ hCs)).toL1 _)
    rw [← h.toL1_indicator_eq_condExpL1Proj hCs hfC hgC] at hle
    have hle' := ENNReal.ofReal_le_ofReal hle
    rw [ofReal_norm, ofReal_norm, Integrable.eNorm_toL1, Integrable.eNorm_toL1] at hle'
    simpa only [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator (hm _ hCs)] using hle'
  have hd : Pairwise (Disjoint on fun n ↦ C n ∩ s) :=
    hCd.mono fun _ _ hij ↦ hij.mono inter_subset_left inter_subset_left
  rw [← univ_inter s, ← hCU, iUnion_inter, lintegral_iUnion (fun n ↦ hm _ ((hC n).inter hs)) hd,
    lintegral_iUnion (fun n ↦ hm _ ((hC n).inter hs)) hd]
  exact tsum_le_tsum hpiece

/-- *Inheritance of integrability.* A relative conditional expectation of {lean}`f` is integrable on
every {lean}`m`-measurable set on which {lean}`f` is integrable. -/
theorem integrableOn (h : IsRelativeCondExp hm μ f g) {s : Set α} (hs : MeasurableSet[m] s)
    (hfs : IntegrableOn f s μ) : IntegrableOn g s μ :=
  ⟨(h.aestronglyMeasurable.mono hm).restrict,
    (h.setLIntegral_eNorm_le hs hfs.sigmaIntegrable).trans_lt hfs.hasFiniteIntegral⟩

/-- A relative conditional expectation of an integrable function is integrable. -/
theorem integrable (h : IsRelativeCondExp hm μ f g) (hf : Integrable f μ) : Integrable g μ := by
  simpa only [integrableOn_univ] using h.integrableOn MeasurableSet.univ hf.integrableOn

/-- *Conditional Jensen inequality for powers of the norm.* Let {lean}`μ.trim hm` be σ-finite, let
{lean}`f` be almost everywhere strongly measurable and let {lean}`g` be a relative conditional
expectation of {lean}`f`. For $`1 \le p` we have $`\|g\|^p \le E[\|f\|^p | m]` almost everywhere,
with Mathlib's nonnegative conditional expectation {name}`MeasureTheory.condLExp` on the right.
Neither {lean}`f` nor $`\|f\|^p` needs to be σ-integrable. -/
theorem ae_eNorm_rpow_le_condLExp [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ x ∂μ, ‖g x‖ₑ ^ p ≤ μ⁻[fun x ↦ ‖f x‖ₑ ^ p | m] x := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  -- On each conditioning set of finite measure, Hölder's inequality bounds the average of `‖g‖`.
  have hset : ∀ A, MeasurableSet[m] A → μ A < ∞ → ∫⁻ x in A, ‖g x‖ₑ ∂μ ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * (∫⁻ x in A, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) * μ A ^ (1 - 1 / p) := by
    intro A hA _
    have hHolder := rpow_lintegral_le_measure_univ_rpow_mul (μ := μ.restrict A)
      (u := fun x ↦ ‖f x‖ₑ) hp
    rw [Measure.restrict_apply_univ] at hHolder
    -- When `∫_A ‖f‖` is finite, `f` is integrable on `A`, where conditioning contracts it.
    have hgf : ∫⁻ x in A, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in A, ‖f x‖ₑ ∂μ := by
      rcases eq_top_or_lt_top (∫⁻ x in A, ‖f x‖ₑ ∂μ) with hfA | hfA
      · exact hfA ▸ le_top
      exact h.setLIntegral_eNorm_le hA (Integrable.sigmaIntegrable ⟨hf.restrict, hfA⟩)
    calc ∫⁻ x in A, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in A, ‖f x‖ₑ ∂μ := hgf
      _ = ((∫⁻ x in A, ‖f x‖ₑ ∂μ) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ (μ A ^ (p - 1) * ∫⁻ x in A, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by gcongr
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ENNReal.coe_one,
          one_mul, mul_comm, sub_mul, one_mul, mul_one_div_cancel hp0.ne']
  -- Since `‖g‖` is `m`-measurable up to a null set, it is its own conditional expectation.
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.aestronglyMeasurable
  have hself : μ⁻[fun x ↦ ‖g x‖ₑ | m] =ᵐ[μ] fun x ↦ ‖g x‖ₑ := by
    have hgg₀' : (fun x ↦ ‖g x‖ₑ) =ᵐ[μ] fun x ↦ ‖g₀ x‖ₑ := hgg₀.fun_comp _
    filter_upwards [condLExp_congr_ae (mΩ := m) hgg₀', hgg₀'] with x hx hx'
    rw [hx, condLExp_eq_self hm μ hg₀.eNorm, hx']
  filter_upwards [hself, MeasureTheory.condLExp_le_mul_condLExp_rpow_of_setLIntegral_le
    (one_div_nonneg.2 hp0.le) 1 hset] with x hx hle
  rw [hx, ENNReal.coe_one, one_mul] at hle
  calc ‖g x‖ₑ ^ p ≤ ((μ⁻[fun x ↦ ‖f x‖ₑ ^ p | m] x) ^ (1 / p)) ^ p := by gcongr
    _ = μ⁻[fun x ↦ ‖f x‖ₑ ^ p | m] x := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- A relative conditional expectation of {lean}`f` has the same integral as {lean}`f` over every
{lean}`m`-measurable set on which {lean}`f` is integrable. -/
theorem setIntegral_eq_of_integrableOn (h : IsRelativeCondExp hm μ f g) {s : Set α}
    (hs : MeasurableSet[m] s) (hfs : IntegrableOn f s μ) :
    ∫ x in s, g x ∂μ = ∫ x in s, f x ∂μ :=
  h.setIntegral_eq hs hfs (h.integrableOn hs hfs)

/-- *Uniqueness of relative conditional expectations.* If {lean}`f` is σ-integrable with respect to
{lean}`m`, then any two relative conditional expectations of {lean}`f` agree almost everywhere. -/
theorem ae_eq (h : IsRelativeCondExp hm μ f g) (h' : IsRelativeCondExp hm μ f g')
    (hf : SigmaIntegrable m f μ) : g =ᵐ[μ] g' := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  -- On each set `A n` both candidates are integrable, and their restrictions to `A n` are the
  -- conditional expectation on `L¹(μ)` of the restriction of `f`.
  have hpiece : ∀ n, g =ᵐ[μ.restrict (A n)] g' := fun n ↦ by
    have he := (h.toL1_indicator_eq_condExpL1Proj (hA n) (hfA n)
      (h.integrableOn (hA n) (hfA n))).trans
      (h'.toL1_indicator_eq_condExpL1Proj (hA n) (hfA n) (h'.integrableOn (hA n) (hfA n))).symm
    rw [Integrable.toL1_eq_toL1_iff] at he
    exact (ae_eq_restrict_iff_indicator_ae_eq (hm _ (hA n))).2 he
  rw [← Measure.restrict_univ (μ := μ), ← hAU]
  exact (ae_restrict_iUnion_iff _ _).2 hpiece

/-- For an integrable function and a σ-algebra on which the trimmed measure is σ-finite, every
relative conditional expectation agrees almost everywhere with Mathlib's conditional
expectation. -/
theorem ae_eq_condExp [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    (hf : Integrable f μ) : g =ᵐ[μ] μ[f | m] :=
  h.ae_eq hf.isRelativeCondExp_condExp hf.sigmaIntegrable

/-- For a σ-algebra {lean}`m` on which the trimmed measure is σ-finite and an {lean}`m`-measurable
set {lean}`s` on which {lean}`f` is integrable, the restriction of a relative conditional
expectation of {lean}`f` to {lean}`s` agrees almost everywhere with Mathlib's conditional
expectation of the restriction of {lean}`f` to {lean}`s`. -/
theorem indicator_ae_eq_condExp [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    {s : Set α} (hs : MeasurableSet[m] s) (hfs : IntegrableOn f s μ) :
    s.indicator g =ᵐ[μ] μ[s.indicator f | m] :=
  (h.indicator hs).ae_eq_condExp (hfs.integrable_indicator (hm s hs))

/-- *Additivity.* For {lean}`f` and {lean}`f'` σ-integrable with respect to {lean}`m`, the sum of
relative conditional expectations of {lean}`f` and {lean}`f'` is a relative conditional expectation
of $`f + f'`. The sets on which $`f + f'` is integrable need not make {lean}`f` or {lean}`f'`
integrable. -/
theorem add (h : IsRelativeCondExp hm μ f g) (h' : IsRelativeCondExp hm μ f' g')
    (hf : SigmaIntegrable m f μ) (hf' : SigmaIntegrable m f' μ) :
    IsRelativeCondExp hm μ (f + f') (g + g') := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  obtain ⟨g₀', hg₀', hgg₀'⟩ := h'.exists_finStronglyMeasurable_trim_ae_eq
  obtain ⟨C, hC, -, hCU, hfC⟩ := hf.exists_pairwise_disjoint_integrableOn hf'
  have hgC n := h.integrableOn (hC n) (hfC n).1
  have hg'C n := h'.integrableOn (hC n) (hfC n).2
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    ⟨g₀ + g₀', hg₀.add hg₀', hgg₀.add hgg₀'⟩ hC hCU (fun n ↦ (hfC n).1.add (hfC n).2)
    fun n ↦ (hgC n).add (hg'C n)).2 fun n s hs hsC ↦ ?_
  simp only [Pi.add_apply]
  rw [integral_add ((hgC n).mono_set hsC) ((hg'C n).mono_set hsC),
    integral_add ((hfC n).1.mono_set hsC) ((hfC n).2.mono_set hsC),
    h.setIntegral_eq_of_integrableOn hs ((hfC n).1.mono_set hsC),
    h'.setIntegral_eq_of_integrableOn hs ((hfC n).2.mono_set hsC)]

/-- For {lean}`f` and {lean}`f'` σ-integrable with respect to {lean}`m`, the difference of relative
conditional expectations of {lean}`f` and {lean}`f'` is a relative conditional expectation of
$`f - f'`. -/
theorem sub (h : IsRelativeCondExp hm μ f g) (h' : IsRelativeCondExp hm μ f' g')
    (hf : SigmaIntegrable m f μ) (hf' : SigmaIntegrable m f' μ) :
    IsRelativeCondExp hm μ (f - f') (g - g') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg hf hf'.neg

/-- *$`L^p` contraction.* If the trimmed measure is σ-finite and $`1 \le p \le \infty`, a relative
conditional expectation of {lean}`f` has $`L^p` seminorm at most that of {lean}`f`. The ambient
measure may be infinite, and {lean}`f` need not be integrable. -/
theorem eLpNorm_le [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : IsRelativeCondExp hm μ f g) : eLpNorm g p μ ≤ eLpNorm f p μ := by
  rcases eq_top_or_lt_top (eLpNorm f p μ) with hfp | hfp
  · simp [hfp]
  obtain ⟨A, hA, hAU, hfA⟩ := MemLp.sigmaIntegrable hm hp
    ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 hfp)
  -- On each piece of a disjoint cover on which `f` is integrable, `g` is Mathlib's conditional
  -- expectation of the restriction of `f`, which contracts `Lᵖ`.
  have hD : ∀ n, MeasurableSet[m] (disjointed A n) := MeasurableSet.disjointed hA
  have hpiece (n : ℕ) : eLpNorm g p (μ.restrict (disjointed A n)) ≤
      1 * eLpNorm f p (μ.restrict (disjointed A n)) := by
    rw [one_mul, ← eLpNorm_indicator_eq_eLpNorm_restrict (hm _ (hD n)).nullMeasurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (hm _ (hD n)).nullMeasurableSet,
      eLpNorm_congr_ae (h.indicator_ae_eq_condExp (hD n)
        ((hfA n).mono_set (disjointed_subset A n)))]
    exact eLpNorm_condExp_le_eLpNorm _ hp
  have hsum : Measure.sum (fun n ↦ μ.restrict (disjointed A n)) = μ := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed A) fun n ↦ hm _ (hD n),
      iUnion_disjointed, hAU, Measure.restrict_univ]
  simpa only [hsum, one_mul] using eLpNorm_sum_measure_le_mul_of_forall_le _ hpiece

/-- If the trimmed measure is σ-finite and $`1 \le p \le \infty`, a relative conditional expectation
of a function in $`L^p` is in $`L^p`. -/
theorem memLp [SigmaFinite (μ.trim hm)] {p : ℝ≥0∞} (hp : 1 ≤ p) (h : IsRelativeCondExp hm μ f g)
    (hf : MemLp f p μ) : MemLp g p μ :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  (memLp_iff_eLpNorm_of_ne_zero hp0).2
    ((h.eLpNorm_le hp).trans_lt ((memLp_iff_eLpNorm_of_ne_zero hp0).1 hf))

/-- *Set-integral contraction of {lean}`p`-th powers.* If the trimmed measure is σ-finite and
$`1 \le p`, a relative conditional expectation {lean}`g` of an a.e. strongly measurable {lean}`f`
satisfies $`\int^{-}_s \|g\|_{e}^p \le \int^{-}_s \|f\|_{e}^p` on every {lean}`m`-measurable set
{lean}`s`, so {lean}`fun x ↦ ‖g x‖ₑ ^ p` is dominated by {lean}`fun x ↦ ‖f x‖ₑ ^ p` in the sense of
set integrals at the level {lean}`m`. -/
theorem setLIntegral_eNorm_rpow_le [SigmaFinite (μ.trim hm)] (h : IsRelativeCondExp hm μ f g)
    (hf : AEStronglyMeasurable f μ) {s : Set α} (hs : MeasurableSet[m] s) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x in s, ‖g x‖ₑ ^ p ∂μ ≤ ∫⁻ x in s, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hle := (h.indicator hs).eLpNorm_le (p := ENNReal.ofReal p) (by simpa using hp)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hm s hs).nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (hm s hs).nullMeasurableSet,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      (h.aestronglyMeasurable.mono hm).restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hf.restrict,
    ENNReal.toReal_ofReal hp0.le, ENNReal.rpow_le_rpow_iff (by positivity)] at hle
  exact hle

end IsRelativeCondExp

/-- *Existence by gluing.* Let $`A(n)` be pairwise disjoint {lean}`m`-measurable sets covering the
space, on each of which {lean}`f` is integrable, and let {lean}`μ.trim hm` be σ-finite. Pasting
together the restrictions to $`A(n)` of Mathlib's conditional expectations of $`\mathbf{1}_{A(n)} f`
gives a relative conditional expectation of {lean}`f`. -/
theorem isRelativeCondExp_tsum_indicator_condExp [CompleteSpace E] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)]
    {A : ℕ → Set α} (hA : ∀ n, MeasurableSet[m] (A n)) (hAd : Pairwise (Disjoint on A))
    (hAU : ⋃ n, A n = univ) (hfA : ∀ n, IntegrableOn f (A n) μ) :
    IsRelativeCondExp hm μ f fun x ↦ ∑' n, (A n).indicator (μ[(A n).indicator f | m]) x := by
  set G : α → E := fun x ↦ ∑' n, (A n).indicator (μ[(A n).indicator f | m]) x
  have hGA (n : ℕ) : EqOn G (μ[(A n).indicator f | m]) (A n) := fun _ hx ↦
    hAd.tsum_indicator_apply_of_mem _ hx
  -- `G` is the pointwise limit of the strongly `m`-measurable partial sums.
  have hGm : StronglyMeasurable[m] G :=
    stronglyMeasurable_of_tendsto (f := fun N x ↦
        ∑ n ∈ Finset.range N, (A n).indicator (μ[(A n).indicator f | m]) x) atTop
      (fun N ↦ Finset.stronglyMeasurable_fun_sum _ fun n _ ↦
        stronglyMeasurable_condExp.indicator (hA n))
      (tendsto_pi_nhds.2 fun x ↦ (hAd.hasSum_indicator_apply _ x).tendsto_sum_nat)
  have hGint (n : ℕ) : IntegrableOn G (A n) μ :=
    integrable_condExp.integrableOn.congr_fun (hGA n).symm (hm _ (hA n))
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    ⟨G, hGm.finStronglyMeasurable _, .rfl⟩ hA hAU hfA hGint).2 fun n s hs hsA ↦ ?_
  rw [setIntegral_congr_fun (hm _ hs) ((hGA n).mono hsA),
    setIntegral_condExp hm ((hfA n).integrable_indicator (hm _ (hA n))) hs]
  exact setIntegral_congr_fun (hm _ hs) fun x hx ↦ indicator_of_mem (hsA hx) f

/-- *Existence of relative conditional expectations.* If the trimmed measure {lean}`μ.trim hm` is
σ-finite, then every function that is σ-integrable with respect to {lean}`m` has a relative
conditional expectation. -/
theorem SigmaIntegrable.exists_isRelativeCondExp [CompleteSpace E] (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] (hf : SigmaIntegrable m f μ) : ∃ g, IsRelativeCondExp hm μ f g := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨_, isRelativeCondExp_tsum_indicator_condExp hm (MeasurableSet.disjointed hA)
    (disjoint_disjointed A) (by rw [iUnion_disjointed, hAU])
    fun n ↦ (hfA n).mono_set (disjointed_subset A n)⟩

section IndicatorIdentities

variable [CompleteSpace E] {A B : ℕ → Set α}

/-- *Relative conditional expectations through indicator identities.* Let {lean}`μ.trim hm` be
σ-finite and let $`A(n)` be {lean}`m`-measurable sets, whose union has null complement, on each of
which {lean}`f` is integrable. Then {lean}`g` is a relative conditional expectation of {lean}`f` if
and only if, for every $`n`, the indicator of {lean}`g` on $`A(n)` agrees almost everywhere with
Mathlib's conditional expectation of the indicator of {lean}`f` on $`A(n)`. No measurability of
{lean}`g` is assumed: the identities force {lean}`g` to be {lean}`μ`-a.e. equal to a strongly
{lean}`m`-measurable function. -/
theorem isRelativeCondExp_iff_forall_indicator_ae_eq_condExp [SigmaFinite (μ.trim hm)]
    (hA : ∀ n, MeasurableSet[m] (A n)) (hA0 : μ (⋃ n, A n)ᶜ = 0)
    (hfA : ∀ n, IntegrableOn f (A n) μ) :
    IsRelativeCondExp hm μ f g ↔ ∀ n, (A n).indicator g =ᵐ[μ] μ[(A n).indicator f | m] := by
  refine ⟨fun h n ↦ h.indicator_ae_eq_condExp (hA n) (hfA n), fun hg ↦ ?_⟩
  -- Compare `g` with a relative conditional expectation `g'`, which exists, on each `A n`.
  obtain ⟨g', hg'⟩ :=
    (sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA).exists_isRelativeCondExp hm
  have hpiece (n : ℕ) : g' =ᵐ[μ.restrict (A n)] g :=
    (ae_eq_restrict_iff_indicator_ae_eq (hm _ (hA n))).2
      ((hg'.indicator_ae_eq_condExp (hA n) (hfA n)).trans (hg n).symm)
  have hμ : μ.restrict (⋃ n, A n) = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hA0)
  refine hg'.congr_right ?_
  rw [← hμ]
  exact (ae_restrict_iUnion_iff _ _).2 hpiece

/-- *Existence of a solution of the indicator identities.* Let {lean}`μ.trim hm` be σ-finite and let
$`A(n)` be {lean}`m`-measurable sets, whose union has null complement, on each of which {lean}`f` is
integrable. Then some strongly {lean}`m`-measurable $`g` satisfies, for every $`n`,
$`\mathbf{1}_{A(n)} g = \mu[\mathbf{1}_{A(n)} f \mid m]` almost everywhere. Every such $`g` is a
relative conditional expectation of {lean}`f`
({name}`TauCeti.isRelativeCondExp_iff_forall_indicator_ae_eq_condExp`). -/
theorem exists_stronglyMeasurable_forall_indicator_ae_eq_condExp (hm : m ≤ m0)
    [SigmaFinite (μ.trim hm)] (hA : ∀ n, MeasurableSet[m] (A n)) (hA0 : μ (⋃ n, A n)ᶜ = 0)
    (hfA : ∀ n, IntegrableOn f (A n) μ) :
    ∃ g : α → E, StronglyMeasurable[m] g ∧
      ∀ n, (A n).indicator g =ᵐ[μ] μ[(A n).indicator f | m] := by
  obtain ⟨g, hg⟩ :=
    (sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA).exists_isRelativeCondExp hm
  obtain ⟨g₀, hg₀, hgg₀⟩ := hg.exists_finStronglyMeasurable_trim_ae_eq
  exact ⟨g₀, hg₀.stronglyMeasurable,
    (isRelativeCondExp_iff_forall_indicator_ae_eq_condExp hA hA0 hfA).1 (hg.congr_right hgg₀)⟩

/-- *Uniqueness of solutions of the indicator identities, for any two covers.* Let {lean}`μ.trim hm`
be σ-finite and let $`A(n)` and $`B(n)` be two sequences of {lean}`m`-measurable sets, each with
union of null complement, on whose sets {lean}`f` is integrable. If {lean}`g` satisfies the
indicator identities $`\mathbf{1}_{A(n)} g = \mu[\mathbf{1}_{A(n)} f \mid m]` along {lean}`A` and
{lean}`g'` the corresponding identities along {lean}`B`, then {lean}`g` and {lean}`g'` agree almost
everywhere. -/
theorem ae_eq_of_forall_indicator_ae_eq_condExp (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (hA : ∀ n, MeasurableSet[m] (A n)) (hA0 : μ (⋃ n, A n)ᶜ = 0)
    (hfA : ∀ n, IntegrableOn f (A n) μ) (hB : ∀ n, MeasurableSet[m] (B n))
    (hB0 : μ (⋃ n, B n)ᶜ = 0) (hfB : ∀ n, IntegrableOn f (B n) μ)
    (hg : ∀ n, (A n).indicator g =ᵐ[μ] μ[(A n).indicator f | m])
    (hg' : ∀ n, (B n).indicator g' =ᵐ[μ] μ[(B n).indicator f | m]) : g =ᵐ[μ] g' :=
  ((isRelativeCondExp_iff_forall_indicator_ae_eq_condExp hA hA0 hfA).2 hg).ae_eq
    ((isRelativeCondExp_iff_forall_indicator_ae_eq_condExp hB hB0 hfB).2 hg')
    (sigmaIntegrable_of_measure_compl_iUnion_eq_zero hA hA0 hfA)

end IndicatorIdentities

/-- *Closedness under $`L^p` limits.* Let the trimmed measure {lean}`μ.trim hm` be σ-finite and
$`1 \le p \le \infty`. If {lean}`g` is a relative conditional expectation of every $`u(n)`, and the
functions $`u n \in L^p` converge in $`L^p` to $`f \in L^p`, then {lean}`g` is a relative
conditional expectation of {lean}`f`. -/
theorem IsRelativeCondExp.of_tendsto_eLpNorm [CompleteSpace E] [SigmaFinite (μ.trim hm)]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℕ → α → E} (h : ∀ n, IsRelativeCondExp hm μ (u n) g)
    (hu : ∀ n, MemLp (u n) p μ) (hf : MemLp f p μ)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - f) p μ) atTop (𝓝 0)) :
    IsRelativeCondExp hm μ f g := by
  obtain ⟨g', hg'⟩ := (hf.sigmaIntegrable hm hp).exists_isRelativeCondExp hm
  refine hg'.congr_right ?_
  -- `g - g'` is a relative conditional expectation of `u n - f`, so its `Lᵖ` seminorm is at most
  -- that of `u n - f`, which tends to zero.
  have hle (n : ℕ) : eLpNorm (g - g') p μ ≤ eLpNorm (u n - f) p μ :=
    ((h n).sub hg' ((hu n).sigmaIntegrable hm hp) (hf.sigmaIntegrable hm hp)).eLpNorm_le hp
  have h0 : eLpNorm (g - g') p μ = 0 := le_antisymm (ge_of_tendsto' hlim hle) bot_le
  rw [eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp).ne'] at h0
  filter_upwards [h0] with x hx using (sub_eq_zero.1 hx).symm

section Partition

variable [CompleteSpace E] {ι : Type*} [Countable ι] {cell : α → ι}

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- For the σ-algebra of a countable partition into the fibres of {lean}`cell`, a function is
σ-integrable exactly when it is integrable on each fibre. -/
theorem sigmaIntegrable_comap_iff :
    SigmaIntegrable (MeasurableSpace.comap cell ⊤) f μ ↔ ∀ i, IntegrableOn f (cell ⁻¹' {i}) μ := by
  refine ⟨fun ⟨A, hA, hAU, hfA⟩ i ↦ ?_, fun hf ↦ ?_⟩
  · -- A cover set meeting a fibre is a union of fibres, so it contains the whole fibre.
    rcases (cell ⁻¹' {i}).eq_empty_or_nonempty with he | ⟨x, rfl : cell x = i⟩
    · simp [he]
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hAU ▸ mem_univ x)
    exact (hfA n).mono_set ((hA n).preimage_singleton_subset_of_comap hn)
  · -- Enumerate the fibres through an injection `ι → ℕ`.
    obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
    refine ⟨fun n ↦ cell ⁻¹' (e ⁻¹' {n}), fun n ↦ ⟨_, trivial, rfl⟩,
      eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨e (cell x), rfl⟩, fun n ↦ ?_⟩
    rcases (subsingleton_singleton (a := n)).preimage he |>.eq_empty_or_singleton with h | ⟨i, h⟩
    · simp [h]
    · simpa only [h] using hf i

/-- The average of {lean}`f` over the fibre of each point is a relative conditional expectation of
{lean}`f` for the σ-algebra of the fibres of {lean}`cell`, if {lean}`f` has integral zero on every
fibre of infinite measure. -/
private theorem isRelativeCondExp_setAverage_fiber (hm : MeasurableSpace.comap cell ⊤ ≤ m0)
    (hzero : ∀ i, μ (cell ⁻¹' {i}) = ∞ → ∫ x in cell ⁻¹' {i}, f x ∂μ = 0) :
    IsRelativeCondExp hm μ f fun x ↦ ⨍ y in cell ⁻¹' {cell x}, f y ∂μ := by
  set F : ι → E := fun i ↦ ⨍ y in cell ⁻¹' {i}, f y ∂μ
  have hA (i : ι) : MeasurableSet[MeasurableSpace.comap cell ⊤] (cell ⁻¹' {i}) :=
    ⟨{i}, trivial, rfl⟩
  have hAU : ⋃ i, cell ⁻¹' {i} = univ := by ext; simp
  have hF (i : ι) (hi : μ (cell ⁻¹' {i}) = ∞) : F i = 0 := by
    simp [F, setAverage_eq, measureReal_def, hi]
  refine ⟨⟨_, finStronglyMeasurable_comp_of_forall_measure_fiber_eq_top hm hF, .rfl⟩,
    fun s hs hfs hFs ↦ ?_⟩
  obtain ⟨S, -, rfl⟩ := id hs
  -- Split the integrals over `cell ⁻¹' S` along the fibres.
  have hsplit (u : α → E) (hu : IntegrableOn u (cell ⁻¹' S) μ) :
      ∫ x in cell ⁻¹' S, u x ∂μ = ∑' i, ∫ x in cell ⁻¹' S ∩ cell ⁻¹' {i}, u x ∂μ := by
    have hSU : cell ⁻¹' S = ⋃ i, cell ⁻¹' S ∩ cell ⁻¹' {i} := by
      rw [← inter_iUnion, hAU, inter_univ]
    conv_lhs => rw [hSU]
    exact integral_iUnion (fun i ↦ hm _ (hs.inter (hA i)))
      (fun i j hij ↦ ((disjoint_singleton.2 hij).preimage cell).mono inter_subset_right
        inter_subset_right) (hSU ▸ hu)
  rw [hsplit _ hFs, hsplit f hfs]
  refine tsum_congr fun i ↦ ?_
  by_cases hiS : i ∈ S
  · rw [inter_eq_right.2 fun x hx ↦ by simp_all, setIntegral_congr_fun (hm _ (hA i))
      (fun x hx ↦ by simp_all : EqOn (fun x ↦ F (cell x)) (fun _ ↦ F i) _), setIntegral_const]
    -- The average over a fibre, times its measure, is the integral over it.
    rcases eq_or_ne (μ (cell ⁻¹' {i})) ∞ with hi | hi
    · rw [hF i hi, smul_zero, hzero i hi]
    · exact measure_smul_setAverage f hi
  · have hsub : cell ⁻¹' S ∩ cell ⁻¹' {i} = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hxS, hxi⟩ ↦ hiS (mem_singleton_iff.1 hxi ▸ hxS)
    simp [hsub]

/-- *Relative conditional expectations for a countable partition.* Let the sub-σ-algebra be
generated by the countable partition of the space into the fibres of {lean}`cell`, and let {lean}`f`
be integrable on each fibre. Then {lean}`f` has a relative conditional expectation {lean}`g` exactly
when {lean}`f` has integral zero on every fibre of infinite measure, and then {lean}`g` is almost
everywhere the average of {lean}`f` over the fibre of each point. This average is zero on the fibres
of infinite measure. -/
theorem isRelativeCondExp_comap_iff (hm : MeasurableSpace.comap cell ⊤ ≤ m0)
    (hf : ∀ i, IntegrableOn f (cell ⁻¹' {i}) μ) :
    IsRelativeCondExp hm μ f g ↔
      (∀ i, μ (cell ⁻¹' {i}) = ∞ → ∫ x in cell ⁻¹' {i}, f x ∂μ = 0) ∧
        g =ᵐ[μ] fun x ↦ ⨍ y in cell ⁻¹' {cell x}, f y ∂μ := by
  refine ⟨fun h ↦ ?_, fun ⟨hzero, hgF⟩ ↦
    (isRelativeCondExp_setAverage_fiber hm hzero).congr_right hgF.symm⟩
  obtain ⟨g₀, hg₀, hgg₀⟩ := h.exists_finStronglyMeasurable_trim_ae_eq
  -- On a fibre of infinite measure `g` vanishes, so the integral of `f` over it is zero.
  have hzero (i : ι) (hi : μ (cell ⁻¹' {i}) = ∞) : ∫ x in cell ⁻¹' {i}, f x ∂μ = 0 := by
    rw [← h.setIntegral_eq_of_integrableOn ⟨{i}, trivial, rfl⟩ (hf i),
      integral_congr_ae ((hgg₀.filter_mono ae_restrict_le).trans
        (ae_eq_zero_restrict_fiber_of_measure_eq_top hm hg₀ hi)), Pi.zero_def, integral_zero]
  exact ⟨hzero, h.ae_eq (isRelativeCondExp_setAverage_fiber hm hzero)
    (sigmaIntegrable_comap_iff.2 hf)⟩

end Partition

end IsRelativeCondExp

section Order

variable {m m0 : MeasurableSpace α} {μ : Measure α} [NormedSpace ℝ E] [CompleteSpace E]
  {hm : m ≤ m0}

namespace IsRelativeCondExp

/-- *Order preservation.* If real functions $`f \le h` almost everywhere are σ-integrable with
respect to {lean}`m` and have relative conditional expectations {lean}`g` and {lean}`k`, then
$`g \le k` almost everywhere. The trimmed measure {lean}`μ.trim hm` need not be σ-finite. -/
theorem ae_le {f h g k : α → ℝ} (hg : IsRelativeCondExp hm μ f g)
    (hk : IsRelativeCondExp hm μ h k) (hf : SigmaIntegrable m f μ) (hh : SigmaIntegrable m h μ)
    (hfh : f ≤ᵐ[μ] h) : g ≤ᵐ[μ] k := by
  obtain ⟨C, hC, -, hCU, hfhC⟩ := hf.exists_pairwise_disjoint_integrableOn hh
  refine ae_le_of_forall_subset_setIntegral_le hm hg.aestronglyMeasurable hk.aestronglyMeasurable
    hC hCU (fun n ↦ hg.integrableOn (hC n) (hfhC n).1)
    (fun n ↦ hk.integrableOn (hC n) (hfhC n).2) fun n s hs hsC ↦ ?_
  have hfs := (hfhC n).1.mono_set hsC
  have hhs := (hfhC n).2.mono_set hsC
  rw [hg.setIntegral_eq_of_integrableOn hs hfs, hk.setIntegral_eq_of_integrableOn hs hhs]
  exact setIntegral_mono_ae hfs hhs hfh

/-- *Positivity.* A relative conditional expectation of an almost everywhere nonnegative real
function that is σ-integrable with respect to {lean}`m` is almost everywhere nonnegative. -/
theorem ae_nonneg {f g : α → ℝ} (hg : IsRelativeCondExp hm μ f g) (hf : SigmaIntegrable m f μ)
    (hf0 : 0 ≤ᵐ[μ] f) : 0 ≤ᵐ[μ] g :=
  (aefinStronglyMeasurable_zero (μ := μ.trim hm)).isRelativeCondExp_self.ae_le hg
    (integrable_zero α ℝ μ).sigmaIntegrable hf hf0

/-- *Agreement with the nonnegative conditional expectation.* If {lean}`μ.trim hm` is σ-finite, a
relative conditional expectation {lean}`g` of an almost everywhere nonnegative real function
{lean}`f` that is σ-integrable with respect to {lean}`m` agrees almost everywhere, read in
$`\mathbb{R}\ge0\infty`, with Mathlib's conditional expectation {name}`MeasureTheory.condLExp` of
{lean}`f`. -/
theorem ofReal_ae_eq_condLExp [SigmaFinite (μ.trim hm)] {f g : α → ℝ}
    (hg : IsRelativeCondExp hm μ f g) (hf : SigmaIntegrable m f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[μ] μ⁻[fun x ↦ ENNReal.ofReal (f x) | m] := by
  obtain ⟨g₀, hg₀, hgg₀⟩ := hg.exists_finStronglyMeasurable_trim_ae_eq
  have hg0 : 0 ≤ᵐ[μ] g := hg.ae_nonneg hf hf0
  obtain ⟨C, hC, hCd, hCU, hfgC⟩ := hf.exists_pairwise_disjoint_integrableOn hg.sigmaIntegrable
  refine (hgg₀.fun_comp ENNReal.ofReal).trans <| ae_eq_condLExp hm μ _
    (ENNReal.measurable_ofReal.comp hg₀.stronglyMeasurable.measurable) fun s hs ↦ ?_
  -- Both set integrals split over the disjoint cover, on whose pieces `f` and `g` are integrable.
  have hsC : ∀ n, MeasurableSet (s ∩ C n) := fun n ↦ hm _ (hs.inter (hC n))
  have hdisj : Pairwise (Disjoint on fun n ↦ s ∩ C n) := fun i j hij ↦
    (hCd hij).mono inter_subset_right inter_subset_right
  have hsU : s = ⋃ n, s ∩ C n := by rw [← inter_iUnion, hCU, inter_univ]
  have hg₀s : ∫⁻ x in s, (ENNReal.ofReal ∘ g₀) x ∂μ = ∫⁻ x in s, ENNReal.ofReal (g x) ∂μ :=
    lintegral_congr_ae (ae_restrict_of_ae (hgg₀.mono fun x hx ↦ by simp [hx]))
  rw [hg₀s, hsU, lintegral_iUnion hsC hdisj, lintegral_iUnion hsC hdisj]
  refine tsum_congr fun n ↦ ?_
  have hfs := (hfgC n).1.mono_set (inter_subset_right (s := s))
  have hgs := (hfgC n).2.mono_set (inter_subset_right (s := s))
  rw [← ofReal_integral_eq_lintegral_ofReal hgs (ae_restrict_of_ae hg0),
    ← ofReal_integral_eq_lintegral_ofReal hfs (ae_restrict_of_ae hf0),
    hg.setIntegral_eq (hs.inter (hC n)) hfs hgs]

/-- *Norm inequality.* If {lean}`f` is σ-integrable with respect to {lean}`m`, {lean}`g` is a
relative conditional expectation of {lean}`f` and {lean}`k` one of $`\|f\|`, then $`\|g\| \le k`
almost everywhere. The trimmed measure {lean}`μ.trim hm` need not be σ-finite. -/
theorem ae_norm_le {f g : α → E} {k : α → ℝ} (hg : IsRelativeCondExp hm μ f g)
    (hk : IsRelativeCondExp hm μ (fun x ↦ ‖f x‖) k) (hf : SigmaIntegrable m f μ) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ k x := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  -- After conditioning, every functional of norm at most one stays below `k`.
  have hφ (φ : StrongDual ℝ E) (hφ1 : ‖φ‖ ≤ (1 : ℝ)) : ∀ᵐ x ∂μ, φ (g x) ≤ k x := by
    refine ae_le_of_forall_subset_setIntegral_le hm
      (φ.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable) hk.aestronglyMeasurable
      hA hAU (fun n ↦ φ.integrable_comp (hg.integrableOn (hA n) (hfA n)))
      (fun n ↦ hk.integrableOn (hA n) (hfA n).norm) fun n s hs hsA ↦ ?_
    have hfs := (hfA n).mono_set hsA
    rw [φ.integral_comp_comm (hg.integrableOn hs hfs), hg.setIntegral_eq_of_integrableOn hs hfs,
      hk.setIntegral_eq_of_integrableOn hs hfs.norm]
    calc φ (∫ x in s, f x ∂μ) ≤ ‖φ (∫ x in s, f x ∂μ)‖ := Real.le_norm_self _
      _ ≤ 1 * ‖∫ x in s, f x ∂μ‖ := φ.le_of_opNorm_le hφ1 _
      _ ≤ ∫ x in s, ‖f x‖ ∂μ := by rw [one_mul]; exact norm_integral_le_integral_norm _
  -- Countably many such functionals recover the norm on the separable range of a strongly
  -- measurable representative of `g`.
  have hgm := hg.aestronglyMeasurable
  obtain ⟨D, hDc, hD1, hDn⟩ :=
    hgm.stronglyMeasurable_mk.isSeparable_range.exists_countable_dual_norming (𝕜 := ℝ)
  have hD : ∀ᵐ x ∂μ, ∀ φ ∈ D, ‖φ (g x)‖ ≤ k x := by
    rw [ae_ball_iff hDc]
    intro φ hφD
    filter_upwards [hφ φ (hD1 φ hφD), hφ (-φ) (by rw [norm_neg]; exact hD1 φ hφD)] with x h₁ h₂
    rw [neg_apply] at h₂
    exact abs_le.2 ⟨by linarith, h₁⟩
  filter_upwards [hD, hgm.ae_eq_mk] with x hx hgx
  rw [hgx] at hx ⊢
  exact (hDn _ (mem_range_self x)).2 (forall_mem_image.2 hx)

/-- *Measurable norm bounds.* Let {lean}`μ.trim hm` be σ-finite. If $`\|f\| \le r` almost everywhere
for a real function {lean}`r` that is almost everywhere strongly {lean}`m`-measurable, then every
relative conditional expectation {lean}`g` of {lean}`f` satisfies $`\|g\| \le r` almost everywhere.
-/
theorem ae_norm_le_of_ae_norm_le [SigmaFinite (μ.trim hm)] {f g : α → E} {r : α → ℝ}
    (h : IsRelativeCondExp hm μ f g) (hf : AEStronglyMeasurable f μ)
    (hr : AEStronglyMeasurable[m] r μ) (hfr : ∀ᵐ x ∂μ, ‖f x‖ ≤ r x) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ r x := by
  have hrσ := hr.sigmaIntegrable hm
  have hfσ := hrσ.mono' hf hfr
  -- Compare `g` with a relative conditional expectation `k` of `‖f‖`, and `k` with `r`.
  obtain ⟨k, hk⟩ := SigmaIntegrable.exists_isRelativeCondExp (E := ℝ) hm hfσ.norm
  filter_upwards [h.ae_norm_le hk hfσ,
    hk.ae_le (hrσ.isRelativeCondExp_self hr) hfσ.norm hrσ hfr] with x h₁ h₂
  exact h₁.trans h₂

/-- *Conditional monotone convergence.* Let $`f(n)` be an almost everywhere increasing sequence of
almost everywhere strongly measurable real functions converging almost everywhere to {lean}`F`,
where {lean}`f 0` and {lean}`F` are σ-integrable with respect to {lean}`m`. If $`g(n)` is a relative
conditional expectation of $`f(n)` and {lean}`G` one of {lean}`F`, then almost everywhere $`g(n)`
increases to {lean}`G`. The trimmed measure {lean}`μ.trim hm` need not be σ-finite. -/
theorem ae_monotone_and_tendsto_of_monotone {f g : ℕ → α → ℝ} {F G : α → ℝ}
    (hG : IsRelativeCondExp hm μ F G) (hg : ∀ n, IsRelativeCondExp hm μ (f n) (g n))
    (hfm : ∀ n, AEStronglyMeasurable (f n) μ) (hf0 : SigmaIntegrable m (f 0) μ)
    (hF : SigmaIntegrable m F μ) (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
    ∀ᵐ x ∂μ, Monotone (fun n ↦ g n x) ∧ Tendsto (fun n ↦ g n x) atTop (𝓝 (G x)) := by
  obtain ⟨C, hC, -, hCU, hC0⟩ := hf0.exists_pairwise_disjoint_integrableOn hF
  have hfle (n : ℕ) : f 0 ≤ᵐ[μ] f n ∧ f n ≤ᵐ[μ] F :=
    ⟨hmono.mono fun x hx ↦ hx (Nat.zero_le n),
      (hmono.and hlim).mono fun x hx ↦ hx.1.ge_of_tendsto hx.2 n⟩
  -- Every `f n` is integrable on each piece of the common cover of `f 0` and `F`.
  have hfC (n j : ℕ) : IntegrableOn (f n) (C j) μ :=
    integrable_of_le_of_le (hfm n).restrict (ae_restrict_of_ae (hfle n).1)
      (ae_restrict_of_ae (hfle n).2) (hC0 j).1 (hC0 j).2
  have hfσ (n : ℕ) : SigmaIntegrable m (f n) μ := ⟨C, hC, hCU, hfC n⟩
  -- By order preservation, `g n` increases and stays below `G`.
  have hgmono : ∀ᵐ x ∂μ, Monotone fun n ↦ g n x := by
    have : ∀ᵐ x ∂μ, ∀ n, g n x ≤ g (n + 1) x := ae_all_iff.2 fun n ↦
      (hg n).ae_le (hg (n + 1)) (hfσ n) (hfσ (n + 1)) (hmono.mono fun x hx ↦ hx n.le_succ)
    filter_upwards [this] with x hx using monotone_nat_of_le_succ hx
  have hgG : ∀ᵐ x ∂μ, ∀ n, g n x ≤ G x :=
    ae_all_iff.2 fun n ↦ (hg n).ae_le hG (hfσ n) hF (hfle n).2
  -- So `g n` converges almost everywhere to its supremum `L ≤ G`.
  set L : α → ℝ := fun x ↦ ⨆ n, g n x
  have hgL : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (L x)) := by
    filter_upwards [hgmono, hgG] with x hx hxG
    exact tendsto_atTop_ciSup hx ⟨G x, forall_mem_range.2 hxG⟩
  have hLG : L ≤ᵐ[μ] G := by
    filter_upwards [hgG] with x hxG using ciSup_le hxG
  -- On each piece, `L` and `G` have the same integral, the limit of `∫ g n = ∫ f n`.
  have hGL (j : ℕ) : G =ᵐ[μ.restrict (C j)] L := by
    have hgC (n : ℕ) := (hg n).integrableOn (hC j) (hfC n j)
    have hGC := hG.integrableOn (hC j) (hC0 j).2
    have hLC : IntegrableOn L (C j) μ := integrable_of_le_of_le
      (aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hgC n).1) (ae_restrict_of_ae hgL))
      (ae_restrict_of_ae ((hgmono.and hgL).mono fun x hx ↦ hx.1.ge_of_tendsto hx.2 0))
      (ae_restrict_of_ae hLG) (hgC 0) hGC
    have hfg : (fun n ↦ ∫ x in C j, g n x ∂μ) = fun n ↦ ∫ x in C j, f n x ∂μ :=
      funext fun n ↦ (hg n).setIntegral_eq_of_integrableOn (hC j) (hfC n j)
    have hint : ∫ x in C j, L x ∂μ = ∫ x in C j, G x ∂μ := by
      refine tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hgC hLC
        (ae_restrict_of_ae hgmono) (ae_restrict_of_ae hgL)) ?_
      rw [hfg, hG.setIntegral_eq_of_integrableOn (hC j) (hC0 j).2]
      exact integral_tendsto_of_tendsto_of_monotone (fun n ↦ hfC n j) (hC0 j).2
        (ae_restrict_of_ae hmono) (ae_restrict_of_ae hlim)
    exact ((integral_eq_iff_of_ae_le hLC hGC (ae_restrict_of_ae hLG)).1 hint).symm
  have hGL' : G =ᵐ[μ] L := by
    rw [← Measure.restrict_univ (μ := μ), ← hCU]
    exact (ae_restrict_iUnion_iff _ _).2 hGL
  filter_upwards [hgmono, hgL, hGL'] with x hx hxL hxG
  exact ⟨hx, hxG ▸ hxL⟩

/-- *Conditional Jensen inequality.* Let {lean}`μ.trim hm` be σ-finite and let
$`\varphi : E \to \mathbb{R}` be convex and lower semicontinuous on a closed set {lean}`s`
containing almost every value of {lean}`f`. If {lean}`f` and $`\varphi \circ f` are σ-integrable
with respect to {lean}`m`, {lean}`g` is a relative conditional expectation of {lean}`f` and
{lean}`k` one of $`\varphi \circ f`, then $`\varphi \circ g \le k` almost everywhere. -/
theorem ae_comp_le_of_convexOn [SigmaFinite (μ.trim hm)] {f g : α → E} {k : α → ℝ} {φ : E → ℝ}
    {s : Set E} (hg : IsRelativeCondExp hm μ f g) (hk : IsRelativeCondExp hm μ (φ ∘ f) k)
    (hφ_cvx : ConvexOn ℝ s φ) (hφ_cont : LowerSemicontinuousOn φ s) (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hs : IsClosed s) (hf : SigmaIntegrable m f μ) (hφf : SigmaIntegrable m (φ ∘ f) μ) :
    φ ∘ g ≤ᵐ[μ] k := by
  obtain ⟨C, hC, -, hCU, hfC⟩ := hf.exists_pairwise_disjoint_integrableOn hφf
  rw [← Measure.restrict_univ (μ := μ), ← hCU, EventuallyLE, ae_restrict_iUnion_iff]
  intro n
  -- On `C n`, both relative expectations are conditional expectations for the restricted measure.
  have : SigmaFinite ((μ.restrict (C n)).trim hm) := by
    rw [← restrict_trim hm μ (hC n)]
    infer_instance
  filter_upwards [(hg.restrict (hC n)).ae_eq_condExp (hfC n).1,
    (hk.restrict (hC n)).ae_eq_condExp (hfC n).2,
    hφ_cvx.map_condExp_le hm hφ_cont (ae_restrict_of_ae hfs) hs (hfC n).1 (hfC n).2]
    with x h₁ h₂ h₃
  simpa only [Function.comp_apply, h₁, h₂] using h₃

/-- *Conditional Fatou lemma.* Let {lean}`μ.trim hm` be σ-finite and let $`f(n)` be almost
everywhere nonnegative real functions, σ-integrable with respect to {lean}`m`, with relative
conditional expectations $`g(n)`. If {lean}`F` is σ-integrable with respect to {lean}`m` with
relative conditional expectation {lean}`G`, and $`F \le \liminf f n` almost everywhere in
$`\mathbb{R}\ge0\infty`, then $`G \le \liminf g n` almost everywhere in $`\mathbb{R}\ge0\infty`. -/
theorem ae_ofReal_le_liminf [SigmaFinite (μ.trim hm)] {f g : ℕ → α → ℝ} {F G : α → ℝ}
    (hG : IsRelativeCondExp hm μ F G) (hg : ∀ n, IsRelativeCondExp hm μ (f n) (g n))
    (hf : ∀ n, SigmaIntegrable m (f n) μ) (hF : SigmaIntegrable m F μ) (hf0 : ∀ n, 0 ≤ᵐ[μ] f n)
    (hFf : ∀ᵐ x ∂μ, ENNReal.ofReal (F x) ≤ liminf (fun n ↦ ENNReal.ofReal (f n x)) atTop) :
    ∀ᵐ x ∂μ, ENNReal.ofReal (G x) ≤ liminf (fun n ↦ ENNReal.ofReal (g n x)) atTop := by
  -- The tail infima `h n` of `f`, capped by the positive part `F'` of `F`, increase to `F'`.
  set F' : α → ℝ := fun x ↦ max (F x) 0
  set h : ℕ → α → ℝ := fun n x ↦ min (F' x) (⨅ k, f (n + k) x)
  have hf0' : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f n x := ae_all_iff.2 hf0
  have hbdd {x : α} (hx : ∀ n, 0 ≤ f n x) : BddBelow (range fun n ↦ f n x) :=
    ⟨0, forall_mem_range.2 hx⟩
  have hF'σ : SigmaIntegrable m F' μ := hF.norm.mono'
    (hF.aestronglyMeasurable.aemeasurable.max aemeasurable_const).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (le_max_right _ _)).trans_le
      (max_le (Real.le_norm_self _) (norm_nonneg _)))
  have hh0 : ∀ᵐ x ∂μ, ∀ n, 0 ≤ h n x := hf0'.mono fun x hx n ↦
    le_min (le_max_right _ _) (Real.iInf_nonneg fun k ↦ hx (n + k))
  have hhσ (n : ℕ) : SigmaIntegrable m (h n) μ := hF'σ.mono'
    (hF'σ.aestronglyMeasurable.aemeasurable.min (AEMeasurable.iInf fun k ↦
      (hf (n + k)).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    (hh0.mono fun x hx ↦ (Real.norm_of_nonneg (hx n)).trans_le (min_le_left _ _))
  have hhf : ∀ᵐ x ∂μ, ∀ n k, h n x ≤ f (n + k) x := hf0'.mono fun x hx n k ↦
    (min_le_right _ _).trans (ciInf_le ((hbdd hx).mono (range_comp_subset_range _ _)) k)
  have hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ h n x := hf0'.mono fun x hx _ _ hmn ↦
    min_le_min le_rfl ((hbdd hx).monotone_ciInf_add hmn)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (F' x)) := by
    filter_upwards [hFf, hh0] with x hxF hx0
    -- In `ℝ≥0∞`, the tail infima increase to `liminf f n ≥ F'`.
    have hmono' := (OrderBot.bddBelow (range fun n ↦ ENNReal.ofReal (f n x))).monotone_ciInf_add
    have hF'le : ENNReal.ofReal (F' x) ≤ ⨆ n, ⨅ k, ENNReal.ofReal (f (n + k) x) := by
      rw [liminf_eq_iSup_iInf_of_nat' (u := fun n ↦ ENNReal.ofReal (f n x))] at hxF
      simpa [F', ENNReal.ofReal_max, add_comm] using hxF
    have hten : Tendsto (fun n ↦ ENNReal.ofReal (h n x)) atTop (𝓝 (ENNReal.ofReal (F' x))) := by
      have := (tendsto_const_nhds (x := ENNReal.ofReal (F' x))).min (tendsto_atTop_iSup hmono')
      rw [min_eq_left hF'le] at this
      exact this.congr fun n ↦ by rw [ENNReal.ofReal_min, ENNReal.ofReal_iInf]
    have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hten
    rw [ENNReal.toReal_ofReal (le_max_right _ _)] at this
    exact this.congr fun n ↦ ENNReal.toReal_ofReal (hx0 n)
  -- By conditional monotone convergence, the expectations `H n` of `h n` increase to an
  -- expectation `G'` of `F'`, and `H n ≤ g (k + n)` by order preservation.
  obtain ⟨G', hG'⟩ := hF'σ.exists_isRelativeCondExp hm
  choose H hH using fun n ↦ (hhσ n).exists_isRelativeCondExp hm
  have hHG' := ae_monotone_and_tendsto_of_monotone hG' hH (fun n ↦ (hhσ n).aestronglyMeasurable)
    (hhσ 0) hF'σ hmono hlim
  have hHg : ∀ᵐ x ∂μ, ∀ n k, H n x ≤ g (n + k) x := ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦
    (hH n).ae_le (hg (n + k)) (hhσ n) (hf (n + k)) (hhf.mono fun x hx ↦ hx n k)
  have hGG' : G ≤ᵐ[μ] G' := hG.ae_le hG' hF hF'σ (ae_of_all _ fun x ↦ le_max_left _ _)
  filter_upwards [hHG', hHg, hGG'] with x hx hxg hxG
  rw [liminf_eq_iSup_iInf_of_nat' (u := fun n ↦ ENNReal.ofReal (g n x))]
  exact (ENNReal.ofReal_le_ofReal hxG).trans <| le_of_tendsto'
    ((ENNReal.continuous_ofReal.tendsto _).comp hx.2) fun n ↦
      le_iSup_of_le n <| le_iInf fun k ↦
        ENNReal.ofReal_le_ofReal ((hxg n k).trans_eq (by rw [add_comm]))

/-- *Conditional dominated convergence.* Let {lean}`μ.trim hm` be σ-finite and let $`f(n)` be almost
everywhere strongly measurable functions converging almost everywhere to {lean}`F`, with
$`\|f(n)\| \le \operatorname{bound}` almost everywhere for a real function {lean}`bound` that is
σ-integrable with respect to {lean}`m`. If $`g(n)` is a relative conditional expectation of $`f(n)`
and {lean}`G` one of {lean}`F`, then $`g(n)` converges almost everywhere to {lean}`G`. -/
theorem ae_tendsto_of_dominated_convergence [SigmaFinite (μ.trim hm)] {f g : ℕ → α → E}
    {F G : α → E} {bound : α → ℝ} (hG : IsRelativeCondExp hm μ F G)
    (hg : ∀ n, IsRelativeCondExp hm μ (f n) (g n)) (hfm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hbound : SigmaIntegrable m bound μ) (hfb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (G x)) := by
  -- the good set, where the domination and the convergence hold
  set P : α → Prop := fun x ↦ (∀ n, ‖f n x‖ ≤ bound x) ∧ Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))
  have hP : ∀ᵐ x ∂μ, P x := (ae_all_iff.2 hfb).and hlim
  have hFb {x : α} (hx : P x) : ‖F x‖ ≤ bound x := le_of_tendsto' hx.2.norm hx.1
  have hFm : AEStronglyMeasurable F μ := aestronglyMeasurable_of_tendsto_ae _ hfm hlim
  have hfF {x : α} (hx : P x) (n : ℕ) : ‖f n x - F x‖ ≤ 2 * bound x := by
    linarith [norm_sub_le (f n x) (F x), hx.1 n, hFb hx]
  have h2b : SigmaIntegrable m (fun x ↦ 2 * bound x) μ := hbound.smul (2 : ℝ)
  -- The tail suprema `D N` of `‖f n - F‖` decrease to `0` and are dominated by `2 * bound`.
  set D : ℕ → α → ℝ := fun N x ↦ ⨆ j, ‖f (N + j) x - F x‖
  have hD0 (N : ℕ) (x : α) : 0 ≤ D N x := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hbdd {x : α} (hx : P x) : BddAbove (range fun n ↦ ‖f n x - F x‖) :=
    ⟨2 * bound x, forall_mem_range.2 (hfF hx)⟩
  have hDσ (N : ℕ) : SigmaIntegrable m (-D N) μ := h2b.mono'
    (AEMeasurable.iSup fun j ↦ ((hfm (N + j)).sub hFm).norm.aemeasurable).aestronglyMeasurable.neg
    (hP.mono fun x hx ↦ by
      rw [Pi.neg_apply, norm_neg, Real.norm_of_nonneg (hD0 N x)]
      exact ciSup_le fun j ↦ hfF hx (N + j))
  have hmono : ∀ᵐ x ∂μ, Monotone fun N ↦ (-D N) x := hP.mono fun x hx _ _ hmn ↦
    neg_le_neg ((hbdd hx).antitone_ciSup_add hmn)
  have hDlim : ∀ᵐ x ∂μ, Tendsto (fun N ↦ (-D N) x) atTop (𝓝 ((0 : α → ℝ) x)) :=
    hP.mono fun x hx ↦ by simpa using hx.2.tendsto_iSup_norm_add_sub.neg
  -- By conditional monotone convergence, the expectations `-K N` of `D N` decrease to `0`.
  choose K hK using fun N ↦ (hDσ N).exists_isRelativeCondExp hm
  have hKlim := ae_monotone_and_tendsto_of_monotone isRelativeCondExp_zero hK
    (fun N ↦ (hDσ N).aestronglyMeasurable) (hDσ 0) (integrable_zero α ℝ μ).sigmaIntegrable
    hmono hDlim
  -- The norm inequality and order preservation give `‖g N - G‖ ≤ -K N`.
  have hgG (N : ℕ) : ∀ᵐ x ∂μ, ‖g N x - G x‖ ≤ -K N x := by
    have hσ : SigmaIntegrable m (f N - F) μ :=
      h2b.mono' ((hfm N).sub hFm) (hP.mono fun x hx ↦ hfF hx N)
    obtain ⟨L, hL⟩ := hσ.norm.exists_isRelativeCondExp hm
    have hfσ (n : ℕ) : SigmaIntegrable m (f n) μ := hbound.mono' (hfm n) (hfb n)
    have hFσ : SigmaIntegrable m F μ := hbound.mono' hFm (hP.mono fun x hx ↦ hFb hx)
    have hfD : (fun x ↦ ‖(f N - F) x‖) ≤ᵐ[μ] -(-D N) := hP.mono fun x hx ↦ by
      simpa [D] using le_ciSup (f := fun j ↦ ‖f (N + j) x - F x‖)
        ((hbdd hx).mono (range_comp_subset_range (N + ·) fun n ↦ ‖f n x - F x‖)) 0
    filter_upwards [((hg N).sub hG (hfσ N) hFσ).ae_norm_le hL hσ,
      hL.ae_le (hK N).neg hσ.norm (hDσ N).neg hfD] with x h₁ h₂
    exact h₁.trans h₂
  filter_upwards [hKlim, ae_all_iff.2 hgG] with x hx hxg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun N ↦ norm_nonneg _) hxg (by simpa using hx.2.neg)

end IsRelativeCondExp

end Order

section Tower

variable {m m₁ m0 : MeasurableSpace α} {μ : Measure α} [NormedSpace ℝ E] [CompleteSpace E]
  {hm : m ≤ m0} {f g : α → E}

namespace IsRelativeCondExp

/-- Conditioning first on {lean}`m` and then on a coarser σ-algebra {lean}`m₁` gives a relative
conditional expectation on {lean}`m₁` of the original function. -/
theorem trans {hm₁₀ : m₁ ≤ m0} {k : α → E}
    (h : IsRelativeCondExp hm μ f g) (hk : IsRelativeCondExp hm₁₀ μ g k) (hm₁ : m₁ ≤ m) :
    IsRelativeCondExp hm₁₀ μ f k := by
  refine ⟨hk.exists_finStronglyMeasurable_trim_ae_eq, fun s hs hfs hks ↦ ?_⟩
  have hs' := hm₁ s hs
  exact (hk.setIntegral_eq hs (h.integrableOn hs' hfs) hks).trans
    (h.setIntegral_eq_of_integrableOn hs' hfs)

/-- A relative conditional expectation of {lean}`f` with respect to {lean}`m` is σ-integrable with
respect to every $`m_1 \le m` with respect to which {lean}`f` is σ-integrable. -/
theorem sigmaIntegrable_of_le (h : IsRelativeCondExp hm μ f g) (hm₁ : m₁ ≤ m)
    (hf : SigmaIntegrable m₁ f μ) : SigmaIntegrable m₁ g μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  exact ⟨A, hA, hAU, fun n ↦ h.integrableOn (hm₁ _ (hA n)) (hfA n)⟩

/-- *Tower property.* Let $`m_1 \le m` and let {lean}`f` be σ-integrable with respect to {lean}`m₁`.
If {lean}`g` is a relative conditional expectation of {lean}`f` with respect to {lean}`m` and
{lean}`k` is one with respect to {lean}`m₁`, then {lean}`k` is a relative conditional expectation of
{lean}`g` with respect to {lean}`m₁`. Neither trimmed measure needs to be σ-finite. -/
theorem isRelativeCondExp_of_le {hm₁₀ : m₁ ≤ m0} {k : α → E}
    (h : IsRelativeCondExp hm μ f g) (hk : IsRelativeCondExp hm₁₀ μ f k) (hm₁ : m₁ ≤ m)
    (hf : SigmaIntegrable m₁ f μ) : IsRelativeCondExp hm₁₀ μ g k := by
  obtain ⟨A, hA, hAU, hfA⟩ := hf
  refine (isRelativeCondExp_iff_forall_subset_setIntegral_eq
    hk.exists_finStronglyMeasurable_trim_ae_eq hA hAU
    (fun n ↦ h.integrableOn (hm₁ _ (hA n)) (hfA n)) fun n ↦ hk.integrableOn (hA n) (hfA n)).2
    fun n s hs hsA ↦ ?_
  rw [hk.setIntegral_eq_of_integrableOn hs ((hfA n).mono_set hsA),
    h.setIntegral_eq_of_integrableOn (hm₁ _ hs) ((hfA n).mono_set hsA)]

end IsRelativeCondExp

end Tower

end TauCeti
