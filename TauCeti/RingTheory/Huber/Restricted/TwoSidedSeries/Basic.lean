/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Pi
public import TauCeti.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.Topology.Algebra.Nonarchimedean.ZeroAtFilter
import scripts.DocRoles

set_option doc.verso true

/-!
# Two-sided restricted series $`A\langle X, X^{-1}\rangle`

Wedhorn's Example 6.39 introduces, for a Tate ring $`A`, the ring of formal series
$`\sum_{n \in \mathbb{Z}} a_n X^n` whose coefficients satisfy a convergence condition: for every
neighbourhood $`U` of zero, all but finitely many $`a_n` lie in $`U`. This module builds the
underlying coefficient object — the $`A`-module of such two-sided families — together with its
coefficients, extensionality, and the decomposition of that module by degree.

The condition is exactly the one
{name (scope := "TauCeti.RingTheory.Huber.Restricted.PowerSeries")}`TauCeti.Huber.IsRestricted`
already expresses for the one-sided series $`A\langle X_1, \ldots, X_k\rangle`: a coefficient family
tending to $`0` along the cofinite filter, i.e. Mathlib's {name}`Filter.ZeroAtFilter` at
{name}`Filter.cofinite`. Nothing in that predicate refers to the shape of the index set, so the
two-sided object is the same notion indexed by $`\mathbb{Z}` rather than by
{forward_lean}`Fin k →₀ ℕ`, and is built from the same Mathlib primitive
({name}`Filter.zeroAtFilterSubmodule`) that
{name (scope := "TauCeti.RingTheory.Huber.Restricted.PowerSeries")}`TauCeti.Huber.restrictedMvPowerSeriesSubmodule`
is built from.

## Why this file is not called Laurent

Two neighbouring modules already use that word for different objects, and a third meaning would be
a placement hazard:

* {module -checked}`TauCeti.RingTheory.Huber.Restricted.Laurent` is Wedhorn's *Example 6.38* — the
  *Laurent rational subsets* $`\{|f| \le 1\}` and $`\{|f| \ge 1\}`, whose coordinate rings
  $`A\langle X\rangle/(f - X)` and $`A\langle X\rangle/(1 - f X)` are quotients of the *one-sided*
  $`A\langle X\rangle`. Those are the two _pieces_ of the cover whose _overlap_ is the ring this
  file serves.
* {module -checked}`TauCeti.RingTheory.Huber.LaurentSeries` is the formal Laurent series *field*
  $`K((X))` over a _field_ $`K` with the $`X`-adic topology. That is a different object in three
  ways: its base is a field rather than an arbitrary Tate ring, its series have only finitely many
  negative terms, and its topology is $`X`-adic rather than coefficientwise. It is *not* reusable
  here; the distinguishing feature is precisely the convergence condition on the coefficients.

## Main definitions

* {forward}`TauCeti.Huber.twoSidedRestrictedSubmodule`: the $`A`-module of two-sided restricted
  families, the coefficient object underlying $`A\langle X, X^{-1}\rangle`.

## Main results

* {forward}`TauCeti.Huber.mem_twoSidedRestrictedSubmodule_iff_finite_notMem`: Example 6.39's
  defining condition verbatim — membership is the finiteness condition on open additive subgroups.
  It is the $`\mathbb{Z}` case of
  {name}`NonarchimedeanAddGroup.zeroAtFilter_cofinite_iff_finite_notMem`, which is stated for an
  arbitrary index type in {module}`TauCeti.Topology.Algebra.Nonarchimedean.ZeroAtFilter` because
  neither direction of it looks at the index set or at series.
* {forward}`TauCeti.Huber.twoSidedRestrictedSubmodule_ext`: coefficientwise extensionality.
* {forward}`TauCeti.Huber.single_mem_twoSidedRestrictedSubmodule`: a family supported at one degree
  is restricted.
* {forward}`TauCeti.Huber.twoSidedRestrictedSubmodule_eq_sup` and
  {forward}`TauCeti.Huber.disjoint_twoSidedRestricted_nonneg_neg`: *the degree decomposition and its
  directness* — $`A\langle X, X^{-1}\rangle` is the sum of its non-negative and negative parts, and
  that sum is direct. This is fact (i) of Wedhorn's Lemma 8.33 at the level of coefficients, and it
  is what the diagram chase there needs; the Example 6.39 universal property does not supply it.
* {forward}`TauCeti.Huber.twoSidedRestrictedSubmodule_eq_sup_compl` and
  {forward}`TauCeti.Huber.disjoint_twoSidedRestricted_compl`: the same decomposition and directness
  along an arbitrary set of degrees and its complement, of which the sign partition above is a
  special case. Nothing in either argument uses the order on $`\mathbb{Z}`, only that the two sets
  are complementary.
* {name}`Filter.ZeroAtFilter.of_eventually_eq_or_eq_zero`: zeroing coefficients keeps a family
  restricted. Stated pointwise rather than for an indicator, so it carries no decidability
  hypothesis; it is what makes the decomposition land inside the submodule rather than merely
  inside $`\mathbb{Z} \to M`.

## Implementation notes

Only the additive and $`A`-module structure and the degree decomposition are built here. The
coefficient multiplication, whose infinite antidiagonals require a summability argument in a
complete ring, is constructed in
{module -checked}`TauCeti.RingTheory.Huber.Restricted.TwoSidedSeries.Convolution`, and the ring
structure in {module -checked}`TauCeti.RingTheory.Huber.Restricted.TwoSidedSeries.Ring`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Example 6.39 and §8.2.1,
  Lemma 8.33.
-/

public section

open Filter Topology

namespace TauCeti.Huber

section Submodule

variable (A M : Type*) [Semiring A] [AddCommMonoid M] [TopologicalSpace M] [Module A M]
  [ContinuousAdd M] [ContinuousConstSMul A M]

/-- *The two-sided restricted {lean}`M`-valued families*: the {lean}`A`-module of families
$`\mathbb{Z} \to M` tending to $`0` along the cofinite filter, i.e. those whose coefficients leave
every neighbourhood of zero finitely often.

At $`M = A` this is the coefficient object of Wedhorn's $`A\langle X, X^{-1}\rangle` (Example 6.39);
its ring structure is built in
{module -checked}`TauCeti.RingTheory.Huber.Restricted.TwoSidedSeries.Ring`.

This is the condition of
{name (scope := "TauCeti.RingTheory.Huber.Restricted.PowerSeries")}`TauCeti.Huber.restrictedMvPowerSeriesSubmodule`
at the index set $`\mathbb{Z}`, and is built from the same Mathlib primitive. -/
def twoSidedRestrictedSubmodule : Submodule A (ℤ → M) :=
  Filter.zeroAtFilterSubmodule A (Filter.cofinite : Filter ℤ)

variable {A M}

/-- Membership is the convergence condition on the coefficient family. -/
@[simp]
theorem mem_twoSidedRestrictedSubmodule {f : ℤ → M} :
    f ∈ twoSidedRestrictedSubmodule A M ↔ ZeroAtFilter cofinite f := (Iff.rfl)

/-- *Coefficientwise extensionality*: two members of the submodule that agree at every index are
equal. This is subtype-and-function extensionality, nothing more — in particular it does _not_ say
that a coefficient family is recovered from any sum it represents, which would need a topology on
$`A\langle X, X^{-1}\rangle` and an evaluation map. -/
@[ext]
theorem twoSidedRestrictedSubmodule_ext {f g : twoSidedRestrictedSubmodule A M}
    (h : ∀ n, (f : ℤ → M) n = (g : ℤ → M) n) : f = g :=
  Subtype.ext (funext h)

/-- *A family supported at a single degree is restricted.* At $`M = A` these are the monomials
$`a X^n` of $`A\langle X, X^{-1}\rangle`, and this is the two-sided counterpart of
{name (scope := "TauCeti.RingTheory.Huber.Restricted.PowerSeries")}`TauCeti.Huber.isRestricted_monomial`.
-/
-- Not `@[simp]`: `mem_twoSidedRestrictedSubmodule` is already `@[simp]` and simplifies the
-- left-hand side, so `simpNF` rejects this as a simp lemma.
theorem single_mem_twoSidedRestrictedSubmodule (n : ℤ) (m : M) :
    Pi.single n m ∈ twoSidedRestrictedSubmodule A M :=
  -- the support of `Pi.single n m` lies in `{n}`, so it is finite and the family is eventually zero
  -- along the cofinite filter
  (tendsto_cofinite_pure_iff.mpr Pi.subsingleton_support_single.finite).mono_right (pure_le_nhds 0)

end Submodule

section WedhornCriterion

variable {A M : Type*} [Semiring A] [AddCommGroup M] [TopologicalSpace M] [Module A M]
  [ContinuousConstSMul A M] [NonarchimedeanAddGroup M]

/-- *The membership criterion in Wedhorn's form*: a family lies in the submodule exactly when,
for every open additive subgroup, only finitely many of its members lie outside. At $`M = A` this
is Example 6.39's defining condition on the coefficients, verbatim.

Deliberately *not* {attr}`@[simp]`: {name}`mem_twoSidedRestrictedSubmodule` is already
{attr}`@[simp]` and rewrites this left-hand side to {lean}`ZeroAtFilter cofinite f`, so tagging this
one too fails the {name (full := Batteries.Linter.simpNF)}`simpNF` linter — simp reaches the
membership unfolding first and this lemma can never fire. As for the one-sided
{name (scope := "TauCeti.RingTheory.Huber.Restricted.PowerSeries")}`TauCeti.Huber.mem_restrictedMvPowerSeriesSubmodule`
the {attr}`@[simp]` stays on the membership lemma.
-/
theorem mem_twoSidedRestrictedSubmodule_iff_finite_notMem {f : ℤ → M} :
    f ∈ twoSidedRestrictedSubmodule A M ↔
      ∀ W : OpenAddSubgroup M, {n | f n ∉ (W : Set M)}.Finite := by
  rw [mem_twoSidedRestrictedSubmodule]
  exact NonarchimedeanAddGroup.zeroAtFilter_cofinite_iff_finite_notMem

end WedhornCriterion

section DegreeSplit

variable (A M : Type*) [Semiring A] [AddCommMonoid M] [TopologicalSpace M] [Module A M]

variable {A M}

variable (A M) [ContinuousAdd M] [ContinuousConstSMul A M]

/-- *The degree decomposition along any set of degrees and its complement.* A two-sided restricted
family is the sum of its part supported in {lean}`s` and its part supported in $`s^c`. The argument
uses nothing about {lean}`s` beyond the two sets being complementary: the witnesses are the two
indicators of $`f`, each restricted by {name}`Filter.ZeroAtFilter.of_eventually_eq_or_eq_zero`, and
they add back to $`f` by {name}`Set.indicator_self_add_compl`. The sign partition of
{forward}`twoSidedRestrictedSubmodule_eq_sup` is the case {lean}`s = {n | 0 ≤ n}`. -/
theorem twoSidedRestrictedSubmodule_eq_sup_compl (s : Set ℤ) :
    twoSidedRestrictedSubmodule A M =
      (twoSidedRestrictedSubmodule A M ⊓
          Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule A M)) ⊔
        (twoSidedRestrictedSubmodule A M ⊓
          Submodule.pi s fun _ ↦ (⊥ : Submodule A M)) := by
  refine le_antisymm (fun f hf ↦ ?_) (sup_le inf_le_left inf_le_left)
  refine Submodule.mem_sup.mpr
    ⟨s.indicator f, ⟨?_, ?_⟩, sᶜ.indicator f, ⟨?_, ?_⟩, ?_⟩
  · exact hf.of_eventually_eq_or_eq_zero (.of_forall fun n ↦ by
      by_cases h : n ∈ s <;> simp [h])
  · intro n hn; simpa [Set.indicator_apply] using fun h ↦ absurd h (by simpa using hn)
  · exact hf.of_eventually_eq_or_eq_zero (.of_forall fun n ↦ by
      by_cases h : n ∈ sᶜ <;> simp [h])
  · intro n hn; simpa [Set.indicator_apply] using fun h ↦ absurd h (by simpa using hn)
  · exact Set.indicator_self_add_compl _ f

/-- *Wedhorn's degree decomposition, Lemma 8.33(i).* A two-sided restricted family is the sum of its
non-negative part and its negative part:
$`A\langle z, z^{-1}\rangle = A\langle z\rangle + z^{-1}A\langle z^{-1}\rangle` at the level of
coefficients. This is {name}`twoSidedRestrictedSubmodule_eq_sup_compl` at the sign partition, which
is where the restrictedness of each summand is established. -/
theorem twoSidedRestrictedSubmodule_eq_sup :
    twoSidedRestrictedSubmodule A M =
      (twoSidedRestrictedSubmodule A M ⊓
          Submodule.pi {n : ℤ | 0 ≤ n}ᶜ fun _ ↦ (⊥ : Submodule A M)) ⊔
        (twoSidedRestrictedSubmodule A M ⊓
          Submodule.pi {n : ℤ | n < 0}ᶜ fun _ ↦ (⊥ : Submodule A M)) := by
  have hcompl : {n : ℤ | n < 0}ᶜ = {n : ℤ | 0 ≤ n} := by ext n; simp
  rw [hcompl]
  exact twoSidedRestrictedSubmodule_eq_sup_compl A M {n : ℤ | 0 ≤ n}

/-- *The degree decomposition along any set of degrees is direct.* A family supported in $`s^c` and
in {lean}`s` at once is zero, so the two summands of
{name}`twoSidedRestrictedSubmodule_eq_sup_compl` meet in {lean}`(⊥ : Submodule A (ℤ → M))`. As with
the decomposition itself, the argument uses nothing about {lean}`s` beyond the two sets being
complementary: the witness is {name}`Submodule.disjoint_pi_compl_bot_of_disjoint` at
{lean}`Disjoint s sᶜ`. The sign partition of {forward}`disjoint_twoSidedRestricted_nonneg_neg` is
the case {lean}`s = {n | 0 ≤ n}`. -/
theorem disjoint_twoSidedRestricted_compl (s : Set ℤ) :
    Disjoint
      (twoSidedRestrictedSubmodule A M ⊓
        Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule A M))
      (twoSidedRestrictedSubmodule A M ⊓
        Submodule.pi s fun _ ↦ (⊥ : Submodule A M)) := by
  have h : Disjoint (Submodule.pi sᶜ fun _ ↦ (⊥ : Submodule A M))
      (Submodule.pi s fun _ ↦ (⊥ : Submodule A M)) := by
    have hs := Submodule.disjoint_pi_compl_bot_of_disjoint (R := A) (M := fun _ : ℤ ↦ M)
      (disjoint_compl_right (a := s))
    rwa [compl_compl] at hs
  exact h.mono inf_le_right inf_le_right

/-- *The decomposition is direct.* A family supported in non-negative degrees and in negative
degrees at once is zero, so the two summands of {name}`twoSidedRestrictedSubmodule_eq_sup` meet in
{lean}`(⊥ : Submodule A (ℤ → M))`. Together they exhibit $`A\langle z, z^{-1}\rangle` as the
internal direct sum of the two half-line pieces. This is {name}`disjoint_twoSidedRestricted_compl`
at the sign partition. -/
theorem disjoint_twoSidedRestricted_nonneg_neg :
    Disjoint
      (twoSidedRestrictedSubmodule A M ⊓
        Submodule.pi {n : ℤ | 0 ≤ n}ᶜ fun _ ↦ (⊥ : Submodule A M))
      (twoSidedRestrictedSubmodule A M ⊓
        Submodule.pi {n : ℤ | n < 0}ᶜ fun _ ↦ (⊥ : Submodule A M)) := by
  have hcompl : {n : ℤ | n < 0}ᶜ = {n : ℤ | 0 ≤ n} := by ext n; simp
  rw [hcompl]
  exact disjoint_twoSidedRestricted_compl A M {n : ℤ | 0 ≤ n}

end DegreeSplit

end TauCeti.Huber
