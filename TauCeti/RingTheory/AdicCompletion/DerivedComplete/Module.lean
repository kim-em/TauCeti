/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.LinearAlgebra.Pi.Telescope
public import TauCeti.RingTheory.AdicCompletion.Principal
import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Exact.Pi
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.Ideal.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Derived completeness of modules

Let $`I` be an ideal of a commutative ring $`R`. For $`f \in R`, the _telescope_ map
$`(x_n) \mapsto (x_n - f \cdot x_{n+1})` on sequences $`\mathbb{N} \to M` is the shift map
{name}`TauCeti.ModuleTower.shift` of the tower $`M \leftarrow f M \leftarrow f \cdots`
({forward}`TauCeti.ModuleTower.shift_smulTower`), so its kernel and cokernel are the $`\lim` and
$`\lim^1` of this tower. A module $`M` is _derived $`I`-complete_ when the telescope map is
bijective for every $`f \in I`, that is, when $`\lim` and $`\lim^1` of every tower
$`M \leftarrow f M \leftarrow f \cdots` with $`f \in I` vanish
({forward}`TauCeti.isDerivedComplete_iff_lim_eq_bot_and_subsingleton_limOne`). Since the derived
limit of this tower is $`\operatorname{RHom}_R(R[1/f], M)`, this is the condition
$`\operatorname{RHom}_R(R[1/f], M) = 0` for all $`f \in I` (Stacks, Tag 091P), stated without
derived categories.

Derived completeness is a homological replacement for classical completeness that behaves well in
exact sequences. Derived complete modules are closed under kernels, cokernels, extensions and
arbitrary products, although not under submodules ($`\mathbb{Z} \subseteq \mathbb{Z}_p`). A
classically $`I`-adically complete module is derived $`I`-complete. Conversely, for a finitely
generated ideal $`I`, a derived complete module is $`I`-adically precomplete, so it is classically
complete exactly when it is $`I`-adically Hausdorff; Bhatt and Scholze give a derived complete
module which is not Hausdorff. Derived completeness is not closed under direct sums: if $`f` is a
non-zero-divisor and not a unit, the free module $`\bigoplus_{\mathbb{N}} R` is not derived
$`f`-complete, although $`R` is when it is $`f`-adically complete.

The telescope map of $`f` is the telescope map of the constant sequence $`f`
({forward}`TauCeti.seqTelescope_const`), and its basic properties are special cases of those of
{name}`TauCeti.seqTelescope`.

The elements $`f` whose telescope map is bijective on $`M` form an ideal: a multiple $`r \cdot f`
and a sum $`f + g` reduce to the invertibility of $`1 - f \cdot W` for endomorphisms $`W` of
$`\mathbb{N} \to M` ({name}`Function.Bijective.seqTelescope_const_mul`,
{name}`Function.Bijective.seqTelescope_const_add`). Hence derived completeness for
{name}`Ideal.span` of $`s` may be tested on the generators in $`s` (Stacks, Tag 091Q).

## Main definitions

* {forward}`TauCeti.telescope` of $`M` and $`f`: the map $`(x_n) \mapsto (x_n - f \cdot x_{n+1})` on
  $`\mathbb{N} \to M`.
* {forward}`TauCeti.IsDerivedComplete` of $`I` and $`M`: $`M` is derived $`I`-complete.

## Main results

* {forward}`TauCeti.isDerivedComplete_iff_lim_eq_bot_and_subsingleton_limOne`: $`M` is derived
  $`I`-complete if and only if every tower $`M \leftarrow f M \leftarrow f \cdots` with $`f \in I`
  has vanishing $`\lim` and $`\lim^1`.
* {forward}`TauCeti.isDerivedComplete_span_iff`,
  {forward}`TauCeti.isDerivedComplete_span_singleton_iff`: $`M` is derived
  $`(s)`-complete, for the ideal {name}`Ideal.span` of $`s`, if and only if the telescope map
  of every $`f \in s` is bijective.
* {forward}`TauCeti.IsDerivedComplete.ker`, {forward}`TauCeti.IsDerivedComplete.quotient_range`,
  {forward}`TauCeti.IsDerivedComplete.range`, {forward}`TauCeti.IsDerivedComplete.of_exact`:
  kernels, cokernels, images and extensions of derived complete modules are derived complete;
  {forward}`TauCeti.IsDerivedComplete.span_singleton`: so are cyclic submodules when $`R` is.
* {forward}`TauCeti.IsDerivedComplete.pi`: products of derived complete modules are derived
  complete.
* {forward}`TauCeti.telescope_injective_of_isHausdorff`: injectivity of
  {forward}`TauCeti.telescope` of $`M` and $`f` on an $`(f)`-adically Hausdorff module.
* {forward}`TauCeti.mem_range_of_telescope_approx`,
  {forward}`TauCeti.IsDerivedComplete.mem_range_of_approx`: cross-ring successive approximation via
  the telescope map.
* {forward}`TauCeti.IsDerivedComplete.of_isAdicComplete`: an $`I`-adically complete module is
  derived $`I`-complete.
* {forward}`TauCeti.IsDerivedComplete.subset_range_of_subset_range_add_smul`: successive
  approximation. For $`u : M \to N` between derived $`I`-complete modules and $`f \in I`, a set $`S`
  with $`S \subseteq \operatorname{range}(u) + f \cdot S` lies in the range of $`u`.
* {forward}`TauCeti.IsDerivedComplete.surjective_of_le_range_sup_smul`: derived Nakayama
  surjectivity — a linear map between derived $`I`-complete modules that is surjective modulo
  $`f \cdot N` ($`f \in I`) is surjective.
* {forward}`TauCeti.IsDerivedComplete.eq_bot_of_le_pointwise_smul`: Nakayama's lemma, a submodule
  $`K` of a derived $`I`-complete module with $`K \le f \cdot K` for some $`f \in I` is zero.
* {forward}`TauCeti.IsDerivedComplete.subsingleton_of_smul_top_eq_top`: a derived $`I`-complete
  module with $`I \cdot M = M` is zero when $`I` is finitely generated.
* {forward}`TauCeti.IsDerivedComplete.isLeftRegular_of_quotient`: if $`I` is flat and finitely
  generated and $`R` is derived $`I`-complete, regularity modulo $`I` lifts to $`R`.
* {forward}`TauCeti.IsDerivedComplete.finite_of_le_span_sup_smul`: derived Nakayama finiteness
  lifting — if $`R` and $`M` are derived $`I`-complete, $`f \in I`, and $`M` is generated modulo
  $`f \cdot M` by a finite set $`s`, then $`M` is finitely generated over $`R`.
* {forward}`TauCeti.IsDerivedComplete.finite_of_finite_quotient_smul`: derived Nakayama finiteness
  lifting from the quotient — if $`R` and $`M` are derived $`I`-complete, $`f \in I`, and
  $`M / f \cdot M` is finitely generated over $`R`, then $`M` is finitely generated over $`R`.
* {forward}`TauCeti.IsDerivedComplete.of_comp_eq_smul`: derived completeness passes along maps
  $`a : M \to N`, $`b : N \to M` with $`a \circ b = c` whenever every element of $`I` has a power
  divisible by $`c`; in particular to retracts.
* {forward}`TauCeti.IsDerivedComplete.isPrecomplete`: for a finitely generated ideal, a derived
  complete module is $`I`-adically precomplete.
* {forward}`TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff`: for a finitely generated
  ideal, a module is $`I`-adically complete if and only if it is derived complete and $`I`-adically
  Hausdorff.
* {forward}`TauCeti.not_isDerivedComplete_finsupp`: $`\bigoplus_{\mathbb{N}} R` is not derived
  $`f`-complete when $`f` is a non-zero-divisor and not a unit.

## References

* ShortProof, grh/src/Lib/PadicComparison/Completion.lean in
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207`, Apache
  2.0, Copyright 2026 Anthropic, PBC. The statements and proof plans of successive approximation,
  Nakayama and scalar retracts follow the source's derived completeness predicate's successive
  approximation lemma, Nakayama lemma for divisible elements and retract lemma. The cross-ring
  telescope successive approximation
  ({forward (full := TauCeti.mem_range_of_telescope_approx)}`mem_range_of_telescope_approx`,
  {forward (full := TauCeti.IsDerivedComplete.mem_range_of_approx)}`IsDerivedComplete.mem_range_of_approx`)
  is adapted and generalized from src/Lib/General/Algebra/AdicCompletion.lean (the source's
  successive approximation lemma) at the same commit.
  {forward (full := TauCeti.IsDerivedComplete.finite_of_le_span_sup_smul)}`IsDerivedComplete.finite_of_le_span_sup_smul`
  is adapted and generalized from the successive approximation argument in the source's finiteness
  lemma for ℓ-adic cohomology coefficients
  ([src/Lib/Cohomology/Etale/EllAdicCohomology.lean][EllAdicCohomology]) at the same commit.
* src/Lib/PadicComparison/Completion.lean (the source's conversion lemma to TauCeti's derived
  completeness and its conversion lemma back from TauCeti's derived completeness) in
  {url}`https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5`,
  Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
  {url}`https://github.com/lsernau/grh-lean`.
  {forward}`TauCeti.isDerivedComplete_span_singleton_iff` follows these two lemmas.
* B. Bhatt and P. Scholze, _The pro-étale topology for schemes_, Astérisque 369 (2015),
  Section 3.4, Definition 3.4.1, Proposition 3.4.2, Remark 3.4.3 and Lemma 3.4.14.
* [Stacks Project, Section 15.93, Tag 091N](https://stacks.math.columbia.edu/tag/091N), in
  particular Lemma 15.93.1 (Tag 091P) for the telescope description and Lemma 15.93.2
  (Tag 091Q) for testing on generators.

[EllAdicCohomology]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Cohomology/Etale/EllAdicCohomology.lean
-/

public section

open Finset Function
open scoped Pointwise

namespace TauCeti

variable {R : Type*} [CommRing R] {I J : Ideal R}
  {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

section Telescope

variable (M) in
/-- The telescope map $`(x_n) \mapsto (x_n - f \cdot x_{n+1})` on sequences in {lean}`M`. It is the
shift map of the tower $`M \leftarrow f M \leftarrow f \cdots`
({forward}`TauCeti.ModuleTower.shift_smulTower`), so its kernel and cokernel are the $`\lim` and
$`\lim^1` of this tower. -/
def telescope (f : R) : (ℕ → M) →ₗ[R] (ℕ → M) :=
  LinearMap.id - f • LinearMap.funLeft R M Nat.succ

/-- The {lean}`n`-th term of the telescope of {lean}`x` is $`x_n - f \cdot x_{n+1}`. -/
@[simp]
theorem telescope_apply (f : R) (x : ℕ → M) (n : ℕ) :
    telescope M f x n = x n - f • x (n + 1) :=
  (rfl)

/-- The telescope map of {lean}`f` is the telescope map of the constant sequence {lean}`f`. -/
theorem seqTelescope_const (f : R) : seqTelescope M (fun _ ↦ f) = telescope M f := by
  ext x k
  simp

/-- The telescope map of $`0` is the identity. -/
@[simp]
theorem telescope_zero : telescope M (0 : R) = LinearMap.id := by
  ext x n
  simp

/-- The telescope map commutes with a linear map applied termwise. -/
theorem compLeft_comp_telescope (f : R) (g : M →ₗ[R] N) :
    g.compLeft ℕ ∘ₗ telescope M f = telescope N f ∘ₗ g.compLeft ℕ := by
  simpa only [seqTelescope_const] using compLeft_comp_seqTelescope (fun _ ↦ f) g

/-- Applying a linear map termwise commutes with each term of the telescope map. -/
theorem telescope_apply_compLeft (f : R) (g : M →ₗ[R] N) (x : ℕ → M) (n : ℕ) :
    telescope N f (fun k ↦ g (x k)) n = g (telescope M f x n) := by
  simpa only [LinearMap.comp_apply, telescope_apply, LinearMap.compLeft_apply,
    Function.comp_apply] using
    (congrFun (DFunLike.congr_fun (compLeft_comp_telescope f g) x) n).symm

/-- The inverse of the telescope map commutes with postcomposition by a linear map. -/
theorem telescope_symm_compLeft {f : R} (hM : Function.Bijective (telescope M f))
    (hN : Function.Bijective (telescope N f)) (u : M →ₗ[R] N) (s : ℕ → M) :
    (LinearEquiv.ofBijective (telescope N f) hN).symm (fun j ↦ u (s j)) =
      fun j ↦ u ((LinearEquiv.ofBijective (telescope M f) hM).symm s j) := by
  apply (LinearEquiv.ofBijective (telescope N f) hN).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  -- `change` unfolds the application of `LinearEquiv.ofBijective (telescope N f)` to the
  -- telescope map itself; no rewrite lemma states this definitional equality.
  change u (s j) = telescope N f
    (fun j ↦ u ((LinearEquiv.ofBijective (telescope M f) hM).symm s j)) j
  rw [telescope_apply_compLeft]
  congr 1
  exact (congrFun ((LinearEquiv.ofBijective (telescope M f) hM).apply_symm_apply s) j).symm

/-- The telescope map of {lean}`f` is bijective on {lean}`M` if and only if it is bijective on a
module linearly equivalent to {lean}`M`. -/
theorem bijective_telescope_iff_of_linearEquiv (e : M ≃ₗ[R] N) (f : R) :
    Bijective (telescope M f) ↔ Bijective (telescope N f) := by
  simpa only [seqTelescope_const] using bijective_seqTelescope_iff_of_linearEquiv e fun _ ↦ f

/-- A sequence {lean}`z` with $`z_k - f \cdot z_{k+1} = c_k` is determined by its later terms
through the partial sums $`z_k = \sum_{j < n} f^j \cdot c_{k+j} + f^n \cdot z_{k+n}`. -/
theorem eq_sum_range_add_pow_smul_of_telescope_eq {f : R} {z c : ℕ → M}
    (h : telescope M f z = c) (k n : ℕ) :
    z k = ∑ j ∈ range n, f ^ j • c (k + j) + f ^ n • z (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : z (k + n) = c (k + n) + f • z (k + n + 1) := by
      rw [← h, telescope_apply, sub_add_cancel]
    rw [ih, hn, smul_add, smul_smul, ← pow_succ, sum_range_succ, add_assoc, add_assoc]

/-- The telescope map sends the partial sums $`\sum_{j < n} f^j \cdot y_{k+j}` to
$`y_k - f^n \cdot y_{k+n}`. -/
theorem telescope_sum_range_pow_smul (f : R) (y : ℕ → M) (n : ℕ) :
    telescope M f (fun k ↦ ∑ j ∈ range n, f ^ j • y (k + j)) = fun k ↦ y k - f ^ n • y (k + n) := by
  induction n with
  | zero => ext k; simp
  | succ n ih =>
    ext k
    have hk := congrFun ih k
    simp only [telescope_apply] at hk ⊢
    rw [sum_range_succ, sum_range_succ, smul_add, smul_smul f (f ^ n), ← pow_succ',
      show k + 1 + n = k + (n + 1) by omega]
    calc
      _ = (∑ j ∈ range n, f ^ j • y (k + j) -
          f • ∑ j ∈ range n, f ^ j • y (k + 1 + j)) +
          f ^ n • y (k + n) - f ^ (n + 1) • y (k + (n + 1)) := by abel
      _ = _ := by rw [hk]; abel

/-- The telescope map of {lean}`f` is the shift map of the tower
$`M \leftarrow f M \leftarrow f \cdots`. -/
theorem ModuleTower.shift_smulTower (f : R) :
    (ModuleTower.smulTower M f).shift = telescope M f := by
  ext x n
  rw [ModuleTower.shift_apply, ModuleTower.smulTower_transition]
  -- `x` is a sequence in the carrier of `ModuleCat.of R M`, which is `M` by definition; the
  -- `LinearMap.smul_apply` and `telescope_apply` rewrites do not fire across this identification
  rfl

/-- On an $`(f)`-adically Hausdorff module, {lean}`telescope M f` is injective. -/
theorem telescope_injective_of_isHausdorff {f : R} [IsHausdorff (Ideal.span {f}) M] :
    Function.Injective (telescope M f) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ funext fun k ↦ ?_
  refine IsHausdorff.haus ‹_› (z k) fun n ↦ ?_
  rw [eq_sum_range_add_pow_smul_of_telescope_eq hz k n]
  simpa [SModEq.sub_mem] using
    Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self f) n)
      (trivial : z (k + n) ∈ (⊤ : Submodule R M))

/-- *Successive approximation via the telescope map.* If {lean}`φ : M →+ M'` intertwines $`f : R`
with $`f' : S`, {lean}`telescope M f` is surjective, {lean}`telescope M' f'` is injective, and every
{lean}`g x` has the form $`\varphi m + f' \cdot g y`, then {lean}`g x ∈ Set.range φ`. -/
theorem mem_range_of_telescope_approx {S M' X : Type*} [CommRing S] [AddCommGroup M']
    [Module S M'] {f : R} {f' : S}
    (hM : Function.Surjective (telescope M f)) (hM' : Function.Injective (telescope M' f'))
    (φ : M →+ M') (hφ : ∀ m : M, φ (f • m) = f' • φ m) (g : X → M')
    (h : ∀ x : X, ∃ (m : M) (y : X), g x = φ m + f' • g y) (x : X) :
    g x ∈ Set.range φ := by
  choose m next hstep using h
  obtain ⟨u, hu⟩ := hM fun j ↦ m (next^[j] x)
  have htel : telescope M' f' (φ ∘ u) = telescope M' f' fun j ↦ g (next^[j] x) := by
    ext j
    have huj : u j - f • u (j + 1) = m (next^[j] x) := by simpa using congrFun hu j
    simpa [hφ, Function.iterate_succ_apply', hstep (next^[j] x)] using congrArg φ huj
  exact ⟨u 0, by simpa using congrFun (hM' htel) 0⟩

end Telescope

variable (I M) in
/-- A module {lean}`M` is _derived {lean}`I`-complete_ when for every $`f \in I` the telescope map
$`(x_n) \mapsto (x_n - f \cdot x_{n+1})` on $`\mathbb{N} \to M` is bijective, that is, when the
tower $`M \leftarrow f M \leftarrow f \cdots` has vanishing $`\lim` and $`\lim^1`. By Stacks, Tag
091P, this says that $`\operatorname{RHom}_R(R[1/f], M) = 0` for every $`f \in I`. -/
def IsDerivedComplete : Prop :=
  ∀ f ∈ I, Bijective (telescope M f)

/-- The defining property of derived completeness. -/
theorem isDerivedComplete_iff :
    IsDerivedComplete I M ↔ ∀ f ∈ I, Bijective (telescope M f) :=
  Iff.rfl

/-- A module {lean}`M` is derived {lean}`(Ideal.span s)`-complete if and only if the telescope map
$`(x_n) \mapsto (x_n - f \cdot x_{n+1})` is bijective on {lean}`M` for every $`f \in s`. -/
theorem isDerivedComplete_span_iff {s : Set R} :
    IsDerivedComplete (Ideal.span s) M ↔ ∀ f ∈ s, Bijective (telescope M f) := by
  simp only [isDerivedComplete_iff, ← seqTelescope_const]
  refine ⟨fun h f hf ↦ h f (Ideal.subset_span hf), fun h f hf ↦ ?_⟩
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => simpa [seqTelescope_const] using bijective_id
  | add f g _ _ hf hg => exact hf.seqTelescope_const_add hg
  | smul r f _ hf => exact hf.seqTelescope_const_mul r

/-- A module {lean}`M` is derived $`(f)`-complete if and only if the telescope map
$`(x_n) \mapsto (x_n - f \cdot x_{n+1})` is bijective on {lean}`M`. -/
theorem isDerivedComplete_span_singleton_iff {f : R} :
    IsDerivedComplete (Ideal.span {f}) M ↔ Bijective (telescope M f) := by
  simp [isDerivedComplete_span_iff]

/-- A module {lean}`M` is derived {lean}`I`-complete exactly when for every $`f \in I` the tower
$`M \leftarrow f M \leftarrow f \cdots` has vanishing $`\lim` and $`\lim^1`. -/
theorem isDerivedComplete_iff_lim_eq_bot_and_subsingleton_limOne :
    IsDerivedComplete I M ↔ ∀ f ∈ I, (ModuleTower.smulTower M f).lim = ⊥ ∧
      Subsingleton (ModuleTower.smulTower M f).limOne := by
  refine forall₂_congr fun f _ ↦ ?_
  rw [ModuleTower.lim_eq_ker, LinearMap.ker_eq_bot, ModuleTower.subsingleton_limOne_iff,
    ModuleTower.shift_smulTower]
  rfl

namespace IsDerivedComplete

/-- For $`f \in I`, the telescope map of {lean}`f` on a derived {lean}`I`-complete module is
bijective. -/
theorem bijective (h : IsDerivedComplete I M) {f : R} (hf : f ∈ I) :
    Bijective (telescope M f) :=
  h f hf

/-- Derived completeness for an ideal implies derived completeness for every smaller ideal. -/
theorem of_le (h : IsDerivedComplete I M) (hJ : J ≤ I) : IsDerivedComplete J M :=
  fun f hf ↦ h f (hJ hf)

/-- Derived completeness is invariant under linear isomorphisms. -/
theorem of_linearEquiv (h : IsDerivedComplete I M) (e : M ≃ₗ[R] N) : IsDerivedComplete I N :=
  fun f hf ↦ (bijective_telescope_iff_of_linearEquiv e f).1 (h.bijective hf)

/-- Derived completeness of an {lean}`S`-module $`M` for {lean}`I.map (algebraMap W S)` implies
derived completeness for {lean}`I` as a {lean}`W`-module. -/
theorem of_map {W S M' : Type*} [CommRing W] [CommRing S] [Algebra W S]
    [AddCommGroup M'] [Module W M'] [Module S M'] [IsScalarTower W S M'] {I : Ideal W}
    (h : IsDerivedComplete (I.map (algebraMap W S)) M') :
    IsDerivedComplete I M' := by
  rw [isDerivedComplete_iff]
  intro f hf
  have hmem : algebraMap W S f ∈ I.map (algebraMap W S) := Ideal.mem_map_of_mem _ hf
  have htel : (telescope M' f : (ℕ → M') → (ℕ → M')) =
      (telescope M' (algebraMap W S f) : (ℕ → M') → (ℕ → M')) := by
    ext x n
    simp only [telescope_apply, algebraMap_smul]
  exact htel.symm ▸ h.bijective hmem

/-- Kernels of maps between derived complete modules are derived complete. -/
theorem ker (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N) (g : M →ₗ[R] N) :
    IsDerivedComplete I (LinearMap.ker g) := fun f hf ↦
  LinearMap.bijective_of_bijective_of_injective_of_left_exact
    ((LinearMap.ker g).subtype.compLeft ℕ) (g.compLeft ℕ)
    ((LinearMap.ker g).subtype.compLeft ℕ) (g.compLeft ℕ)
    (telescope _ f) (telescope M f) (telescope N f)
    (compLeft_comp_telescope f _) (compLeft_comp_telescope f g)
    (Exact.piMap fun _ ↦ LinearMap.exact_subtype_ker_map g)
    (Exact.piMap fun _ ↦ LinearMap.exact_subtype_ker_map g)
    (hM.bijective hf) (hN.bijective hf).1
    (Subtype.val_injective.comp_left) (Subtype.val_injective.comp_left)

/-- Cokernels of maps between derived complete modules are derived complete. -/
theorem quotient_range (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N)
    (g : M →ₗ[R] N) : IsDerivedComplete I (N ⧸ LinearMap.range g) := fun f hf ↦
  have hex : Exact (g.compLeft ℕ) ((LinearMap.range g).mkQ.compLeft ℕ) :=
    Exact.piMap (Z := fun _ : ℕ ↦ N ⧸ LinearMap.range g) fun _ ↦
      LinearMap.exact_map_mkQ_range g
  LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (g.compLeft ℕ) ((LinearMap.range g).mkQ.compLeft ℕ)
    (g.compLeft ℕ) ((LinearMap.range g).mkQ.compLeft ℕ)
    (telescope M f) (telescope N f) (telescope _ f)
    (compLeft_comp_telescope f g) (compLeft_comp_telescope f _) hex hex
    (hM.bijective hf).2 (hN.bijective hf)
    (Submodule.mkQ_surjective _).comp_left (Submodule.mkQ_surjective _).comp_left

/-- Images of maps between derived complete modules are derived complete. -/
protected theorem range (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N) (g : M →ₗ[R] N) :
    IsDerivedComplete I (LinearMap.range g) := by
  -- The range of `g` is the cokernel `M ⧸ ker g` of the inclusion of the derived complete kernel.
  have h := (hM.ker hN g).quotient_range hM (LinearMap.ker g).subtype
  rw [Submodule.range_subtype] at h
  exact h.of_linearEquiv g.quotKerEquivRange

/-- If {lean}`R` and {lean}`M` are derived complete, then so is the submodule of {lean}`M` spanned
by any $`x : M`. -/
theorem span_singleton (hR : IsDerivedComplete I R) (hM : IsDerivedComplete I M) (x : M) :
    IsDerivedComplete I (Submodule.span R {x}) :=
  (hR.range hM (LinearMap.toSpanSingleton R M x)).of_linearEquiv
    (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton x))

/-- Extensions of derived complete modules are derived complete: in a short exact sequence
$`0 \to M_1 \to M \to M_2 \to 0`, if {lean}`M₁` and {lean}`M₂` are derived complete then so is
{lean}`M`. -/
theorem of_exact {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] {g : M₁ →ₗ[R] M} {g' : M →ₗ[R] M₂} (hg : Injective g) (hgg' : Exact g g')
    (hg' : Surjective g') (h₁ : IsDerivedComplete I M₁) (h₂ : IsDerivedComplete I M₂) :
    IsDerivedComplete I M := by
  intro f hf
  -- The five lemma, for the rows `0 → (ℕ → M₁) → (ℕ → M) → (ℕ → M₂) → 0`.
  have hex : Exact (g.compLeft ℕ) (g'.compLeft ℕ) := Exact.piMap fun _ ↦ hgg'
  have hex₀ := (LinearMap.exact_zero_iff_injective Unit (g.compLeft ℕ)).mpr hg.comp_left
  have hex₁ := (LinearMap.exact_zero_iff_surjective Unit (g'.compLeft ℕ)).mpr hg'.comp_left
  exact ⟨LinearMap.injective_of_surjective_of_injective_of_injective _ (g.compLeft ℕ)
      (g'.compLeft ℕ) _ (g.compLeft ℕ) (g'.compLeft ℕ) 0 (telescope M₁ f) (telescope M f)
      (telescope M₂ f) (by ext; simp) (compLeft_comp_telescope f g) (compLeft_comp_telescope f g')
      hex₀ hex hex₀ (surjective_to_subsingleton _) (h₁.bijective hf).1 (h₂.bijective hf).1,
    LinearMap.surjective_of_surjective_of_surjective_of_injective (g.compLeft ℕ)
      (g'.compLeft ℕ) _ (g.compLeft ℕ) (g'.compLeft ℕ) _ (telescope M₁ f) (telescope M f)
      (telescope M₂ f) 0 (compLeft_comp_telescope f g) (compLeft_comp_telescope f g')
      (by ext) hex₁ hex hex₁ (h₁.bijective hf).2 (h₂.bijective hf).2
      (fun _ _ _ ↦ Subsingleton.elim _ _)⟩

/-- Products of derived complete modules are derived complete. -/
theorem pi {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, IsDerivedComplete I (M i)) : IsDerivedComplete I (∀ i, M i) :=
  fun f hf ↦ by
    rw [← seqTelescope_const]
    exact bijective_seqTelescope_pi fun i ↦ by
      rw [seqTelescope_const]
      exact (h i).bijective hf

/-- In a derived {lean}`I`-complete module, every series $`\sum f^j \cdot c_j` with $`f \in I` has a
sum $`L` whose remainder after $`n` terms lies in $`(f)^n M`. -/
theorem exists_smodEq_sum_range (h : IsDerivedComplete I M) {f : R} (hf : f ∈ I) (c : ℕ → M) :
    ∃ L : M, ∀ n,
      (∑ j ∈ range n, f ^ j • c j) ≡ L [SMOD (Ideal.span {f} ^ n • ⊤ : Submodule R M)] := by
  obtain ⟨z, hz⟩ := (h.bijective hf).2 c
  refine ⟨z 0, fun n ↦ ?_⟩
  rw [eq_sum_range_add_pow_smul_of_telescope_eq hz 0 n]
  simp only [zero_add]
  rw [SModEq.sub_mem, sub_add_cancel_left]
  exact Submodule.neg_mem _ (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self f) n) trivial)

/-- An {lean}`I`-adically complete module is derived {lean}`I`-complete. -/
theorem of_isAdicComplete [IsAdicComplete I M] : IsDerivedComplete I M := by
  intro f hf
  have : IsHausdorff (Ideal.span {f}) M := IsHausdorff.of_le (I.span_singleton_le_iff_mem.2 hf)
  refine ⟨telescope_injective_of_isHausdorff, fun c ↦ ?_⟩
  -- Sum the tails `∑ⱼ fʲ • cₖ₊ⱼ` and compare `Lₖ` with `cₖ + f • Lₖ₊₁` modulo every `(f)ⁿ`.
  choose L hL using fun k ↦ IsAdicComplete.exists_smodEq_sum_range hf fun j ↦ c (k + j)
  refine ⟨L, funext fun k ↦ (IsHausdorff.eq_iff_smodEq (I := Ideal.span {f})).2 fun n ↦ ?_⟩
  have h₁ := (hL k (n + 1)).mono
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ))
  have h₂ := (hL (k + 1) n).smul f
  rw [sum_range_succ'] at h₁
  have hsum : ∑ j ∈ range n, f ^ (j + 1) • c (k + (j + 1)) =
      f • ∑ j ∈ range n, f ^ j • c (k + 1 + j) := by
    simp only [smul_sum, smul_smul, pow_succ', add_assoc, add_comm 1]
  rw [hsum, pow_zero, one_smul, add_zero] at h₁
  rw [telescope_apply]
  have h := h₁.symm.sub h₂.symm
  rwa [add_sub_cancel_left] at h

/-- A module annihilated by a power of {lean}`I` is derived {lean}`I`-complete. -/
theorem of_pow_smul_eq_bot {k : ℕ} (hk : I ^ k • (⊤ : Submodule R M) = ⊥) :
    IsDerivedComplete I M :=
  have := isAdicComplete_of_pow_smul_eq_bot hk
  of_isAdicComplete

/-- Successive approximation from a derived {lean}`I`-complete source ($`f \in I`) to an
$`(f')`-adically Hausdorff target over a possibly different ring {lean}`S`. -/
theorem mem_range_of_approx {S M' X : Type*} [CommRing S] [AddCommGroup M'] [Module S M']
    {f : R} {f' : S} (hM : IsDerivedComplete I M) (hf : f ∈ I)
    [IsHausdorff (Ideal.span {f'}) M'] (φ : M →+ M') (hφ : ∀ m : M, φ (f • m) = f' • φ m)
    (g : X → M') (h : ∀ x : X, ∃ (m : M) (y : X), g x = φ m + f' • g y) (x : X) :
    g x ∈ Set.range φ :=
  mem_range_of_telescope_approx (hM.bijective hf).surjective telescope_injective_of_isHausdorff
    φ hφ g h x

/-- *Successive approximation.* Let $`u : M \to N` be a linear map between derived
{lean}`I`-complete modules and $`f \in I`. If every point of a set $`S \subseteq N` is the sum of a
point of the range of {lean}`u` and of {lean}`f` times a point of {lean}`S`, then {lean}`S` lies in
the range of {lean}`u`. -/
theorem subset_range_of_subset_range_add_smul (hM : IsDerivedComplete I M)
    (hN : IsDerivedComplete I N) {f : R} (hf : f ∈ I) (u : M →ₗ[R] N) {S : Set N}
    (hS : S ⊆ (LinearMap.range u : Set N) + f • S) : S ⊆ LinearMap.range u := by
  intro x hx
  have key (y : S) : ∃ e : M, ∃ y' : S, (y : N) = u e + f • (y' : N) := by
    obtain ⟨_, ⟨e, rfl⟩, _, ⟨y', hy', rfl⟩, h⟩ := hS y.property
    exact ⟨e, ⟨y', hy'⟩, h.symm⟩
  exact mem_range_of_telescope_approx (hM.bijective hf).2 (hN.bijective hf).1
    u.toAddMonoidHom (map_smul u f) Subtype.val key ⟨x, hx⟩

/-- *Derived Nakayama surjectivity.* If {lean}`u : M →ₗ[R] N` is a linear map between derived
{lean}`I`-complete modules, $`f \in I`, and {lean}`u` is surjective modulo $`f \cdot N`
({lean}`⊤ ≤ LinearMap.range u ⊔ f • ⊤`), then {lean}`u` is surjective. -/
theorem surjective_of_le_range_sup_smul (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N)
    {f : R} (hf : f ∈ I) (u : M →ₗ[R] N)
    (h : (⊤ : Submodule R N) ≤ LinearMap.range u ⊔ f • (⊤ : Submodule R N)) :
    Function.Surjective u := fun x ↦
  LinearMap.mem_range.mp <|
    hM.subset_range_of_subset_range_add_smul hN hf u (S := Set.univ) (by
      simpa only [Submodule.top_coe, Submodule.coe_sup, Submodule.coe_pointwise_smul]
        using SetLike.coe_subset_coe.mpr h) (Set.mem_univ x)

/-- *Nakayama's lemma for derived complete modules.* A submodule {lean}`K` of a derived
{lean}`I`-complete module with $`K \le f \cdot K` for some $`f \in I` is zero. No finiteness of
{lean}`K` is needed. -/
theorem eq_bot_of_le_pointwise_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    {K : Submodule R M} (hK : K ≤ f • K) : K = ⊥ := by
  have h := hM.subset_range_of_subset_range_add_smul hM hf (0 : M →ₗ[R] M) (S := K) fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x f K).1 (hK hx)
    exact ⟨0, (LinearMap.range _).zero_mem, f • y, Set.smul_mem_smul_set hy, zero_add _⟩
  rw [LinearMap.range_zero] at h
  exact (Submodule.eq_bot_iff K).2 fun x hx ↦ h hx

/-- An {lean}`R`-linear map into a derived {lean}`I`-complete module annihilates every
{lean}`f`-divisible submodule ($`f \in I`). -/
theorem map_eq_bot_of_le_pointwise_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    {E : Type*} [AddCommGroup E] [Module R E] (ω : E →ₗ[R] M)
    {K : Submodule R E} (hK : K ≤ f • K) : K.map ω = ⊥ := by
  refine hM.eq_bot_of_le_pointwise_smul hf ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x f K).mp (hK hx)
  exact (Submodule.mem_smul_pointwise_iff_exists _ f _).mpr
    ⟨ω y, ⟨y, hy, rfl⟩, (map_smul ω f y).symm⟩

/-- Elementwise form of {name}`TauCeti.IsDerivedComplete.map_eq_bot_of_le_pointwise_smul`: an
{lean}`R`-linear map into a derived {lean}`I`-complete module vanishes on every element of an
{lean}`f`-divisible submodule. -/
theorem apply_eq_zero_of_le_pointwise_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    {E : Type*} [AddCommGroup E] [Module R E] (ω : E →ₗ[R] M)
    {K : Submodule R E} (hK : K ≤ f • K) {x : E} (hx : x ∈ K) : ω x = 0 :=
  (Submodule.eq_bot_iff _).mp (hM.map_eq_bot_of_le_pointwise_smul hf ω hK) _
    (Submodule.mem_map_of_mem hx)

/-- *Derived Nakayama for a finitely generated ideal.* If {lean}`M` is derived {lean}`I`-complete
and $`I \cdot M = M`, then {lean}`M` is zero (cf. Stacks, Tag 0G1U). -/
theorem subsingleton_of_smul_top_eq_top (hM : IsDerivedComplete I M) (hI : I.FG)
    (h : I • (⊤ : Submodule R M) = ⊤) : Subsingleton M := by
  classical
  obtain ⟨s, rfl⟩ := hI
  have ht := h.ge
  clear h
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Ideal.span_empty, Submodule.bot_smul] at ht
    have hz (x : M) : x = 0 := (Submodule.mem_bot (R := R)).mp (ht Submodule.mem_top)
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  | insert f t _ ih =>
    have hf : f ∈ Ideal.span (↑(insert f t) : Set R) := Ideal.subset_span (by simp)
    -- The range of the sum map is the span of the remaining generators acting on the module.
    let g : (↥(t : Set R) → M) →ₗ[R] M :=
      (Finsupp.lsum (S := R) fun i : (t : Set R) ↦ i.val • (LinearMap.id : M →ₗ[R] M)).comp
        (Finsupp.linearEquivFunOnFinite R M (t : Set R)).symm.toLinearMap
    have hg : LinearMap.range g = Ideal.span (t : Set R) • (⊤ : Submodule R M) := by
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.span_smul_eq]
      exact (Submodule.smul_top_eq_range_lsum (t : Set R)).symm
    have ht : (⊤ : Submodule R M) ≤ LinearMap.range g ⊔ f • (⊤ : Submodule R M) := by
      simpa only [Finset.coe_insert, Ideal.span_insert, Submodule.sup_smul,
        Submodule.ideal_span_singleton_smul, ← hg, sup_comm] using ht
    apply ih (hM.of_le (Ideal.span_mono (by simp)))
    rw [← hg, top_le_iff, LinearMap.range_eq_top]
    exact (IsDerivedComplete.pi fun _ ↦ hM).surjective_of_le_range_sup_smul hM hf g ht

/-- *Derived Nakayama finiteness lifting.* If {lean}`R` and {lean}`M` are derived
{lean}`I`-complete, $`f \in I`, and {lean}`M` is generated modulo $`f \cdot M` by a finite set
{lean}`s`, then {lean}`M` is a finitely generated {lean}`R`-module. -/
theorem finite_of_le_span_sup_smul (hR : IsDerivedComplete I R) (hM : IsDerivedComplete I M)
    {f : R} (hf : f ∈ I) {s : Set M} (hs : s.Finite)
    (h : (⊤ : Submodule R M) ≤ Submodule.span R s ⊔ f • (⊤ : Submodule R M)) :
    Module.Finite R M := by
  have : Finite s := hs.to_subtype
  let _ : Fintype s := Fintype.ofFinite s
  let u : (s → R) →ₗ[R] M := (Pi.basisFun R s).constr R Subtype.val
  have hu : LinearMap.range u = Submodule.span R s := by
    rw [Module.Basis.constr_range, Subtype.range_coe]
  rw [← hu] at h
  exact Module.Finite.of_surjective u
    ((IsDerivedComplete.pi fun _ ↦ hR).surjective_of_le_range_sup_smul hM hf u h)

/-- *Derived Nakayama finiteness lifting from the quotient modulo {lean}`f`.* If {lean}`R` and
{lean}`M` are derived {lean}`I`-complete, $`f \in I`, and $`M / f \cdot M` is a finitely generated
{lean}`R`-module, then {lean}`M` is a finitely generated {lean}`R`-module. -/
theorem finite_of_finite_quotient_smul (hR : IsDerivedComplete I R) (hM : IsDerivedComplete I M)
    {f : R} (hf : f ∈ I) (h : Module.Finite R (M ⧸ f • (⊤ : Submodule R M))) :
    Module.Finite R M := by
  obtain ⟨s, hs⟩ := h.fg_top
  let t : Set M := Quotient.out '' (s : Set (M ⧸ f • (⊤ : Submodule R M)))
  refine hR.finite_of_le_span_sup_smul hM hf (s.finite_toSet.image Quotient.out) ?_
  have hmk : Submodule.mkQ (f • (⊤ : Submodule R M)) '' t = s := by
    ext y
    simp [t]
  rw [top_le_iff, sup_comm, ← Submodule.map_mkQ_eq_top, Submodule.map_span, hmk, hs]

/-- If {lean}`I` is a finitely generated flat ideal and {lean}`R` is derived {lean}`I`-complete, an
element that is regular in $`R / I` is regular in {lean}`R`. -/
theorem isLeftRegular_of_quotient [Module.Flat R I] (hc : IsDerivedComplete I R)
    (hfg : I.FG) {a : R} (h : IsLeftRegular (Ideal.Quotient.mk I a)) : IsLeftRegular a := by
  let K := LinearMap.ker (LinearMap.mulLeft R a)
  have hKI : K ≤ I := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply h.mul_left_eq_zero_iff.mp
    have hx₀ : a * x = 0 := LinearMap.mem_ker.mp hx
    rw [← map_mul, hx₀, map_zero]
  have hIK : I * K = K :=
    (I.inf_ker_mulLeft_eq_mul_of_flat a).symm.trans (inf_eq_right.mpr hKI)
  have htop : I • (⊤ : Submodule R K) = ⊤ := by
    rw [Ideal.smul_top_eq_comap_mul K I, mul_comm K I, hIK]
    exact Submodule.comap_subtype_self K
  have hcK : IsDerivedComplete I K := hc.ker hc _
  have hzero : Subsingleton K := hcK.subsingleton_of_smul_top_eq_top hfg htop
  exact (injective_iff_map_eq_zero (LinearMap.mulLeft R a)).mpr fun x hx ↦
    congrArg Subtype.val (hzero.elim (⟨x, hx⟩ : K) 0)

/-- *Retracts up to a scalar.* Let $`a : M \to N` and $`b : N \to M` be linear maps with
$`a(b(x)) = c \cdot x` for all $`x`, where every element of {lean}`I` has a power divisible by
{lean}`c`. If {lean}`M` is derived {lean}`I`-complete, so is {lean}`N`. For $`c = 1` this says that
a retract of a derived complete module is derived complete; for $`I = (\pi)` and $`c = \pi^m` it
says that derived $`\pi`-completeness passes along maps which are inverse to each other up to
$`\pi^m`. -/
theorem of_comp_eq_smul (hM : IsDerivedComplete I M) (a : M →ₗ[R] N) (b : N →ₗ[R] M) {c : R}
    (hab : ∀ x, a (b x) = c • x) (hI : I ≤ (Ideal.span {c}).radical) : IsDerivedComplete I N := by
  intro f hf
  obtain ⟨n, hn⟩ := hI hf
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun y ↦ ?_⟩
  · -- `b ∘ z` is killed by the telescope map on `M`, so `c • z = 0`, and `z = fⁿ • z(· + n)`.
    have hb : (fun k ↦ b (z k)) = 0 := (map_eq_zero_iff _ (hM.bijective hf).1).1 <| by
      ext k
      rw [telescope_apply_compLeft, hz]
      simp
    funext k
    rw [eq_sum_range_add_pow_smul_of_telescope_eq hz k n, ← hr, mul_smul, ← hab,
      congrFun hb (k + n)]
    simp
  · -- The cokernel is killed by `c`, and every sequence is congruent to `fⁿ` times a sequence.
    have hc (w : ℕ → N) : c • w ∈ LinearMap.range (telescope N f) := by
      obtain ⟨e, he⟩ := (hM.bijective hf).2 fun k ↦ b (w k)
      refine ⟨fun k ↦ a (e k), funext fun k ↦ ?_⟩
      rw [telescope_apply_compLeft, he, Pi.smul_apply, hab]
    obtain ⟨w, hw⟩ := hc fun k ↦ r • y (k + n)
    refine ⟨(fun k ↦ ∑ j ∈ range n, f ^ j • y (k + j)) + w, ?_⟩
    rw [map_add, telescope_sum_range_pow_smul, hw]
    ext k
    simp [← hr, mul_comm r c, mul_smul]

end IsDerivedComplete

/-- Every module is derived complete for the zero ideal. -/
@[simp]
theorem isDerivedComplete_bot : IsDerivedComplete (⊥ : Ideal R) M := by
  intro f hf
  rw [Ideal.mem_bot.1 hf, telescope_zero]
  exact bijective_id

/-- Only the zero module is derived complete for the unit ideal: a constant sequence is killed by
the telescope map of $`1`. -/
@[simp]
theorem isDerivedComplete_top_iff : IsDerivedComplete (⊤ : Ideal R) M ↔ Subsingleton M := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ f _ ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
    fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩⟩
  have := (h.bijective (Submodule.mem_top (x := 1))).1 (a₁ := fun _ ↦ x) (a₂ := fun _ ↦ y)
    (by ext; simp)
  exact congr_fun this 0

/-- For a finitely generated ideal {lean}`I`, a derived {lean}`I`-complete module is
{lean}`I`-adically precomplete: every {lean}`I`-adic Cauchy sequence has a limit. -/
theorem IsDerivedComplete.isPrecomplete (h : IsDerivedComplete I M) (hI : I.FG) :
    IsPrecomplete I M := by
  classical
  obtain ⟨s, hs⟩ := hI
  set v : s → R := Subtype.val
  have hv (i : s) : v i ∈ I := hs ▸ Ideal.subset_span i.property
  -- Some power `I ^ b k` lies in the ideal generated by the `k`-th powers of the generators.
  have hpow (k : ℕ) : ∃ b, I ^ b ≤ Ideal.span (Set.range fun i ↦ v i ^ k) := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ ⟨s, hs⟩
    rw [← hs, Ideal.span_le]
    exact fun g hg ↦ ⟨k, Ideal.subset_span ⟨⟨g, hg⟩, rfl⟩⟩
  choose b hb using hpow
  -- A monotone reindexing `a` with `I ^ a k ≤ span {vᵢᵏ}` and `k ≤ a k`.
  let a (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), (b k + 1)
  have ha_mono : Monotone a := fun m n hmn ↦
    sum_le_sum_of_subset (range_subset_range.2 (Nat.succ_le_succ hmn))
  have hb_le (n : ℕ) : b n ≤ a n :=
    (Nat.le_succ _).trans (single_le_sum (f := fun k ↦ b k + 1) (fun _ _ ↦ Nat.zero_le _)
      (self_mem_range_succ n))
  have hn_le (n : ℕ) : n ≤ a n := le_of_lt <| by
    simpa using card_nsmul_le_sum (range (n + 1)) (fun k ↦ b k + 1) 1 fun _ _ ↦ Nat.le_add_left _ _
  refine ⟨fun x hx ↦ ?_⟩
  -- Write the successive differences of `x ∘ a` as combinations of `k`-th powers of generators.
  have hd (k : ℕ) : ∃ m : s → M, ∑ i, v i ^ k • m i = x (a (k + 1)) - x (a k) :=
    Submodule.mem_span_range_smul_top_iff_exists_fun.1 <| Submodule.smul_mono_left
      ((Ideal.pow_le_pow_right (hb_le k)).trans (hb k))
      (SModEq.sub_mem.1 (hx (ha_mono k.le_succ)).symm)
  choose m hm using hd
  -- Sum the resulting series separately for each generator.
  choose y hy using fun i ↦ h.exists_smodEq_sum_range (hv i) fun k ↦ m k i
  refine ⟨x (a 0) + ∑ i, y i, fun n ↦ (hx (hn_le n)).trans ?_⟩
  have htel : x (a n) = x (a 0) + ∑ i, ∑ k ∈ range n, v i ^ k • m k i := by
    rw [sum_comm, sum_congr rfl fun k _ ↦ hm k, sum_range_sub (fun k ↦ x (a k)),
      add_sub_cancel]
  rw [htel]
  refine (SModEq.refl _).add (SModEq.sum fun i _ ↦ (hy i n).mono ?_)
  exact Submodule.smul_mono_left (Ideal.pow_right_mono (I.span_singleton_le_iff_mem.2 (hv i)) n)

/-- *Classical and derived completeness.* For a finitely generated ideal {lean}`I`, a module is
{lean}`I`-adically complete if and only if it is derived {lean}`I`-complete and {lean}`I`-adically
Hausdorff. -/
theorem isAdicComplete_iff_isDerivedComplete_and_isHausdorff (hI : I.FG) :
    IsAdicComplete I M ↔ IsDerivedComplete I M ∧ IsHausdorff I M :=
  ⟨fun _ ↦ ⟨.of_isAdicComplete, inferInstance⟩, fun ⟨h, hH⟩ ↦
    { toIsHausdorff := hH, toIsPrecomplete := h.isPrecomplete hI }⟩

/-- Derived completeness is not closed under direct sums: if {lean}`f` is a non-zero-divisor and not
a unit, the free module $`\bigoplus_{\mathbb{N}} R` is not derived {lean}`f`-complete. The sequence
of basis vectors is not a telescope difference, since the series $`\sum_n f^n \cdot e_n` would have
to converge. -/
theorem not_isDerivedComplete_finsupp {f : R} (hf : f ∈ nonZeroDivisors R) (hu : ¬IsUnit f) :
    ¬IsDerivedComplete (Ideal.span {f}) (ℕ →₀ R) := by
  intro h
  obtain ⟨x, hx⟩ := (h.bijective (Ideal.mem_span_singleton_self f)).2
    fun n ↦ Finsupp.single n 1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (x 0).support
  -- The `k`-th coordinate of `x₀ = ∑_{j ≤ k} fʲ • eⱼ + fᵏ⁺¹ • xₖ₊₁` is `fᵏ (1 + f rₖ)`.
  have h₀ := congr($(eq_sum_range_add_pow_smul_of_telescope_eq hx 0 (k + 1)) k)
  rw [Finsupp.notMem_support_iff.1 hk, add_apply, sum_apply,
    sum_eq_single_of_mem k (self_mem_range_succ k) fun j _ hj ↦ by
      simp [hj]] at h₀
  simp only [zero_add, smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h₀
  have h₁ : (1 + f * x (k + 1) k) * f ^ k = 0 := by rw [h₀]; ring
  rw [mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hf k)] at h₁
  exact hu (.of_mul_eq_one (-x (k + 1) k) (by linear_combination -h₁))

end TauCeti
