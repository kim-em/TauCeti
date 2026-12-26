/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.QuotSMulTop

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.PartialSups
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.RingTheory.Ideal.Span.Pair
import TauCeti.RingTheory.Regular.Pair
import scripts.DocRoles

set_option doc.verso true

/-!
# Topological bases of adically complete modules

An *$`I`-adic topological basis* ({forward}`TauCeti.AdicBasis` applied to ι, I and M) of an
$`S`-module $`M` indexed by $`\iota` consists of a family of vectors $`b : \iota \to M` whose finite
$`S`-linear combinations are $`I`-adically dense in $`M`, together with coordinate functionals
$`\operatorname{coord}`, assigning to each index in $`\iota` an $`S`-linear map from $`M` to $`S`
that read off the coefficients of any finite combination. Every $`y : M` is approximated modulo
$`I^n \cdot M` by its finite coordinate sums ({forward}`TauCeti.AdicBasis.eventually_sub_sum_mem`),
so any submodule containing $`I^n \cdot M` and every $`\operatorname{coord}(i, y) \cdot b(i)`
contains $`y` ({forward}`TauCeti.AdicBasis.mem_of_coord`), and if $`M` is $`I`-adically separated
then {forward (full := TauCeti.AdicBasis.coord)}`coord` separates points of $`M`
({forward}`TauCeti.AdicBasis.eq_zero_of_forall_coord_eq_zero`,
{forward}`TauCeti.AdicBasis.eq_of_forall_coord_eq`). When $`S` is $`I`-adically separated, the
coordinate functionals are uniquely determined by {forward (full := TauCeti.AdicBasis.b)}`b`
({forward}`TauCeti.AdicBasis.eq_coord_of_apply_b`, {forward}`TauCeti.AdicBasis.ext`).

The coordinate functionals of {forward}`TauCeti.exists_adicBasis` are obtained from the adic
extension lemma {name}`Ideal.exists_linearMap_comp_eq_of_comap_le` in
{module}`TauCeti.RingTheory.AdicCompletion.Map`.

When $`S` is complete for a maximal ideal $`I = (p, z)`, $`p` is zero or regular on $`M`, and $`z`
is regular on $`M / pM`, any set $`t \subseteq M` linearly independent modulo $`IM` extends to an
$`I`-adic topological basis of $`M` ({forward}`TauCeti.exists_adicBasis`). Consequently, if $`M` is
also $`I`-adically separated and has rank $`< \aleph_0` over $`S`, then $`M` is finite and free
({forward}`TauCeti.free_and_finite_of_isAdicComplete_of_rank_lt_aleph0`).

## Main definitions and results

* {forward}`TauCeti.AdicBasis`: structure bundling an $`I`-adic topological basis indexed by
  $`\iota` and its coordinate forms.
* {forward}`TauCeti.AdicBasis.linearIndependent`, {forward}`TauCeti.AdicBasis.coord_b_self`,
  {forward}`TauCeti.AdicBasis.coord_b_ne`: linear independence and Kronecker-delta identities for an
  {forward (full := TauCeti.AdicBasis)}`AdicBasis`.
* {forward}`TauCeti.AdicBasis.coord_sub_mem_pow`,
  {forward}`TauCeti.AdicBasis.eventually_sub_sum_mem`,
  {forward}`TauCeti.AdicBasis.exists_monotone_coord_support`,
  {forward}`TauCeti.AdicBasis.mem_of_coord`,
  {forward}`TauCeti.AdicBasis.eq_zero_of_forall_coord_eq_zero`,
  {forward}`TauCeti.AdicBasis.eq_of_forall_coord_eq`,
  {forward}`TauCeti.AdicBasis.eq_coord_of_apply_b`, {forward}`TauCeti.AdicBasis.ext`,
  {forward}`TauCeti.AdicBasis.toBasis`: approximation, submodule membership, point separation,
  extensionality, and conversion of a finite topological basis into a {name}`Module.Basis`.
* {forward}`TauCeti.exists_adicBasis`: existence of an $`I`-adic topological basis extending a given
  modulo-$`I` linearly independent subset over a $`(p, z)`-adically complete ring.
* {forward}`TauCeti.free_and_finite_of_isAdicComplete_of_rank_lt_aleph0`: a separated module of rank
  $`< \aleph_0` over a $`(p, z)`-adically complete ring (with $`p` zero or regular on $`M`, and $`z`
  regular on $`M / pM`) is finite and free.

## Provenance

Adapted from the source's adic basis structure, the source's existence theorem for adic bases, the
source's finite-freeness theorem under a rank bound, the source's lemma on coordinates modulo powers
of the ideal, the source's approximation lemma by finite coordinate sums, the source's submodule
membership lemma via coordinates, and the source's lemma that a vector with zero coordinates
vanishes in [src/Lib/General/Algebra/AdicCompletion.lean][AdicCompletion], and the source's lemma on
monotone coordinate supports in [src/Lib/PadicHodge/Limit/CrystallineLimit.lean][CrystallineLimit]
of grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0,
Copyright 2026 Anthropic, PBC).

## References

* H. Matsumura, _Commutative Ring Theory_, Cambridge University Press, 1986, §8.
* M. Kisin, _Crystalline representations and $`F`-crystals_, in *Algebraic Geometry and Number
  Theory*, Progr. Math. 253, Birkhäuser, 2006, §1.

[AdicCompletion]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Algebra/AdicCompletion.lean
[CrystallineLimit]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Limit/CrystallineLimit.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Ideal Submodule Finsupp AdicCompletion SModEq Function Module

namespace TauCeti

/-! ### $`I`-adic topological bases -/

/-- A topological basis of an {lean}`S`-module {lean}`M` for the {lean}`I`-adic topology indexed by
{lean}`ι`: vectors {forward (full := TauCeti.AdicBasis.b)}`b` $`i` whose finite {lean}`S`-linear
combinations are {lean}`I`-adically dense in {lean}`M`, together with coordinate functionals
$`\operatorname{coord}(i)` (each an $`S`-linear map from $`M` to $`S`) that read off the
coefficients of any finite combination. When {lean}`S` is {lean}`I`-adically separated,
{forward (full := TauCeti.AdicBasis.coord)}`coord` is uniquely determined by
{forward (full := TauCeti.AdicBasis.b)}`b` ({forward}`AdicBasis.ext`). -/
structure AdicBasis.{w, u, v} (ι : Type w) {S : Type u} [CommRing S] (I : Ideal S)
    (M : Type v) [AddCommGroup M] [Module S M] where
  /-- The basis vectors in {lean}`M`. -/
  b : ι → M
  /-- The coordinate functionals on {lean}`M`. -/
  coord : ι → M →ₗ[S] S
  /-- Finite {lean}`S`-linear combinations of {lean}`b` are {lean}`I`-adically dense in {lean}`M`.
-/
  dense : Surjective (mkQ (I • ⊤) ∘ₗ linearCombination S b)
  /-- Each coordinate functional $`\operatorname{coord}(i)` reads off the {lean}`i`-th coefficient
  of a finite combination. -/
  dual (i : ι) (f : ι →₀ S) : coord i (linearCombination S b f) = f i

attribute [simp] AdicBasis.dual

namespace AdicBasis

variable {ι S A : Type*} [CommRing S] [AddCommGroup A] [Module S A] {I : Ideal S}
  (c : AdicBasis ι I A)

/-- The {lean}`i`-th coordinate functional evaluates to $`1` on the {lean}`i`-th basis vector. -/
@[simp]
theorem coord_b_self (i : ι) : c.coord i (c.b i) = 1 := by
  simpa using c.dual i (Finsupp.single i 1)

/-- The {lean}`i`-th coordinate functional vanishes on {lean}`c.b j` for $`i \ne j`. -/
@[simp]
theorem coord_b_ne {i j : ι} (h : i ≠ j) : c.coord i (c.b j) = 0 := by
  simpa [Finsupp.single_eq_of_ne h] using c.dual i (Finsupp.single j 1)

/-- The vectors {lean}`c.b` of an {lean}`I`-adic topological basis are linearly independent over
{lean}`S`. -/
theorem linearIndependent : LinearIndependent S c.b :=
  .of_pairwise_dual_eq_zero_one c.b c.coord (fun _ _ h ↦ c.coord_b_ne h) c.coord_b_self

/-- If $`y - \sum_j f(j) \cdot b(j) \in I^n \cdot A`, then {lean}`c.coord i y - f i ∈ I ^ n` for
every {lean}`i`.
-/
theorem coord_sub_mem_pow {n : ℕ} {y : A} {f : ι →₀ S}
    (h : y - linearCombination S c.b f ∈ I ^ n • (⊤ : Submodule S A)) (i : ι) :
    c.coord i y - f i ∈ I ^ n := by
  have hmem := smul_top_le_comap_smul_top (I ^ n) (c.coord i) h
  simpa only [Submodule.mem_comap, map_sub, c.dual, smul_eq_mul, Ideal.mul_top] using hmem

/-- Every $`y : A` is approximated modulo $`I^n \cdot A` by its finite coordinate sums
$`\sum_{i \in F} \operatorname{coord}(i, y) \cdot b(i)` for all sufficiently large finite sets
$`F \subseteq \iota`. -/
theorem eventually_sub_sum_mem (y : A) (n : ℕ) :
    ∀ᶠ F : Finset ι in Filter.atTop,
      y - ∑ i ∈ F, c.coord i y • c.b i ∈ I ^ n • (⊤ : Submodule S A) := by
  obtain ⟨a, ha⟩ : ∃ a : AdicCauchySequence I (ι →₀ S),
      AdicCompletion.map I (linearCombination S c.b) (AdicCompletion.mk I _ a) = of I A y :=
    (map_surjective_of_mkQ_comp_surjective c.dense).comp (mk_surjective I _) (of I A y)
  have hf : y - linearCombination S c.b (a n) ∈ I ^ n • (⊤ : Submodule S A) :=
    (Submodule.Quotient.eq _).1 (congrArg (fun z : AdicCompletion I A ↦ z.val n) ha).symm
  set f : ι →₀ S := a n
  refine Filter.mem_atTop_sets.2 ⟨f.support, fun F hF ↦ (sub_mem_iff_right _ hf).1 ?_⟩
  have hdiff : (y - linearCombination S c.b f) - (y - ∑ i ∈ F, c.coord i y • c.b i) =
      ∑ i ∈ F, (c.coord i y - f i) • c.b i := by
    simp [linearCombination_apply_of_mem_supported _ hF, sub_smul]
  rw [hdiff]
  exact sum_mem fun i _ ↦ smul_mem_smul (c.coord_sub_mem_pow hf i) mem_top

/-- For a sequence of finite families $`b(k)` in a module with an {lean}`I`-adic topological basis
{lean}`c`, there are increasing finite sets $`F(k)` of basis indices such that every $`b(k, i)` is
approximated modulo $`I^k \cdot A` by its coordinate sum over $`F(k)`, and every coordinate outside
$`F(k)` lies in $`I^k`. -/
theorem exists_monotone_coord_support {κ : ℕ → Type*} [∀ k, Finite (κ k)]
    (b : ∀ k : ℕ, κ k → A) :
    ∃ F : ℕ → Finset ι, Monotone F ∧
      (∀ (k : ℕ) (i : κ k),
        b k i - ∑ s ∈ F k, c.coord s (b k i) • c.b s ∈ I ^ k • (⊤ : Submodule S A)) ∧
      ∀ (k : ℕ) (i : κ k) (s : ι), s ∉ F k → c.coord s (b k i) ∈ I ^ k := by
  classical
  choose F hF using fun k : ℕ ↦
    (Filter.eventually_all.mpr fun i : κ k ↦
      c.eventually_sub_sum_mem (b k i) k).exists_forall_of_atTop
  refine ⟨partialSups F, (partialSups F).mono, fun k ↦ hF k _ (le_partialSups F k), ?_⟩
  intro k i s hs
  have h_approx : b k i - Finsupp.linearCombination S c.b
      (∑ s' ∈ partialSups F k, Finsupp.single s' (c.coord s' (b k i))) ∈
        I ^ k • (⊤ : Submodule S A) := by
    simpa only [map_sum, Finsupp.linearCombination_single] using hF k _ (le_partialSups F k) i
  simpa [Finsupp.single_apply, hs] using c.coord_sub_mem_pow h_approx s

/-- A submodule {lean}`P` containing $`I^n \cdot A` contains {lean}`y` as soon as it contains every
coordinate term $`\operatorname{coord}(i, y) \cdot b(i)`. -/
theorem mem_of_coord {P : Submodule S A} {n : ℕ} {y : A} (hP : I ^ n • ⊤ ≤ P)
    (h : ∀ i : ι, c.coord i y • c.b i ∈ P) : y ∈ P := by
  obtain ⟨F, hF⟩ := (c.eventually_sub_sum_mem y n).exists
  exact (sub_mem_iff_left P (sum_mem fun i _ ↦ h i)).1 (hP hF)

/-- If {lean}`A` is {lean}`I`-adically separated, an element whose topological-basis coordinates all
vanish is zero. -/
theorem eq_zero_of_forall_coord_eq_zero [H : IsHausdorff I A] {y : A}
    (h : ∀ i : ι, c.coord i y = 0) : y = 0 :=
  H.haus y fun n ↦ SModEq.zero.2 (c.mem_of_coord le_rfl fun i ↦ by simp [h])

/-- If {lean}`A` is {lean}`I`-adically separated, two elements with the same topological-basis
coordinates are equal. -/
theorem eq_of_forall_coord_eq [IsHausdorff I A] {x y : A}
    (h : ∀ i : ι, c.coord i x = c.coord i y) : x = y :=
  sub_eq_zero.1 <| c.eq_zero_of_forall_coord_eq_zero fun i ↦ by rw [map_sub, h, sub_self]

/-- If {lean}`S` is {lean}`I`-adically separated, any linear functional {lean}`φ : A →ₗ[S] S`
agreeing with {lean}`c.coord i` on the basis vectors {lean}`c.b` equals {lean}`c.coord i`. -/
theorem eq_coord_of_apply_b [H_S : IsHausdorff I S] (i : ι) (φ : A →ₗ[S] S)
    (hφ : ∀ j : ι, φ (c.b j) = c.coord i (c.b j)) : φ = c.coord i := by
  ext y
  refine sub_eq_zero.1 (H_S.haus _ fun n ↦ SModEq.zero.2 ?_)
  obtain ⟨F, hF⟩ := (c.eventually_sub_sum_mem y n).exists
  have hsub : (φ - c.coord i) (y - ∑ j ∈ F, c.coord j y • c.b j) ∈
      I ^ n • (⊤ : Submodule S S) :=
    smul_top_le_comap_smul_top (I ^ n) (φ - c.coord i) hF
  have hzero : (φ - c.coord i) (∑ j ∈ F, c.coord j y • c.b j) = 0 := by
    simp [map_sum, map_smul, hφ]
  simpa only [map_sub, hzero, sub_zero, LinearMap.sub_apply, smul_eq_mul, Ideal.mul_top] using hsub

/-- Over an {lean}`I`-adically separated ring {lean}`S`, two {lean}`I`-adic topological bases with
the same basis vectors are equal. -/
@[ext]
theorem ext [IsHausdorff I S] {c₁ c₂ : AdicBasis ι I A} (h : ∀ i : ι, c₁.b i = c₂.b i) :
    c₁ = c₂ := by
  have hb : c₁.b = c₂.b := funext h
  have hcoord : c₁.coord = c₂.coord := funext fun i ↦
    c₂.eq_coord_of_apply_b i (c₁.coord i) fun j ↦ by
      by_cases hij : i = j
      · subst hij; rw [c₂.coord_b_self, ← h i, c₁.coord_b_self]
      · rw [c₂.coord_b_ne hij, ← h j, c₁.coord_b_ne hij]
  cases c₁
  cases c₂
  simp only [mk.injEq]
  exact ⟨hb, hcoord⟩

/-- A finite {lean}`I`-adic topological basis of an {lean}`I`-adically separated module is an actual
{name}`Module.Basis`, with basis vectors {lean}`c.b` and coordinates {lean}`c.coord`. -/
def toBasis [Finite ι] [IsHausdorff I A] : Module.Basis ι S A :=
  (Module.DualBases.mk c.coord_b_self (fun _ _ h ↦ c.coord_b_ne h)
    fun h ↦ c.eq_of_forall_coord_eq h).basis

/-- The {lean}`i`-th basis vector of {lean}`c.toBasis` is {lean}`c.b i`. -/
@[simp]
theorem toBasis_apply [Finite ι] [IsHausdorff I A] (i : ι) :
    c.toBasis i = c.b i := by
  simp [toBasis]

/-- The {lean}`i`-th coordinate of {lean}`x` with respect to {lean}`c.toBasis` is
{lean}`c.coord i x`. -/
@[simp]
theorem toBasis_repr_apply [Finite ι] [IsHausdorff I A] (x : A) (i : ι) :
    c.toBasis.repr x i = c.coord i x := by
  simp [toBasis]

end AdicBasis

/-! ### Existence of $`(p, z)`-adic topological bases and finite freeness -/

/-- *Existence of an {lean}`I`-adic topological basis.* Let {lean}`S` be complete for a maximal
ideal $`I = (p, z)`, and let {lean}`M` be an {lean}`S`-module on which {lean}`p` is zero or regular
({lean}`hp`) and {lean}`z` is regular on $`M / pM` ({lean}`hz`). Then every set $`t \subseteq M`
whose images in $`M / IM` are linearly independent over $`S / I` is contained in the range of an
{lean}`I`-adic topological basis of {lean}`M`. -/
theorem exists_adicBasis {S : Type*} {M : Type v} [CommRing S] [AddCommGroup M] [Module S M]
    {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal] [IsAdicComplete I S]
    (hp : p = 0 ∨ IsSMulRegular M p) (hz : IsSMulRegular (QuotSMulTop p M) z)
    (t : Set M) (ht : LinearIndepOn (S ⧸ I) (I • ⊤ : Submodule S M).mkQ t) :
    ∃ (ι : Type v) (c : AdicBasis ι I M), t ⊆ Set.range c.b := by
  let : Field (S ⧸ I) := Ideal.Quotient.field I
  obtain ⟨s, -, hts, hspan, hindep⟩ := exists_linearIndepOn_extension ht le_top
  let β : (s →₀ S) →ₗ[S] M := linearCombination S (Subtype.val : s → M)
  have hdense : Surjective (mkQ (I • ⊤) ∘ₗ β) := fun q ↦ by
    obtain ⟨y, rfl⟩ := mkQ_surjective _ q
    have hmem : mkQ (I • ⊤) y ∈ span S ((I • ⊤ : Submodule S M).mkQ '' s) :=
      (restrictScalars_span S _ Ideal.Quotient.mk_surjective _).le
        (hspan (Set.mem_image_of_mem _ (Set.mem_univ y)))
    simpa [mem_span_iff_linearCombination, β] using hmem
  have hcoef₁ : comap β (span {p, z} • ⊤) ≤ span {p, z} • ⊤ := by
    rw [← hI]
    intro x hx
    have hcoef : ∀ i : s, Ideal.Quotient.mk I (x i) = 0 :=
      linearIndependent_iff''.1 hindep x.support (fun i ↦ Ideal.Quotient.mk I (x i))
        (fun i hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])
        ((map_sum (mkQ _) _ _).symm.trans (SModEq.zero.2 hx))
    rw [← Finsupp.sum_single x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← mul_one (x i), ← smul_eq_mul, ← Finsupp.smul_single]
    exact smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.mp (hcoef i)) mem_top
  have hcoef₂ (n : ℕ) : comap β (span {z ^ n, p} • ⊤) ≤ span {z ^ n, p} • ⊤ :=
    LinearMap.comap_span_pow_pair_smul_top_le β z hcoef₁ (.inr hz) n
  have hcoef₃ (n : ℕ) : comap β (span {p ^ n, z ^ n} • ⊤) ≤ span {p ^ n, z ^ n} • ⊤ :=
    LinearMap.comap_span_pow_pair_smul_top_le β p (hcoef₂ n)
      (eq_zero_or_isSMulRegular_quotSMulTop_pow hp hz n) n
  have hcont (i : s) (n : ℕ) : ∃ k : ℕ,
      comap β (I ^ k • ⊤) ≤ Submodule.comap (FunLike.evalLinearMap _ _ i) (I ^ n • (⊤ : Submodule S
          S)) :=
    ⟨n + n, fun _ hf ↦ smul_top_le_comap_smul_top _ _ <|
      smul_mono_left (hI ▸ span_pow_pair_le_span_pair_pow p z n) <|
        hcoef₃ n <| smul_mono_left (hI ▸ span_pair_pow_add_le_span_pow_pair p z n n) hf⟩
  choose coord hcoord using fun i : s ↦
    exists_linearMap_comp_eq_of_comap_le I β (FunLike.evalLinearMap S (s →₀ S) i) hdense (hcont i)
  exact ⟨s, ⟨Subtype.val, coord, hdense, fun i ↦ LinearMap.congr_fun (hcoord i)⟩, by simpa⟩

/-- *Finite freeness from a rank bound $`< \aleph_0`.* Let {lean}`S` be complete for a maximal ideal
$`I = (p, z)`, and let {lean}`M` be an {lean}`I`-adically separated {lean}`S`-module of rank
$`< \aleph_0`. Suppose that {lean}`p` is zero or regular on {lean}`M` ({lean}`hp`), and that
{lean}`z` is regular on $`M / pM` ({lean}`hz`). Then {lean}`M` is free and finitely generated over
{lean}`S`. -/
theorem free_and_finite_of_isAdicComplete_of_rank_lt_aleph0 {S M : Type*} [CommRing S]
    [AddCommGroup M] [Module S M] {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z})
    [hmax : I.IsMaximal] [IsAdicComplete I S] [IsHausdorff I M]
    (hp : p = 0 ∨ IsSMulRegular M p) (hz : IsSMulRegular (QuotSMulTop p M) z)
    (hrank : Module.rank S M < Cardinal.aleph0) :
    Module.Free S M ∧ Module.Finite S M := by
  have : Nontrivial S := nontrivial_of_ne 0 1 fun h01 ↦
    hmax.ne_top (Ideal.eq_top_of_isUnit_mem I (h01 ▸ I.zero_mem) isUnit_one)
  obtain ⟨ι, c, -⟩ := exists_adicBasis hI hp hz ∅ (by simp)
  have : Finite ι :=
    Cardinal.mk_lt_aleph0_iff.1 (c.linearIndependent.cardinal_le_rank.trans_lt hrank)
  exact ⟨Module.Free.of_basis c.toBasis, Module.Finite.of_basis c.toBasis⟩

/-- A Hausdorff, torsion-free module of rank $`< \aleph_0` over an adically complete discrete
valuation ring is free and finitely generated.

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/BlochKato.lean][BlochKato]
(the source's theorem on finiteness and finrank of crystalline cocycles).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[BlochKato]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/BlochKato.lean
-/
theorem free_and_finite_of_isDiscreteValuationRing_of_rank_lt_aleph0 {R M : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup M] [Module R M]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsHausdorff (IsLocalRing.maximalIdeal R) M] [Module.IsTorsionFree R M]
    (h_rank : Module.rank R M < Cardinal.aleph0) :
    Module.Free R M ∧ Module.Finite R M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hI : IsLocalRing.maximalIdeal R = Ideal.span {(0 : R), ϖ} := by
    rw [Ideal.span_insert_zero]
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ_reg : IsSMulRegular (QuotSMulTop (0 : R) M) ϖ := by
    have e : QuotSMulTop (0 : R) M ≃ₗ[R] M :=
      Module.IsTorsionBy.quotSMulTopEquiv (x := (0 : R)) (M := M) (fun _ ↦ zero_smul _ _)
    exact (e.isSMulRegular_congr _).mpr (IsSMulRegular.of_ne_zero hϖ.ne_zero)
  exact free_and_finite_of_isAdicComplete_of_rank_lt_aleph0
    (I := IsLocalRing.maximalIdeal R) (p := (0 : R)) (z := ϖ) hI (Or.inl rfl) hϖ_reg h_rank

end TauCeti

end
