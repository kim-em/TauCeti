/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Length
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.Combinatorics.Hall.Threshold
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Kernel
import TauCeti.RingTheory.Length.SMulTop
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary divisors of torsion modules over a discrete valuation ring

Let $`R` be a discrete valuation ring with maximal ideal $`\mathfrak{m}`. A finitely generated
torsion $`R`-module is a finite product $`\prod_i R / \mathfrak{m}^{e(i)}`
({name (scope := "TauCeti.Algebra.Module.DiscreteValuationRing.Basic")}`TauCeti.Module.equiv_pi_prod_pi_quotient_span_pow`
with no free part). This file shows that the exponents $`e(i)`, its _elementary divisors_ or _type_,
are well defined, and computes the graded pieces of the $`\mathfrak{m}`-adic filtration in terms of
them: for $`M \simeq \prod_i R / \mathfrak{m}^{e(i)}`,

* $`M / \mathfrak{m}^k M` has length $`\sum_i \min(k, e(i))`, and
* the graded piece $`\mathfrak{m}^k M / \mathfrak{m}^{k + 1} M` is a vector space over
  $`R / \mathfrak{m}` of dimension $`\#\{i \mid k < e(i)\}`, the number of exponents exceeding $`k`.

The truncated sums $`\sum_i \min(k, e(i))` determine a family of positive exponents up to reindexing
({name}`Fintype.exists_equiv_of_forall_sum_min_eq`), so the type of a module is an isomorphism
invariant. For the ring of Witt vectors $`W(k)` of a perfect field, a discrete valuation ring with
maximal ideal $`(p)`, this is the type $`(\lambda_1 \ge \cdots \ge \lambda_n)` of a finite
$`p`-power torsion module $`\bigoplus W(k) / p^{\lambda_j}`, whose graded pieces
$`p^i Q / p^{i + 1} Q` have the column lengths $`\#\{j \mid i < \lambda_j\}` as dimensions. For
$`\mathbb{Z}_p` this recovers the uniqueness of the elementary divisors of a finite abelian
$`p`-group
({name (scope := "TauCeti.GroupTheory.SpecificGroups.Cyclic.ElementaryDivisors")}`ZMod.exists_equiv_exponents_of_pi_pow_addEquiv`).

The elementary divisors grow along injections. For a module $`X` of finite length,
$`X / \mathfrak{m} X` and the socle $`X[\varpi]` have the same length, the kernel and the cokernel
of multiplication by a uniformizer $`\varpi`. An injection $`N \to M` restricts to an injection
$`(\mathfrak{m}^k N)[\varpi] \to (\mathfrak{m}^k M)[\varpi]`, so the graded pieces of $`N` are no
longer than those of $`M`. In terms of the types $`e` of $`N` and $`e'` of $`M` this says
$`\#\{i \mid k < e(i)\} \le \#\{j \mid k < e'(j)\}` for every $`k`, and by Hall's marriage theorem
the summands of $`N` then inject into those of $`M` with no smaller exponents. Sorted in decreasing
order, $`d_1(N) \ge \cdots \ge d_s(N)` and $`d_1(M) \ge \cdots \ge d_t(M)`, this is $`s \le t` and
$`d_i(N) \le d_i(M)` for $`i \le s`. This monotonicity is the starting point of the module-theoretic
induction in the self-dual Kolyvagin-system bounds of Castella, Grossi, Lee and Skinner.

## Main results

* {forward}`TauCeti.IsDiscreteValuationRing.length_quotient_pi_pow_maximalIdeal_smul_top`: the
  quotient of $`\prod_i R / \mathfrak{m}^{e(i)}` by
  $`\prod_i \mathfrak{m}^{a(i)} (R / \mathfrak{m}^{e(i)})` has length $`\sum_i \min(a(i), e(i))`.
* {forward}`TauCeti.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal_smul_top`: for
  $`M \simeq \prod_i R / \mathfrak{m}^{e(i)}`, the length of $`M / \mathfrak{m}^k M` is
  $`\sum_i \min(k, e(i))`.
* {forward}`TauCeti.IsDiscreteValuationRing.length_pow_maximalIdeal_smul_top_quotient_smul_top`: the
  graded piece $`\mathfrak{m}^k M / \mathfrak{m}^{k + 1} M` has length $`\#\{i \mid k < e(i)\}`.
* {forward}`TauCeti.IsDiscreteValuationRing.finrank_pow_maximalIdeal_smul_top_quotient_smul_top`:
  the same graded piece has dimension $`\#\{i \mid k < e(i)\}` over the residue field
  $`R / \mathfrak{m}`.
* {forward}`TauCeti.IsDiscreteValuationRing.exists_equiv_of_linearEquiv_pi_quotient_pow`: two
  products $`\prod_i R / \mathfrak{m}^{e(i)}` and $`\prod_j R / \mathfrak{m}^{e'(j)}` with positive
  exponents are isomorphic only if their exponents agree up to a bijection of the index types.
* {forward}`TauCeti.IsDiscreteValuationRing.length_quotient_maximalIdeal_smul_top_eq_length_torsionBy`:
  for $`M` of finite length, $`M / \mathfrak{m} M` and $`M[\varpi]` have the same length.
* {forward (full := TauCeti.IsDiscreteValuationRing.length_pow_maximalIdeal_smul_top_quotient_smul_top_le_of_injective)}`length_pow_maximalIdeal_smul_top_quotient_smul_top_le_of_injective`
  (same namespace): the graded pieces $`\mathfrak{m}^k N / \mathfrak{m}^{k + 1} N` grow along an
  injection $`N \to M`.
* {forward}`TauCeti.IsDiscreteValuationRing.card_filter_lt_le_of_injective`: if $`N` embeds in $`M`,
  then $`\#\{i \mid k < e(i)\} \le \#\{j \mid k < e'(j)\}` for their types $`e` and $`e'` and every
  $`k`.
* {forward}`TauCeti.IsDiscreteValuationRing.exists_injective_forall_le_of_injective`: if $`N` embeds
  in $`M`, there is an injection $`\sigma` of the summands with $`e(i) \le e'(\sigma(i))`.
* {forward}`TauCeti.IsDiscreteValuationRing.exists_lt_and_le_of_injective`: the same for exponents
  sorted in decreasing order: $`s \le t` and $`d i \le d' i` for $`i < s`.

## References

* I. G. Macdonald, _Symmetric functions and Hall polynomials_, Chapter II, §1.
* B. Bhatt, P. Scholze, _Projectivity of the Witt vector affine Grassmannian_, §7.
* F. Castella, G. Grossi, J. Lee, C. Skinner, *On the anticyclotomic Iwasawa theory of rational
  elliptic curves at Eisenstein primes*, Invent. Math. 227 (2022), arXiv:2008.02571v2, §3.3.2,
  Lemma 3.3.9.
-/

public section

namespace TauCeti.IsDiscreteValuationRing

open Finset IsLocalRing Module Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The quotient of the cyclic module $`R / \mathfrak{m}^e` by $`\mathfrak{m}^k` times itself is
$`R / \mathfrak{m}^{\min(k, e)}`, so it has length {lean}`min k e`. -/
@[simp]
theorem length_quotient_pow_maximalIdeal_quotient_smul_top (e k : ℕ) :
    length R ((R ⧸ maximalIdeal R ^ e) ⧸
        (maximalIdeal R ^ k • ⊤ : Submodule R (R ⧸ maximalIdeal R ^ e))) = min k e := by
  have hsup : maximalIdeal R ^ e ⊔ maximalIdeal R ^ k = maximalIdeal R ^ min k e := by
    rcases le_total k e with h | h
    · rw [min_eq_left h, sup_eq_right.mpr (Ideal.pow_le_pow_right h)]
    · rw [min_eq_right h, sup_eq_left.mpr (Ideal.pow_le_pow_right h)]
  rw [Ideal.length_quotient_quotient_smul_top, (quotEquivOfEq _ _ hsup).length_eq,
    _root_.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

variable {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*} [Fintype ι] {e : ι → ℕ}

variable (e) in
/-- The product $`\prod_i R / \mathfrak{m}^{e(i)}` has length {lean}`∑ i, e i`. -/
theorem length_pi_quotient_pow_maximalIdeal :
    length R (∀ i, R ⧸ maximalIdeal R ^ e i) = (∑ i, e i : ℕ) := by
  rw [length_pi_of_fintype]
  simp [_root_.IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

variable (e) in
/-- *Quotients by products of powers of $`\mathfrak{m}`.* The quotient of
$`\prod_i R / \mathfrak{m}^{e(i)}` by the product of the submodules
$`\mathfrak{m}^{a(i)} (R / \mathfrak{m}^{e(i)})` has length {lean}`∑ i, min (a i) (e i)`. -/
theorem length_quotient_pi_pow_maximalIdeal_smul_top (a : ι → ℕ) :
    length R ((∀ i, R ⧸ maximalIdeal R ^ e i) ⧸ Submodule.pi Set.univ fun i ↦
      (maximalIdeal R ^ a i • ⊤ : Submodule R (R ⧸ maximalIdeal R ^ e i))) =
        ∑ i, min (a i) (e i) := by
  rw [length_quotient_pi]
  simp [length_quotient_pow_maximalIdeal_quotient_smul_top]

/-- *The length of $`M / \mathfrak{m}^k M` for a module of type {lean}`e`.* If
$`M \simeq \prod_i R / \mathfrak{m}^{e(i)}`, then $`M / \mathfrak{m}^k M` has length
{lean}`∑ i, min k (e i)`. -/
theorem length_quotient_pow_maximalIdeal_smul_top (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i)
    (k : ℕ) :
    length R (M ⧸ (maximalIdeal R ^ k • ⊤ : Submodule R M)) = ∑ i, min k (e i) := by
  rw [length_quotient_smul_top_congr f, length_pi_quotient_smul_top]
  simp [length_quotient_pow_maximalIdeal_quotient_smul_top]

/-- *The graded pieces of the $`\mathfrak{m}`-adic filtration of a module of type {lean}`e`.* If
$`M \simeq \prod_i R / \mathfrak{m}^{e(i)}`, then $`\mathfrak{m}^k M / \mathfrak{m}^{k + 1} M` has
length {lean}`#{i | k < e i}`, the number of exponents exceeding {lean}`k`. -/
theorem length_pow_maximalIdeal_smul_top_quotient_smul_top
    (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) (k : ℕ) :
    length R (↥(maximalIdeal R ^ k • ⊤ : Submodule R M) ⧸
      (maximalIdeal R • ⊤ : Submodule R ↥(maximalIdeal R ^ k • ⊤ : Submodule R M))) =
        #{i | k < e i} := by
  classical
  have h := length_quotient_smul_eq_length_quotient_smul_top_add (maximalIdeal R)
    (maximalIdeal R ^ k • ⊤ : Submodule R M)
  rw [← Submodule.mul_smul, ← pow_succ', length_quotient_pow_maximalIdeal_smul_top f,
    length_quotient_pow_maximalIdeal_smul_top f] at h
  rw [Finset.sum_min_add_one, Nat.cast_add, add_comm] at h
  exact (WithTop.add_right_cancel (ENat.natCast_ne_top _) h).symm

/-- *The graded ranks of a module of type {lean}`e`.* If
$`M \simeq \prod_i R / \mathfrak{m}^{e(i)}`, then the graded piece
$`\mathfrak{m}^k M / \mathfrak{m}^{k + 1} M` of the $`\mathfrak{m}`-adic filtration is a vector
space over the residue field $`R / \mathfrak{m}` of dimension {lean}`#{i | k < e i}`, the number of
exponents exceeding {lean}`k`. -/
theorem finrank_pow_maximalIdeal_smul_top_quotient_smul_top
    (f : M ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) (k : ℕ) :
    finrank (R ⧸ maximalIdeal R) (↥(maximalIdeal R ^ k • ⊤ : Submodule R M) ⧸
      (maximalIdeal R • ⊤ : Submodule R ↥(maximalIdeal R ^ k • ⊤ : Submodule R M))) =
        #{i | k < e i} := by
  have : Module.Finite R M := Module.Finite.equiv f.symm
  let := Ideal.Quotient.field (maximalIdeal R)
  have hsurj : Function.Surjective (algebraMap R (R ⧸ maximalIdeal R)) := by
    rw [Ideal.Quotient.algebraMap_eq]
    exact Ideal.Quotient.mk_surjective
  rw [← Nat.cast_inj (R := ℕ∞), ← length_eq_finrank, ← length_eq_of_surjective hsurj,
    length_pow_maximalIdeal_smul_top_quotient_smul_top f]

/-! ### Monotonicity of elementary divisors along injections -/

/-- *The socle and the top of a module of finite length have the same length.* Over a discrete
valuation ring with uniformizer {lean}`ϖ`, a module {lean}`M` of finite length has
$`M / \mathfrak{m} M` and the {lean}`ϖ`-torsion $`M[\varpi]` of the same length; for
$`M \simeq \prod_i R / \mathfrak{m}^{e(i)}` with positive exponents both count the summands. -/
theorem length_quotient_maximalIdeal_smul_top_eq_length_torsionBy {ϖ : R} (hϖ : Irreducible ϖ)
    (hM : length R M ≠ ⊤) :
    length R (M ⧸ (maximalIdeal R • ⊤ : Submodule R M)) = length R (torsionBy R M ϖ) := by
  rw [hϖ.maximalIdeal_eq, ideal_span_singleton_smul]
  exact length_quotSMulTop_eq_length_torsionBy ϖ hM

/-- *The graded pieces of the $`\mathfrak{m}`-adic filtration grow along injections.* If
$`g : N \to M` is injective and {lean}`M` has finite length, then for every {lean}`k` the graded
piece $`\mathfrak{m}^k N / \mathfrak{m}^{k + 1} N` is no longer than
$`\mathfrak{m}^k M / \mathfrak{m}^{k + 1} M`. -/
theorem length_pow_maximalIdeal_smul_top_quotient_smul_top_le_of_injective {N : Type*}
    [AddCommGroup N] [Module R N] {g : N →ₗ[R] M} (hg : Function.Injective g)
    (hM : length R M ≠ ⊤) (k : ℕ) :
    length R (↥(maximalIdeal R ^ k • ⊤ : Submodule R N) ⧸
      (maximalIdeal R • ⊤ : Submodule R ↥(maximalIdeal R ^ k • ⊤ : Submodule R N))) ≤
    length R (↥(maximalIdeal R ^ k • ⊤ : Submodule R M) ⧸
      (maximalIdeal R • ⊤ : Submodule R ↥(maximalIdeal R ^ k • ⊤ : Submodule R M))) := by
  -- Both graded pieces have the length of the `ϖ`-torsion of `𝔪 ^ k N` and of `𝔪 ^ k M`, and `g`
  -- restricts to an injection between these.
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible R
  set X := (maximalIdeal R ^ k • ⊤ : Submodule R M)
  set Y := (maximalIdeal R ^ k • ⊤ : Submodule R N)
  have hYX : ∀ y ∈ Y, g y ∈ X := fun y hy ↦ by
    have : Y.map g ≤ X := by
      rw [map_smul'', Submodule.map_top]
      exact smul_mono_right _ le_top
    exact this ⟨y, hy, rfl⟩
  have hg' : Function.Injective (g.restrict hYX) :=
    (LinearMap.injective_restrict_iff hYX).mpr (by simp [LinearMap.ker_eq_bot.mpr hg])
  have hX : length R X ≠ ⊤ := ne_top_of_le_ne_top hM (length_le_of_injective _ X.injective_subtype)
  have hY : length R Y ≠ ⊤ := ne_top_of_le_ne_top hX (length_le_of_injective _ hg')
  have htors : ∀ y ∈ torsionBy R Y ϖ, g.restrict hYX y ∈ torsionBy R X ϖ := fun y hy ↦ by
    rw [mem_torsionBy_iff] at hy ⊢
    rw [← map_smul, hy, map_zero]
  rw [length_quotient_maximalIdeal_smul_top_eq_length_torsionBy hϖ hY,
    length_quotient_maximalIdeal_smul_top_eq_length_torsionBy hϖ hX]
  exact length_le_of_injective ((g.restrict hYX).restrict htors)
    ((LinearMap.injective_restrict_iff htors).mpr (by simp [LinearMap.ker_eq_bot.mpr hg']))

/-- *Elementary divisors grow along injections: column counts.* Let
$`N \simeq \prod_i R / \mathfrak{m}^{e(i)}` and $`M \simeq \prod_j R / \mathfrak{m}^{e'(j)}` be
finitely generated torsion modules over a discrete valuation ring. If {lean}`N` embeds in {lean}`M`,
then for every {lean}`k` at most as many exponents of {lean}`N` as of {lean}`M` exceed {lean}`k`. -/
theorem card_filter_lt_le_of_injective {N : Type*} [AddCommGroup N] [Module R N] {κ : Type*}
    [Fintype κ] {e' : κ → ℕ} (fN : N ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i)
    (fM : M ≃ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ e' j) {g : N →ₗ[R] M} (hg : Function.Injective g)
    (k : ℕ) : #{i | k < e i} ≤ #{j | k < e' j} := by
  have hM : length R M ≠ ⊤ := by
    rw [fM.length_eq, length_pi_quotient_pow_maximalIdeal]
    exact ENat.natCast_ne_top _
  have h := length_pow_maximalIdeal_smul_top_quotient_smul_top_le_of_injective hg hM k
  rw [length_pow_maximalIdeal_smul_top_quotient_smul_top fN,
    length_pow_maximalIdeal_smul_top_quotient_smul_top fM] at h
  exact_mod_cast h

/-- With positive exponents for {lean}`N`, the column counts of
{name}`card_filter_lt_le_of_injective` compare at every threshold {lean}`a`, in the form
{lean}`#{i | a ≤ e i} ≤ #{j | a ≤ e' j}`. -/
private theorem card_filter_le_le_of_injective {N : Type*} [AddCommGroup N] [Module R N]
    {κ : Type*} [Fintype κ] {e' : κ → ℕ} (he : ∀ i, 0 < e i)
    (fN : N ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) (fM : M ≃ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ e' j)
    {g : N →ₗ[R] M} (hg : Function.Injective g) (a : ℕ) :
    #{i | a ≤ e i} ≤ #{j | a ≤ e' j} := by
  have h := card_filter_lt_le_of_injective fN fM hg
  rcases a with _ | k
  · calc #{i | 0 ≤ e i} = #{i | 0 < e i} := by simp [he]
      _ ≤ #{j | 0 < e' j} := h 0
      _ ≤ #{j | 0 ≤ e' j} := card_le_card (monotone_filter_right _ fun _ _ ↦ le_of_lt)
  · simpa only [Nat.add_one_le_iff] using h k

/-- *Elementary divisors grow along injections.* Let $`N \simeq \prod_i R / \mathfrak{m}^{e(i)}` and
$`M \simeq \prod_j R / \mathfrak{m}^{e'(j)}` be finitely generated torsion modules over a discrete
valuation ring, the exponents of {lean}`N` being positive. If {lean}`N` embeds in {lean}`M`, then
the summands of {lean}`N` inject into those of {lean}`M` with no smaller exponents: there is an
injection $`\sigma` with $`e(i) \le e'(\sigma(i))` for every $`i`. -/
theorem exists_injective_forall_le_of_injective {N : Type*} [AddCommGroup N] [Module R N]
    {ι κ : Type*} [Finite ι] [Finite κ] {e : ι → ℕ} {e' : κ → ℕ} (he : ∀ i, 0 < e i)
    (fN : N ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ e i) (fM : M ≃ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ e' j)
    {g : N →ₗ[R] M} (hg : Function.Injective g) :
    ∃ σ : ι → κ, Function.Injective σ ∧ ∀ i, e i ≤ e' (σ i) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  exact (Fintype.exists_injective_forall_le_iff_forall_card_le e e').mpr
    (card_filter_le_le_of_injective he fN fM hg)

/-- *Sorted elementary divisors grow along injections.* Let
$`N \simeq \prod_{i < s} R / \mathfrak{m}^{d(i)}` and
$`M \simeq \prod_{j < t} R / \mathfrak{m}^{d'(j)}` be finitely generated torsion modules over a
discrete valuation ring, with {lean}`d` and {lean}`d'` decreasing and {lean}`d` positive. If
{lean}`N` embeds in {lean}`M`, then $`s \le t` and $`d i \le d' i` for every $`i < s`: every index
$`i < s` is $`< t` and the {lean}`i`-th exponents compare. -/
theorem exists_lt_and_le_of_injective {N : Type*} [AddCommGroup N] [Module R N] {s t : ℕ}
    {d : Fin s → ℕ} {d' : Fin t → ℕ} (hd : Antitone d) (hd' : Antitone d') (hpos : ∀ i, 0 < d i)
    (fN : N ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ d i) (fM : M ≃ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ d' j)
    {g : N →ₗ[R] M} (hg : Function.Injective g) (i : Fin s) :
    ∃ hi : (i : ℕ) < t, d i ≤ d' ⟨i, hi⟩ :=
  Fin.exists_lt_and_le_of_forall_card_le hd hd' (card_filter_le_le_of_injective hpos fN fM hg) i

/-- *Uniqueness of elementary divisors over a discrete valuation ring.* If the products
$`\prod_i R / \mathfrak{m}^{e(i)}` and $`\prod_j R / \mathfrak{m}^{e'(j)}` are isomorphic, all
exponents being positive and the first index type finite, then the exponents agree after a bijection
of the index types. -/
theorem exists_equiv_of_linearEquiv_pi_quotient_pow {ι κ : Type*} [Finite ι] {e : ι → ℕ}
    {e' : κ → ℕ} (he : ∀ i, 0 < e i) (he' : ∀ j, 0 < e' j)
    (f : (∀ i, R ⧸ maximalIdeal R ^ e i) ≃ₗ[R] ∀ j, R ⧸ maximalIdeal R ^ e' j) :
    ∃ σ : ι ≃ κ, ∀ i, e i = e' (σ i) := by
  classical
  let := Fintype.ofFinite ι
  have : Finite κ := by
    -- Each factor maps onto `R ⧸ 𝔪`, so an infinite `κ` would give the product infinite length.
    by_contra hκ
    rw [not_finite_iff_infinite] at hκ
    have hsurj : Function.Surjective (LinearMap.pi fun j ↦ (Submodule.factor
        (Ideal.pow_le_self (he' j).ne' : maximalIdeal R ^ e' j ≤ maximalIdeal R)).comp
          (LinearMap.proj j) : (∀ j, R ⧸ maximalIdeal R ^ e' j) →ₗ[R] κ → R ⧸ maximalIdeal R) :=
      fun y ↦ ⟨fun j ↦ Submodule.Quotient.mk (Quotient.out (y j)), funext fun j ↦ by simp⟩
    have hle := length_le_of_surjective _ hsurj
    rw [length_pi, ENat.card_eq_top_of_infinite, Ideal.length_quotient_eq_one, mul_one, top_le_iff,
      ← f.length_eq, length_pi_quotient_pow_maximalIdeal] at hle
    exact ENat.natCast_ne_top _ hle
  let := Fintype.ofFinite κ
  refine Fintype.exists_equiv_of_forall_sum_min_eq he he' fun k ↦ ?_
  have h := length_quotient_pow_maximalIdeal_smul_top (LinearEquiv.refl R _) (e := e) k
  rw [length_quotient_pow_maximalIdeal_smul_top f k] at h
  exact_mod_cast h.symm

end TauCeti.IsDiscreteValuationRing
