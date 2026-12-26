/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Order.Filter.AtTopBot.Parity
import TauCeti.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Topology.Algebra.InfiniteSum.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Reindexing infinite products and sums between the integers and natural numbers

This file supplements Mathlib's results on infinite products and sums over $`\mathbb{N}` and
$`\mathbb{Z}` with a reindexing lemma for an integer-indexed family whose support is bounded below,
with reindexing lemmas for the tails $`\prod_{m > n} f m` and $`\sum_{m > n} f m`, with the grouping
of a product or sum indexed by $`\mathbb{Z}` or $`\mathbb{N}` into blocks of $`M` consecutive terms,
and with the splitting of a multipliable or summable integer-indexed family into its residue classes
modulo $`M`. It also identifies limits of one-sided partial products or sums
$`\prod_{a < j \le c} f j` and $`\prod_{c < j \le b} f j` with partial products or sums over
$`\mathbb{N}`, and passes from paired partial products or sums over $`\mathbb{N}` to ordinary ones.

## Main results

* {forward}`TauCeti.hasProd_int_iff_natCast_sub`, {forward}`TauCeti.hasSum_int_iff_natCast_sub`:
  reindex a family supported in $`[-k, \infty)` by $`n \mapsto n - k`.
* {forward}`TauCeti.hasSum_mul_zpow_natCast_sub_iff`: move an integer-power shift between the
  summands and their sum in a division semiring with continuous right multiplication, for any
  summation filter on $`\mathbb{N}`.
* {forward}`TauCeti.hasProd_conditional_nat_iff`, {forward}`TauCeti.hasSum_conditional_nat_iff`,
  {forward}`TauCeti.multipliable_conditional_nat_iff`,
  {forward}`TauCeti.summable_conditional_nat_iff`: a sequence is multipliable (summable) for
  {lean}`SummationFilter.conditional ℕ` exactly when its partial products (sums) over
  {forward_lean}`Finset.range N` converge, with the same limit.
* {forward}`TauCeti.tprod_Ioi_eq_tprod_nat_add`, {forward}`TauCeti.tsum_Ioi_eq_tsum_nat_add`: the
  tail $`\prod_{m > n} f m` ($`\sum_{m > n} f m`) is the product (sum) of the family shifted by
  $`n + 1`.
* {forward}`HasProd.prod_fin_mul_add`, {forward}`HasSum.sum_fin_mul_add`: a family on $`\mathbb{Z}`
  has the same product (sum) as its products (sums) over the blocks $`q \cdot M + r`, $`r < M`.
* {forward}`HasProd.prod_fin_mul_add_nat`, {forward}`HasSum.sum_fin_mul_add_nat`: the same grouping
  into blocks $`n \cdot M + r`, $`r < M`, for a product or sum over the natural numbers.
* {forward}`HasProd.prod_zmod_val_sub`, {forward}`HasSum.sum_zmod_val_sub`: the same on
  $`\mathbb{Z}`, with the blocks $`r - N \cdot y` indexed by the least nonnegative representatives
  $`r` of the residues modulo $`N`.
* {forward}`TauCeti.hasProd_int_of_fin_mul_add`, {forward}`TauCeti.hasSum_int_of_fin_mul_add`,
  {forward}`TauCeti.hasProd_int_of_zmod_mul_add`, {forward}`TauCeti.hasSum_int_of_zmod_mul_add`,
  {forward}`TauCeti.tprod_int_eq_prod_fin_tprod`, {forward}`TauCeti.tsum_int_eq_sum_fin_tsum`,
  {forward}`TauCeti.tprod_int_eq_prod_zmod_tprod`, {forward}`TauCeti.tsum_int_eq_sum_zmod_tsum`:
  reassemble and split an integer-indexed family into its residue classes modulo $`M` (indexed by
  {forward_lean}`Fin M` or {forward_lean}`ZMod M`) in a commutative monoid with continuous
  multiplication (addition), given convergence on each residue class. The identities for
  {name}`tprod` and {name}`tsum` also assume a Hausdorff topology.
* {forward}`Multipliable.tprod_int_eq_prod_fin_tprod`, {forward}`Summable.tsum_int_eq_sum_fin_tsum`,
  {forward}`Multipliable.tprod_int_eq_prod_zmod_tprod`,
  {forward}`Summable.tsum_int_eq_sum_zmod_tsum`: the corollaries for a single multipliable
  (summable) family in a complete uniform group.
* {forward}`TauCeti.tendsto_prod_Ioc_atBot_iff`, {forward}`TauCeti.tendsto_sum_Ioc_atBot_iff`,
  {forward}`TauCeti.tendsto_prod_Ioc_atTop_iff`, {forward}`TauCeti.tendsto_sum_Ioc_atTop_iff`,
  {forward}`HasProd.tendsto_prod_Ioc_atBot`, {forward}`HasSum.tendsto_sum_Ioc_atBot`,
  {forward}`HasProd.tendsto_prod_Ioc_atTop`, {forward}`HasSum.tendsto_sum_Ioc_atTop`: the partial
  products (sums) over {forward_lean}`Finset.Ioc (a : ℤ) (c : ℤ)` as $`a \to -\infty`, respectively
  {forward_lean}`Finset.Ioc (c : ℤ) (b : ℤ)` as $`b \to \infty`, converge to $`w` if and only if the
  partial products (sums) over $`k < n` of $`f(c - k)`, respectively $`f(c + k + 1)`, do, with
  corollaries for unconditionally convergent products (sums).
* {forward}`TauCeti.prod_Ioc_le_tprod_sub`, {forward}`TauCeti.sum_Ioc_le_tsum_sub`: in an ordered
  monoid, the product (sum) over the window $`a < j \le c` is at most the infinite product (sum) of
  $`f(c - k)` over $`k \in \mathbb{N}` when the factors (terms) at times $`\le a` are at least $`1`
  (nonnegative).
* {forward}`Filter.Tendsto.prod_range_of_even_mul_odd`,
  {forward}`Filter.Tendsto.sum_range_of_even_add_odd`: if the partial products (sums) of the paired
  terms $`f(2n) \cdot f(2n + 1)` ($`f(2n) + f(2n + 1)`) tend to $`a` and the even terms $`f(2n)`
  tend to $`1` ($`0`), then the partial products (sums) over {forward_lean}`Finset.range N` tend to
  $`a`. It is adapted from a lemma on even and odd partial sums in the file
  DLMF/Gamma/RationalSeries.lean of B. Braams,
  [bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF),
  {url}`https://github.com/bjbraams/lean-DLMF`.
* {forward}`Summable.hasSum_int_sub_sub_one`: a summable family of differences $`g(j) - g(j - 1)`
  over $`\mathbb{Z}` telescopes to the difference of the limits of $`g` at $`+\infty` and
  $`-\infty`; {forward}`Summable.hasSum_int_add_one_sub` is the same for the forward differences
  $`g(j + 1) - g(j)`.
* {forward}`TauCeti.exists_tendsto_atTop_of_summable_add_one_sub`: in a complete uniform additive
  group, a family over $`\mathbb{Z}` with summable forward differences converges at $`+\infty`.
-/

public section

namespace TauCeti

/-- A product over the integers whose factors equal $`1` below $`-k` can be reindexed over the
natural numbers by $`n \mapsto n - k`. -/
@[to_additive /-- A sum over the integers whose terms vanish below $`-k` can be reindexed over the
natural numbers by $`n \mapsto n - k`. -/]
theorem hasProd_int_iff_natCast_sub {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {k : ℤ} {f : ℤ → E} (hf : ∀ j < -k, f j = 1) {s : E} :
    HasProd f s ↔ HasProd (fun n : ℕ ↦ f ((n : ℤ) - k)) s := by
  have hg : Function.Injective (fun n : ℕ ↦ (n : ℤ) - k) := fun m n hmn ↦ by dsimp at hmn; omega
  have hoff : ∀ j ∉ Set.range (fun n : ℕ ↦ (n : ℤ) - k), f j = 1 := fun j hj ↦
    hf j (by by_contra hjlt; exact hj ⟨(j + k).toNat, by dsimp; omega⟩)
  simpa only [Function.comp_def] using (hg.hasProd_iff hoff).symm

/-- Multiplication on the right by $`q^k` converts a sum with powers $`q^{n - k}` into one with
powers $`q^n`. -/
theorem hasSum_mul_zpow_natCast_sub_iff {K : Type*} [DivisionSemiring K] [TopologicalSpace K]
    [ContinuousConstSMul Kᵐᵒᵖ K] {L : SummationFilter ℕ} {a : ℕ → K} {q s : K}
    (hq : q ≠ 0) (k : ℤ) :
    HasSum (fun n : ℕ ↦ a n * q ^ ((n : ℤ) - k)) s L ↔
      HasSum (fun n : ℕ ↦ a n * q ^ n) (s * q ^ k) L := by
  have hpow (n : ℕ) : a n * q ^ ((n : ℤ) - k) * q ^ k = a n * q ^ n := by
    rw [mul_assoc, ← zpow_add₀ hq, sub_add_cancel, zpow_natCast]
  have hu : IsUnit (q ^ k) := isUnit_iff_ne_zero.mpr (zpow_ne_zero k hq)
  rw [← hu.hasSum_mul_right_iff]
  simp only [hpow]

/-- A sequence has conditional product {lean}`a` exactly when its partial products
$`\prod_{n < N} f n` tend to {lean}`a`. -/
@[to_additive /-- A sequence has conditional sum {lean}`a` exactly when its partial sums
$`\sum_{n < N} f n` tend to {lean}`a`. -/]
theorem hasProd_conditional_nat_iff {α : Type*} [CommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} {a : α} : HasProd f a (SummationFilter.conditional ℕ) ↔
      Filter.Tendsto (fun N ↦ ∏ n ∈ Finset.range N, f n) Filter.atTop (nhds a) := by
  rw [HasProd, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff,
    Function.comp_def]

/-- A sequence is conditionally multipliable exactly when its partial products $`\prod_{n < N} f n`
converge. -/
@[to_additive /-- A sequence is conditionally summable exactly when its partial sums
$`\sum_{n < N} f n` converge. -/]
theorem multipliable_conditional_nat_iff {α : Type*} [CommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} : Multipliable f (SummationFilter.conditional ℕ) ↔
      ∃ a, Filter.Tendsto (fun N ↦ ∏ n ∈ Finset.range N, f n) Filter.atTop (nhds a) :=
  exists_congr fun _ ↦ hasProd_conditional_nat_iff

/-- A product over the natural numbers greater than {lean}`n` is the product of the family shifted
by $`n + 1`. -/
@[to_additive /-- A sum over the natural numbers greater than {lean}`n` is the sum of the family
shifted by $`n + 1`. -/]
theorem tprod_Ioi_eq_tprod_nat_add {α : Type*} [CommMonoid α] [TopologicalSpace α]
    (f : ℕ → α) (n : ℕ) : ∏' m : Set.Ioi n, f m = ∏' j, f (j + (n + 1)) := by
  have hrange : Set.range (fun j : ℕ ↦ j + (n + 1)) = Set.Ioi n := by
    simpa [Set.Ici_add_one_eq_Ioi] using Set.range_add_eq_image_Ici (f := id) (k := n + 1)
  rw [← hrange, tprod_range f (add_left_injective (n + 1))]

end TauCeti

section ResidueClasses

/-- *A product over the integers grouped into blocks of {lean}`M` consecutive factors*: if {lean}`f`
has product {lean}`a`, then so does the family of block products
$`q \mapsto \prod_{r < M} f(q \cdot M + r)`. -/
@[to_additive sum_fin_mul_add /-- *A sum over the integers grouped into blocks of {lean}`M`
consecutive terms*: if {lean}`f` has sum {lean}`a`, then so does the family of block sums
$`q \mapsto \sum_{r < M} f(q \cdot M + r)`. -/]
theorem HasProd.prod_fin_mul_add {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (hf : HasProd f a) (M : ℕ) [NeZero M] :
    HasProd (fun q : ℤ ↦ ∏ r : Fin M, f (q * M + r)) a := by
  simpa [Function.comp_def] using
    ((Int.divModEquiv M).symm.hasProd_iff.mpr hf).prod_fiberwise_of_fintype

/-- *A product over the natural numbers grouped into blocks of {lean}`M` consecutive factors*: if
{lean}`f` has product {lean}`a`, then so does the family of block products
$`n \mapsto \prod_{r < M} f(n \cdot M + r)`. -/
@[to_additive sum_fin_mul_add_nat /-- *A sum over the natural numbers grouped into blocks of
{lean}`M` consecutive terms*: if {lean}`f` has sum {lean}`a`, then so does the family of block sums
$`n \mapsto \sum_{r < M} f(n \cdot M + r)`. -/]
theorem HasProd.prod_fin_mul_add_nat {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {f : ℕ → E} {a : E} (hf : HasProd f a) (M : ℕ) [NeZero M] :
    HasProd (fun n : ℕ ↦ ∏ r : Fin M, f (n * M + r)) a := by
  simpa [Function.comp_def] using
    ((Nat.divModEquiv M).symm.hasProd_iff.mpr hf).prod_fiberwise_of_fintype

/-- *A product over the integers grouped into blocks of {lean}`N` consecutive factors*: if {lean}`f`
has product {lean}`a`, then so does the family of block products
$`y \mapsto \prod_r f(r - N \cdot y)`, where $`r` runs over the least nonnegative representatives of
the residues modulo {lean}`N`. -/
@[to_additive /-- *A sum over the integers grouped into blocks of {lean}`N` consecutive terms*: if
{lean}`f` has sum {lean}`a`, then so does the family of block sums
$`y \mapsto \sum_r f(r - N \cdot y)`, where $`r` runs over the least nonnegative representatives of
the residues modulo {lean}`N`. -/]
theorem HasProd.prod_zmod_val_sub {E : Type*} [CommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (hf : HasProd f a) (N : ℕ) [NeZero N] :
    HasProd (fun y : ℤ ↦ ∏ r : ZMod N, f ((r.val : ℤ) - N * y)) a := by
  refine ((Equiv.neg ℤ).hasProd_iff.mpr (hf.prod_fin_mul_add N)).congr_fun fun y ↦ ?_
  rw [Function.comp_apply, Equiv.neg_apply, ← (ZMod.finEquiv N).toEquiv.prod_comp]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp [ZMod.val_natCast_of_lt r.isLt, sub_eq_neg_add, mul_comm]

/-- *Reassembling a product over the integers from its residue classes modulo {lean}`M`*: if each
residue class $`q \mapsto f(q \cdot M + r)` has product $`g(r)`, then {lean}`f` has product
{lean}`∏ r : Fin M, g r`. -/
@[to_additive hasSum_int_of_fin_mul_add /-- *Reassembling a sum over the integers from its residue
classes modulo {lean}`M`*: if each residue class $`q \mapsto f(q \cdot M + r)` has sum $`g(r)`, then
{lean}`f` has sum {lean}`∑ r : Fin M, g r`. -/]
theorem TauCeti.hasProd_int_of_fin_mul_add {E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] {f : ℤ → E} {M : ℕ} [NeZero M] {g : Fin M → E}
    (hf : ∀ r : Fin M, HasProd (fun q : ℤ ↦ f (q * M + r)) (g r)) :
    HasProd f (∏ r : Fin M, g r) := by
  rw [← (Int.divModEquiv M).symm.hasProd_iff]
  have hfiber (r : Fin M) :
      HasProd (fun p : ℤ × Fin M ↦ if p.2 = r then f (p.1 * M + p.2) else 1) (g r) := by
    have hoff : ∀ p ∉ Set.range (fun q : ℤ ↦ (q, r)),
        (if p.2 = r then f (p.1 * M + p.2) else 1) = 1 := by
      rw [← Set.preimage_snd_singleton_eq_range]
      exact fun p hp ↦ ite_eq_right hp
    exact ((Prod.mk_left_injective r).hasProd_iff hoff).1 (by simpa [Function.comp_def] using hf r)
  convert hasProd_prod (s := Finset.univ) fun r _ ↦ hfiber r using 1
  ext ⟨q, r⟩
  simp

/-- Reassemble a product over the integers from prescribed products on the residue classes
$`q \mapsto q \cdot M + \operatorname{val}(r)`, without assuming uniqueness of limits. -/
@[to_additive hasSum_int_of_zmod_mul_add /-- Reassemble a sum over the integers from prescribed sums
on the residue classes $`q \mapsto q \cdot M + \operatorname{val}(r)`, without assuming uniqueness
of limits. -/]
theorem TauCeti.hasProd_int_of_zmod_mul_add {E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] {f : ℤ → E} {M : ℕ} [NeZero M] {g : ZMod M → E}
    (hf : ∀ r : ZMod M, HasProd (fun q : ℤ ↦ f (q * M + r.val)) (g r)) :
    HasProd f (∏ r : ZMod M, g r) := by
  rw [← (ZMod.finEquiv M).toEquiv.prod_comp]
  apply TauCeti.hasProd_int_of_fin_mul_add
  intro r
  simpa [ZMod.val_natCast_of_lt r.isLt] using hf (ZMod.finEquiv M r)

/-- *A product over the integers splits into its residue classes modulo {lean}`M`*: if each residue
class $`q \mapsto f(q \cdot M + r)` is multipliable, then
{lean}`∏' n, f n = ∏ r : Fin M, ∏' q, f (q * M + r)`. -/
@[to_additive /-- *A sum over the integers splits into its residue classes modulo {lean}`M`*: if
each residue class $`q \mapsto f(q \cdot M + r)` is summable, then
{lean}`∑' n, f n = ∑ r : Fin M, ∑' q, f (q * M + r)`. -/]
theorem TauCeti.tprod_int_eq_prod_fin_tprod {E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] [T2Space E] {f : ℤ → E} {M : ℕ} [NeZero M]
    (hf : ∀ r : Fin M, Multipliable fun q : ℤ ↦ f (q * M + r)) :
    ∏' n, f n = ∏ r : Fin M, ∏' q : ℤ, f (q * M + r) :=
  (hasProd_int_of_fin_mul_add fun r ↦ (hf r).hasProd).tprod_eq

/-- A product over the integers whose residue classes modulo {lean}`M` are each multipliable splits
into products over {lean}`ZMod M`, sampled at $`q \cdot M + \operatorname{val}(r)`. -/
@[to_additive /-- A series over the integers whose residue classes modulo {lean}`M` are each
summable splits into sums over {lean}`ZMod M`, sampled at $`q \cdot M + \operatorname{val}(r)`. -/]
theorem TauCeti.tprod_int_eq_prod_zmod_tprod {E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] [T2Space E] {f : ℤ → E} {M : ℕ} [NeZero M]
    (hf : ∀ r : ZMod M, Multipliable fun q : ℤ ↦ f (q * M + r.val)) :
    ∏' n, f n = ∏ r : ZMod M, ∏' q : ℤ, f (q * M + r.val) :=
  (hasProd_int_of_zmod_mul_add fun r ↦ (hf r).hasProd).tprod_eq

/-- *A product over the integers splits into its residue classes modulo {lean}`M`*: for a
multipliable family in a complete uniform group,
$`\prod_{n \in \mathbb{Z}} f(n) = \prod_{r < M} \prod_{q \in \mathbb{Z}} f(q \cdot M + r)`. -/
@[to_additive /-- *A sum over the integers splits into its residue classes modulo {lean}`M`*: for a
summable family in a complete uniform group,
$`\sum_{n \in \mathbb{Z}} f(n) = \sum_{r < M} \sum_{q \in \mathbb{Z}} f(q \cdot M + r)`. -/]
theorem Multipliable.tprod_int_eq_prod_fin_tprod {E : Type*} [CommGroup E] [UniformSpace E]
    [IsUniformGroup E] [CompleteSpace E] [T0Space E] {f : ℤ → E} (hf : Multipliable f) (M : ℕ)
    [NeZero M] :
    ∏' n, f n = ∏ r : Fin M, ∏' q : ℤ, f (q * M + r) :=
  TauCeti.tprod_int_eq_prod_fin_tprod fun _ ↦
    hf.comp_injective fun _ _ h ↦ by simpa [NeZero.ne M] using h

/-- A multipliable integer-indexed product in a complete uniform group splits into products over the
classes of {lean}`ZMod M`, sampled at $`q \cdot M + \operatorname{val}(r)` for each residue $`r`. -/
@[to_additive /-- A summable integer-indexed series in a complete uniform group splits into sums
over the classes of {lean}`ZMod M`, sampled at $`q \cdot M + \operatorname{val}(r)` for each residue
$`r`. -/]
theorem Multipliable.tprod_int_eq_prod_zmod_tprod {E : Type*} [CommGroup E] [UniformSpace E]
    [IsUniformGroup E] [CompleteSpace E] [T0Space E] {f : ℤ → E} (hf : Multipliable f) (M : ℕ)
    [NeZero M] :
    ∏' n, f n = ∏ r : ZMod M, ∏' q : ℤ, f (q * M + r.val) :=
  TauCeti.tprod_int_eq_prod_zmod_tprod fun _ ↦
    hf.comp_injective fun _ _ h ↦ by simpa [NeZero.ne M] using h

end ResidueClasses

section PartialSums

open Filter Topology

/-- *Partial products over left-infinite integer intervals.* The partial products
$`\prod_{a < j \le c} f j` converge to {lean}`w` as $`a \to -\infty` if and only if the partial
products $`\prod_{k < n} f (c - k)` converge to {lean}`w` as $`n \to \infty`. -/
@[to_additive /-- *Partial sums over left-infinite integer intervals.* The partial sums
$`\sum_{a < j \le c} f j` converge to {lean}`w` as $`a \to -\infty` if and only if the partial sums
$`\sum_{k < n} f (c - k)` converge to {lean}`w` as $`n \to \infty`. -/]
theorem TauCeti.tendsto_prod_Ioc_atBot_iff {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {c : ℤ} {w : M} :
    Tendsto (fun a : ℤ ↦ ∏ j ∈ Finset.Ioc a c, f j) atBot (𝓝 w) ↔
      Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, f (c - k)) atTop (𝓝 w) := by
  rw [← (OrderIso.addLeft c).map_atBot, ← map_neg_atTop, ← Nat.map_cast_int_atTop,
    Filter.map_map, Filter.map_map, tendsto_map'_iff]
  simp only [Function.comp_def, OrderIso.addLeft_apply, ← sub_eq_add_neg,
    Finset.prod_Ioc_sub_eq_prod_range]

/-- *Partial products over right-infinite integer intervals.* The partial products
$`\prod_{c < j \le b} f j` converge to {lean}`w` as $`b \to \infty` if and only if the partial
products $`\prod_{k < n} f (c + k + 1)` converge to {lean}`w` as $`n \to \infty`. -/
@[to_additive /-- *Partial sums over right-infinite integer intervals.* The partial sums
$`\sum_{c < j \le b} f j` converge to {lean}`w` as $`b \to \infty` if and only if the partial sums
$`\sum_{k < n} f (c + k + 1)` converge to {lean}`w` as $`n \to \infty`. -/]
theorem TauCeti.tendsto_prod_Ioc_atTop_iff {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {c : ℤ} {w : M} :
    Tendsto (fun b : ℤ ↦ ∏ j ∈ Finset.Ioc c b, f j) atTop (𝓝 w) ↔
      Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, f (c + k + 1)) atTop (𝓝 w) := by
  rw [← (OrderIso.addLeft c).map_atTop, ← Nat.map_cast_int_atTop, Filter.map_map,
    tendsto_map'_iff]
  simp only [Function.comp_def, OrderIso.addLeft_apply, Finset.prod_Ioc_add_eq_prod_range]

/-- *Partial products over left-infinite integer intervals from an infinite product.* If
$`\prod_k f(c - k)` converges to {lean}`w` over $`k \in \mathbb{N}`, then the partial products
$`\prod_{a < j \le c} f j` converge to {lean}`w` as $`a \to -\infty`. -/
@[to_additive /-- *Partial sums over left-infinite integer intervals from an infinite sum.* If
$`\sum_k f(c - k)` converges to {lean}`w` over $`k \in \mathbb{N}`, then the partial sums
$`\sum_{a < j \le c} f j` converge to {lean}`w` as $`a \to -\infty`. -/]
theorem HasProd.tendsto_prod_Ioc_atBot {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {c : ℤ} {w : M} (hf : HasProd (fun k : ℕ ↦ f (c - k)) w) :
    Tendsto (fun a : ℤ ↦ ∏ j ∈ Finset.Ioc a c, f j) atBot (𝓝 w) :=
  TauCeti.tendsto_prod_Ioc_atBot_iff.2 hf.tendsto_prod_nat

/-- *Partial products over right-infinite integer intervals from an infinite product.* If
$`\prod_k f(c + k + 1)` converges to {lean}`w` over $`k \in \mathbb{N}`, then the partial products
$`\prod_{c < j \le b} f j` converge to {lean}`w` as $`b \to \infty`. -/
@[to_additive /-- *Partial sums over right-infinite integer intervals from an infinite sum.* If
$`\sum_k f(c + k + 1)` converges to {lean}`w` over $`k \in \mathbb{N}`, then the partial sums
$`\sum_{c < j \le b} f j` converge to {lean}`w` as $`b \to \infty`. -/]
theorem HasProd.tendsto_prod_Ioc_atTop {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {f : ℤ → M} {c : ℤ} {w : M} (hf : HasProd (fun k : ℕ ↦ f (c + k + 1)) w) :
    Tendsto (fun b : ℤ ↦ ∏ j ∈ Finset.Ioc c b, f j) atTop (𝓝 w) :=
  TauCeti.tendsto_prod_Ioc_atTop_iff.2 hf.tendsto_prod_nat

/-- *A finite window of a product over past times.* The product of $`f(j)` over $`a < j \le c` is at
most the infinite product of $`f(c - k)` over $`k \in \mathbb{N}`, when the factors at times
$`c - k \le a` are at least $`1`. -/
@[to_additive /-- *A finite window of a sum over past times.* The sum of $`f(j)` over $`a < j \le c`
is at most the infinite sum of $`f(c - k)` over $`k \in \mathbb{N}`, when the terms at times
$`c - k \le a` are nonnegative. -/]
theorem TauCeti.prod_Ioc_le_tprod_sub {M : Type*} [CommMonoid M] [Preorder M]
    [IsOrderedMonoid M] [TopologicalSpace M] [OrderClosedTopology M] {f : ℤ → M} {a c : ℤ}
    (hf : ∀ k : ℕ, c - k ≤ a → 1 ≤ f (c - k)) (hm : Multipliable fun k : ℕ ↦ f (c - k)) :
    ∏ j ∈ Finset.Ioc a c, f j ≤ ∏' k : ℕ, f (c - k) := by
  rw [show Finset.Ioc a c = Finset.Ioc (c - ((c - a).toNat : ℕ)) c by ext; simp; omega,
    Finset.prod_Ioc_sub_eq_prod_range]
  exact hm.prod_le_tprod _ fun k hk ↦ hf k (by simp only [Finset.mem_range] at hk; omega)

end PartialSums

section PairedPartialSums

open Filter Topology

/-- *Partial products from paired factors.* If the partial products of consecutive pairs
$`f(2n) \cdot f(2n + 1)` tend to {lean}`a` and the even factors $`f(2n)` tend to $`1`, then the
partial products $`\prod_{k < N} f k` tend to {lean}`a`. The family {lean}`f` itself need not be
multipliable.

Adapted from a lemma on even and odd partial sums in the file DLMF/Gamma/RationalSeries.lean of B.
Braams, [bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF),
{url}`https://github.com/bjbraams/lean-DLMF`. -/
@[to_additive /-- *Partial sums from paired terms.* If the partial sums of consecutive pairs
$`f(2n) + f(2n + 1)` tend to {lean}`a` and the even terms $`f(2n)` tend to $`0`, then the
partial sums $`\sum_{k < N} f k` tend to {lean}`a`. The family {lean}`f` itself need not be
summable, as for an alternating series.

Adapted from a lemma on even and odd partial sums in the file DLMF/Gamma/RationalSeries.lean of B.
Braams, [bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF),
{url}`https://github.com/bjbraams/lean-DLMF`. -/]
theorem Filter.Tendsto.prod_range_of_even_mul_odd {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {f : ℕ → M} {a : M}
    (h : Tendsto (fun n ↦ ∏ m ∈ Finset.range n, (f (2 * m) * f (2 * m + 1))) atTop (𝓝 a))
    (hf : Tendsto (fun n ↦ f (2 * n)) atTop (𝓝 1)) :
    Tendsto (fun N ↦ ∏ k ∈ Finset.range N, f k) atTop (𝓝 a) := by
  have h0 : Tendsto (fun n ↦ ∏ k ∈ Finset.range (2 * n), f k) atTop (𝓝 a) := by
    simpa only [Finset.prod_range_two_mul, Finset.prod_mul_distrib] using h
  have h1 : Tendsto (fun n ↦ ∏ k ∈ Finset.range (2 * n + 1), f k) atTop (𝓝 a) := by
    simpa only [Finset.prod_range_succ, mul_one] using h0.mul hf
  exact TauCeti.tendsto_of_tendsto_two_mul_of_tendsto_two_mul_add_one h0 h1

end PairedPartialSums

section Telescoping

open Filter Topology

/-- *A telescoping sum over the integers.* If the differences $`g(j) - g(j - 1)` of a family
{lean}`g` indexed by $`\mathbb{Z}` are summable, and {lean}`g` tends to {lean}`a` at $`+\infty` and
to {lean}`b` at $`-\infty`, then they sum to $`a - b`. Summability of the differences is needed: the
symmetric partial sums of $`g j = (-1)^j / (|j| + 1)` telescope, while the differences are not
summable. -/
theorem Summable.hasSum_int_sub_sub_one {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {g : ℤ → G} {a b : G}
    (hg : Summable fun j ↦ g j - g (j - 1)) (ha : Tendsto g atTop (𝓝 a))
    (hb : Tendsto g atBot (𝓝 b)) : HasSum (fun j ↦ g j - g (j - 1)) (a - b) := by
  have hsum (N : ℕ) : ∑ j ∈ Finset.Ico (-N : ℤ) N, (g j - g (j - 1)) =
      g (N - 1) - g (-N - 1) := by
    simpa only [neg_sub_neg, add_sub_cancel_right] using
      Finset.sum_Ico_int_sub N (fun j ↦ -g (j - 1))
  have h₁ : Tendsto (fun N : ℕ ↦ g (N - 1) - g (-N - 1)) atTop
      (𝓝 (∑' j, (g j - g (j - 1)))) :=
    (hg.hasSum.comp Finset.tendsto_Ico_neg).congr hsum
  have hp : Tendsto (fun N : ℕ ↦ (N : ℤ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun N : ℕ ↦ -(N : ℤ) - 1) atTop atBot :=
    tendsto_atBot_add_const_right _ (-1)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h₂ : Tendsto (fun N : ℕ ↦ g (N - 1) - g (-N - 1)) atTop (𝓝 (a - b)) :=
    (ha.comp hp).sub (hb.comp hm)
  -- The two limits of the symmetric partial sums are inseparable, so they have the same
  -- neighbourhoods; `HasSum` is convergence of the finite partial sums to the given point.
  have h := tendsto_nhds_unique_inseparable h₁ h₂
  have hs := hg.hasSum
  rwa [HasSum, h.nhds_eq] at hs

/-- *A telescoping sum over the integers, forward differences.* If the differences
$`g(j + 1) - g(j)` of a family {lean}`g` indexed by $`\mathbb{Z}` are summable, and {lean}`g` tends
to {lean}`a` at $`+\infty` and to {lean}`b` at $`-\infty`, then they sum to $`a - b`. -/
theorem Summable.hasSum_int_add_one_sub {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {g : ℤ → G} {a b : G}
    (hg : Summable fun j ↦ g (j + 1) - g j) (ha : Tendsto g atTop (𝓝 a))
    (hb : Tendsto g atBot (𝓝 b)) : HasSum (fun j ↦ g (j + 1) - g j) (a - b) := by
  -- apply the backward-difference form to the shifted family `j ↦ g (j + 1)`
  have h := (hg.congr fun j ↦ by rw [sub_add_cancel]).hasSum_int_sub_sub_one
    (g := fun j ↦ g (j + 1))
    (ha.comp (tendsto_atTop_add_const_right _ _ tendsto_id))
    (hb.comp (tendsto_atBot_add_const_right _ _ tendsto_id))
  simpa only [sub_add_cancel] using h

/-- In a complete uniform additive group, a family {lean}`v` indexed by $`\mathbb{Z}` whose forward
differences $`v(j + 1) - v(j)` are summable converges at $`+\infty`:
$`v N = v 0 + \sum_{n < N} (v (n + 1) - v n)`. -/
theorem TauCeti.exists_tendsto_atTop_of_summable_add_one_sub {G : Type*} [AddCommGroup G]
    [UniformSpace G] [IsUniformAddGroup G] [CompleteSpace G] {v : ℤ → G}
    (hv : Summable fun j ↦ v (j + 1) - v j) : ∃ b, Tendsto v atTop (𝓝 b) := by
  have hn : Summable fun n : ℕ ↦ v (n + 1) - v n := hv.comp_injective Nat.cast_injective
  have hlim : Tendsto (fun N : ℕ ↦ v N) atTop (𝓝 (v 0 + ∑' n : ℕ, (v (n + 1) - v n))) := by
    refine (tendsto_const_nhds.add hn.hasSum.tendsto_sum_nat).congr fun N ↦ ?_
    have h := Finset.sum_range_sub (fun n : ℕ ↦ v n) N
    push_cast at h
    rw [h, add_sub_cancel]
  exact ⟨_, by rwa [← Nat.map_cast_int_atTop, tendsto_map'_iff]⟩

end Telescoping
