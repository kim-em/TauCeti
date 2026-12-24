/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CoboundaryExpansion.CrossDegree.Cochain
public import TauCeti.Combinatorics.CoboundaryExpansion.Replication
import scripts.DocRoles

set_option doc.verso true

/-!
# Cross-degree replication and {lean}`Fin 4` seed evaluations

This file develops balanced cluster replication and {lean}`Fin 4` three-transposition evaluations
for cross-degree cochain distances ({name}`TauCeti.Cochain`) and arbitrary-vertex-type pullbacks
({name}`Equiv`):

* *Cochain cluster replication and {lean}`Fin 4` seeds*
  ({forward}`TauCeti.Cochain.costErr_replicate`, {forward}`TauCeti.Cochain.ciInf_costErr_replicate`,
  {forward}`TauCeti.Cochain.card_sq_mul_ciInf_costErr_le_replicate`,
  {forward}`TauCeti.Cochain.ciInf_costErr_replicate_eq`,
  {forward}`TauCeti.Cochain.gaugeDistErr_replicate_of_forall_le`,
  {forward}`TauCeti.Cochain.ciInf_costErr_fin_four_of_eq_setOf_isSwap`, and
  {forward}`TauCeti.Cochain.gaugeDistErr_fin_four_of_eq_setOf_isSwap`): replicating a cochain along
  {forward_lean}`V ×ₗ ι` adds
  $`\left(\operatorname{card}(V) \cdot \binom{\operatorname{card}(\iota)}{2}\right) \cdot \left(1 - \min(n, m) / \max(n, m)\right)`
  to $`\operatorname{card}(\iota)^2` times the base degree-$`m` infimum, multiplies
  {name}`TauCeti.Cochain.gaugeDistErr` by $`\operatorname{card}(\iota)^2` whenever
  {name}`TauCeti.Cochain.gaugeDistErr` is attained at degree $`n \ge 2`, and gives exact
  {name}`TauCeti.Cochain.gaugeDistErr` $`= 2` for normalised ($`\alpha 0 v = 1` for $`0 < v`)
  three-transposition cochains on {forward_lean (ns := TauCeti.TwoComplex)}`complete (Fin 4)`.
* *Arbitrary-vertex-type pullbacks and multiples of four*
  ({forward}`Equiv.ciInf_sum_filter_lt_distErr_prod`,
  {forward}`Equiv.ciInf₂_sum_filter_lt_distErr_prod_eq_card_sq_mul_ciInf_of_le_of_forall_le`,
  {forward}`Equiv.ciInf₂_sum_filter_lt_distErr_fin_four_prod_of_eq_setOf_isSwap`, and
  {forward}`TauCeti.exists_equiv_fin_four_prod_ciInf₂_sum_distErr_eq_card_sq_div_eight`): pulling
  the cluster replication of a skew-symmetric assignment on $`U` back along an arbitrary bijection
  $`e : V \simeq U \times \iota` (requiring neither order preservation of $`e` nor any order on
  $`\iota`) satisfies the same replication formulas and, for a normalised ($`\alpha 0 v = 1` for
  $`0 < v`) three-transposition seed on {lean}`Fin 4`, yields exact cross-degree infimum
  $`\operatorname{card}(V)^2 / 8` whenever $`4 \mid \operatorname{card}(V)`.

## References

* M. Chapman and A. Lubotzky, *Stability of homomorphisms, coverings and cocycles II: examples,
  applications and open problems*, arXiv:2311.06706v3, Section 3.
* J. Beasley, _The Permutation Coboundary Constant of the Complete Complex Is k/3 for Every k≥4_,
  version 7, Lemma 6 and Proposition 10.
-/

public section

open Finset

namespace TauCeti

open Equiv Equiv.Perm TwoComplex

namespace Cochain

section CochainReplication

variable {V ι : Type*} [Fintype V] [Fintype ι] [LinearOrder V] [LinearOrder ι] {n m : ℕ}

/-- Fixed-gauge {name}`costErr` formula for the balanced replication {lean}`α.replicate ι` on
{lean}`complete (V ×ₗ ι)` under linear orders on {lean}`V` and {lean}`ι`. -/
theorem costErr_replicate
    (α : Cochain (complete V) (Perm (Fin n))) (β : (V ×ₗ ι) → Perm (Fin m)) :
    (α.replicate ι).costErr β =
      ∑ p : (V ×ₗ ι) × (V ×ₗ ι) with p.1 < p.2,
        distErr (if (ofLex p.1).1 = (ofLex p.2).1 then 1 else α (ofLex p.1).1 (ofLex p.2).1)
          (β p.1 * (β p.2)⁻¹) := by
  rw [costErr_complete]
  refine sum_congr rfl fun p _ => ?_
  rw [replicate_apply]
  by_cases h : (ofLex p.1).1 = (ofLex p.2).1 <;> simp [h]

/-- Degree-{lean}`m` cross-degree cost infimum of {lean}`α.replicate ι` on
{lean}`complete (V ×ₗ ι)`. -/
theorem ciInf_costErr_replicate
    (α : Cochain (complete V) (Perm (Fin n))) (m : ℕ) :
    (⨅ β : (V ×ₗ ι) → Perm (Fin m), (α.replicate ι).costErr β) =
      (Fintype.card V * (Fintype.card ι).choose 2 : ℕ) * (1 - (min n m : ℝ) / max n m) +
        (Fintype.card ι : ℝ) ^ 2 * ⨅ β₀ : V → Perm (Fin m), α.costErr β₀ := by
  simp_rw [costErr_replicate, costErr_complete]
  exact ciInf_sum_distErr_lex (V := V) (ι := ι) α m

/-- Replication multiplies the degree-{lean}`m` {name}`costErr` infimum by at least
{lean}`Fintype.card ι ^ 2`. -/
theorem card_sq_mul_ciInf_costErr_le_replicate
    (α : Cochain (complete V) (Perm (Fin n))) (m : ℕ) :
    (Fintype.card ι : ℝ) ^ 2 * (⨅ β₀ : V → Perm (Fin m), α.costErr β₀) ≤
      ⨅ β : (V ×ₗ ι) → Perm (Fin m), (α.replicate ι).costErr β := by
  simp_rw [costErr_replicate, costErr_complete]
  exact card_sq_mul_ciInf_le_ciInf_sum_distErr_lex (V := V) (ι := ι) α m

/-- In equal nonzero degree {lean}`n`, balanced replication multiplies the {name}`costErr` infimum
by {lean}`Fintype.card ι ^ 2`. -/
theorem ciInf_costErr_replicate_eq [NeZero n]
    (α : Cochain (complete V) (Perm (Fin n))) :
    (⨅ β : (V ×ₗ ι) → Perm (Fin n), (α.replicate ι).costErr β) =
      (Fintype.card ι : ℝ) ^ 2 * ⨅ β₀ : V → Perm (Fin n), α.costErr β₀ := by
  simp_rw [costErr_replicate, costErr_complete]
  exact ciInf_sum_distErr_lex_eq_card_sq_mul_ciInf (V := V) (ι := ι) α

/-- Whenever a degree-{lean}`n` cochain ($`2 \le n`) on {lean}`complete V` attains its
{name}`gaugeDistErr` at its own degree {lean}`n`, its replication {lean}`α.replicate ι` also attains
{name}`gaugeDistErr` at degree {lean}`n`, with value multiplied by {lean}`Fintype.card ι ^ 2`. -/
theorem gaugeDistErr_replicate_of_forall_le
    (α : Cochain (complete V) (Perm (Fin n))) (hn : 2 ≤ n)
    (hmin : ∀ m : ℕ,
      (⨅ β₀ : V → Perm (Fin n), α.costErr β₀) ≤ ⨅ β₀ : V → Perm (Fin (m + 2)), α.costErr β₀) :
    (α.replicate ι).gaugeDistErr = (Fintype.card ι : ℝ) ^ 2 * α.gaugeDistErr := by
  have hα : α.gaugeDistErr = ⨅ β₀ : V → Perm (Fin n), α.costErr β₀ := by
    refine le_antisymm (α.gaugeDistErr_le_ciInf_costErr hn) ?_
    rw [gaugeDistErr_def]
    exact le_ciInf hmin
  rw [hα]
  simp_rw [gaugeDistErr_def, costErr_replicate, costErr_complete]
  simp_rw [costErr_complete] at hmin
  exact ciInf₂_sum_distErr_lex_eq_card_sq_mul_ciInf_of_le_of_forall_le (V := V) (ι := ι) α hn hmin

/-- Exact degree-{lean}`m` {name}`costErr` infimum for a normalised ($`\alpha 0 v = 1` for $`0 < v`)
three-transposition cochain on {lean}`complete (Fin 4)`. -/
theorem ciInf_costErr_fin_four_of_eq_setOf_isSwap
    (α : Cochain (complete (Fin 4)) (Perm (Fin 3)))
    (h0 : ∀ v : Fin 4, 0 < v → α 0 v = 1)
    (hswaps : ({α 1 2, α 1 3, α 2 3} : Set (Perm (Fin 3))) = {σ | σ.IsSwap}) (m : ℕ) :
    (⨅ β : Fin 4 → Perm (Fin m), α.costErr β) = 6 - ((4 * min 3 m : ℕ) : ℝ) / max 3 m := by
  simp_rw [costErr_complete]
  exact TauCeti.ciInf_sum_distErr_fin_four_of_eq_setOf_isSwap α h0 hswaps m

/-- Degree-{lean}`m` ($`m \ge 2`) {name}`costErr` infimum lower bound $`2` for a normalised
($`\alpha 0 v = 1` for $`0 < v`) three-transposition cochain on {lean}`complete (Fin 4)`. -/
theorem two_le_ciInf_costErr_fin_four_of_eq_setOf_isSwap
    (α : Cochain (complete (Fin 4)) (Perm (Fin 3)))
    (h0 : ∀ v : Fin 4, 0 < v → α 0 v = 1)
    (hswaps : ({α 1 2, α 1 3, α 2 3} : Set (Perm (Fin 3))) = {σ | σ.IsSwap})
    (m : ℕ) :
    2 ≤ ⨅ β : Fin 4 → Perm (Fin (m + 2)), α.costErr β := by
  simp_rw [costErr_complete]
  exact le_ciInf (two_le_sum_distErr_fin_four_of_eq_setOf_isSwap α h0 hswaps)

/-- A normalised ($`\alpha 0 v = 1` for $`0 < v`) three-transposition cochain on
{lean}`complete (Fin 4)` has cross-degree gauge distance $`2`. -/
theorem gaugeDistErr_fin_four_of_eq_setOf_isSwap
    (α : Cochain (complete (Fin 4)) (Perm (Fin 3)))
    (h0 : ∀ v : Fin 4, 0 < v → α 0 v = 1)
    (hswaps : ({α 1 2, α 1 3, α 2 3} : Set (Perm (Fin 3))) = {σ | σ.IsSwap}) :
    α.gaugeDistErr = 2 := by
  simp_rw [gaugeDistErr_def, costErr_complete]
  exact TauCeti.ciInf₂_sum_distErr_fin_four_of_eq_setOf_isSwap α h0 hswaps

end CochainReplication

end Cochain

end TauCeti

/-! ### Arbitrary-vertex-type pullback replication and multiples of four -/

namespace Equiv

open Equiv.Perm TauCeti

private noncomputable def completeOfFn {U : Type*} [Fintype U] {n : ℕ}
    (α : U → U → Perm (Fin n)) (hα : ∀ u v : U, u ≠ v → α v u = (α u v)⁻¹) :
    Cochain (TwoComplex.complete U) (Perm (Fin n)) :=
  Cochain.ofFn (TwoComplex.complete U) α fun u v huv =>
    hα u v ((TwoComplex.adj_complete u v).mp huv)

private theorem costErr_relabelComplete_replicate
    {V U ι : Type*} [Fintype V] [LinearOrder V] [Fintype U] [DecidableEq U] [Fintype ι]
    {n m : ℕ} (e : V ≃ U × ι) (α : U → U → Perm (Fin n))
    (hα : ∀ u v : U, u ≠ v → α v u = (α u v)⁻¹) (β : V → Perm (Fin m)) :
    (((completeOfFn α hα).replicate ι).relabelComplete (e.trans toLex).symm).costErr β =
      ∑ p : V × V with p.1 < p.2,
        distErr (if (e p.1).1 = (e p.2).1 then 1 else α (e p.1).1 (e p.2).1)
          (β p.1 * (β p.2)⁻¹) := by
  rw [Cochain.costErr_complete]
  refine sum_congr rfl fun p _ => ?_
  simp only [completeOfFn, Cochain.relabelComplete_apply, Cochain.replicate_apply, Equiv.symm_symm,
    Equiv.trans_apply, ofLex_toLex]
  by_cases h : (e p.1).1 = (e p.2).1
  · simp [h]
  · simp [h, TwoComplex.adj_complete]

private theorem costErr_completeOfFn
    {U : Type*} [Fintype U] [LinearOrder U] {n m : ℕ}
    (α : U → U → Perm (Fin n)) (hα : ∀ u v : U, u ≠ v → α v u = (α u v)⁻¹)
    (β : U → Perm (Fin m)) :
    (completeOfFn α hα).costErr β =
      ∑ p : U × U with p.1 < p.2, distErr (α p.1 p.2) (β p.1 * (β p.2)⁻¹) := by
  rw [Cochain.costErr_complete]
  refine sum_congr rfl fun p hp => ?_
  simp [completeOfFn, TwoComplex.adj_complete, (mem_filter.mp hp).2.ne]

/-- Pulling the cluster replication of a skew-symmetric assignment on {lean}`U` (with identity
labels inside each cluster $`\{u\} \times \iota`) back along an arbitrary bijection
$`e : V \simeq U \times \iota`—requiring neither order preservation of {lean}`e` nor any linear
order on {lean}`ι`—gives exact degree-{lean}`m` cross-degree gauge-cost infimum equal to the
within-cluster correction
{lean}`(Fintype.card U * (Fintype.card ι).choose 2) * (1 - min n m / max n m)` plus
{lean}`Fintype.card ι ^ 2` times the base degree-{lean}`m` infimum on {lean}`U`. -/
theorem ciInf_sum_filter_lt_distErr_prod {V U ι : Type*} [Fintype V] [LinearOrder V]
    [Fintype U] [LinearOrder U] [Fintype ι] {n : ℕ} (e : V ≃ U × ι) (α : U → U → Perm (Fin n))
    (hα : ∀ u v : U, u ≠ v → α v u = (α u v)⁻¹) (m : ℕ) :
    (⨅ β : V → Perm (Fin m),
        ∑ p : V × V with p.1 < p.2,
          distErr (if (e p.1).1 = (e p.2).1 then 1 else α (e p.1).1 (e p.2).1)
            (β p.1 * (β p.2)⁻¹)) =
      (Fintype.card U * (Fintype.card ι).choose 2 : ℕ) * (1 - (min n m : ℝ) / max n m) +
        (Fintype.card ι : ℝ) ^ 2 *
          ⨅ β₀ : U → Perm (Fin m),
            ∑ p : U × U with p.1 < p.2, distErr (α p.1 p.2) (β₀ p.1 * (β₀ p.2)⁻¹) := by
  let _ : LinearOrder ι :=
    LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  simp_rw [← costErr_relabelComplete_replicate e α hα, ← costErr_completeOfFn α hα]
  rw [((completeOfFn α hα).replicate ι).ciInf_costErr_relabelComplete (e.trans toLex).symm m]
  exact (completeOfFn α hα).ciInf_costErr_replicate m

/-- Whenever a skew-symmetric degree-{lean}`n` assignment ($`2 \le n`) on {lean}`U` attains its
global cross-degree infimum over $`m + 2 \ge 2` at its own degree {lean}`n`, pulling its cluster
replication on $`U \times \iota` back along any bijection $`e : V \simeq U \times \iota` multiplies
the global cross-degree infimum by {lean}`Fintype.card ι ^ 2`. -/
theorem ciInf₂_sum_filter_lt_distErr_prod_eq_card_sq_mul_ciInf_of_le_of_forall_le
    {V U ι : Type*} [Fintype V] [LinearOrder V] [Fintype U] [LinearOrder U] [Fintype ι] {n : ℕ}
    (e : V ≃ U × ι) (α : U → U → Perm (Fin n))
    (hα : ∀ u v : U, u ≠ v → α v u = (α u v)⁻¹) (hn : 2 ≤ n)
    (hmin : ∀ m : ℕ,
      (⨅ β₀ : U → Perm (Fin n),
          ∑ p : U × U with p.1 < p.2, distErr (α p.1 p.2) (β₀ p.1 * (β₀ p.2)⁻¹)) ≤
        ⨅ β₀ : U → Perm (Fin (m + 2)),
          ∑ p : U × U with p.1 < p.2, distErr (α p.1 p.2) (β₀ p.1 * (β₀ p.2)⁻¹)) :
    (⨅ (m : ℕ) (β : V → Perm (Fin (m + 2))),
        ∑ p : V × V with p.1 < p.2,
          distErr (if (e p.1).1 = (e p.2).1 then 1 else α (e p.1).1 (e p.2).1)
            (β p.1 * (β p.2)⁻¹)) =
      (Fintype.card ι : ℝ) ^ 2 *
        ⨅ β₀ : U → Perm (Fin n),
          ∑ p : U × U with p.1 < p.2, distErr (α p.1 p.2) (β₀ p.1 * (β₀ p.2)⁻¹) := by
  let _ : LinearOrder ι :=
    LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  simp_rw [← costErr_relabelComplete_replicate e α hα, ← costErr_completeOfFn α hα]
  have hmin' : ∀ m : ℕ,
      (⨅ β₀ : U → Perm (Fin n), (completeOfFn α hα).costErr β₀) ≤
        ⨅ β₀ : U → Perm (Fin (m + 2)), (completeOfFn α hα).costErr β₀ := by
    simp_rw [costErr_completeOfFn α hα]
    exact hmin
  have hbase_gd : (completeOfFn α hα).gaugeDistErr =
      ⨅ β₀ : U → Perm (Fin n), (completeOfFn α hα).costErr β₀ :=
    le_antisymm ((completeOfFn α hα).gaugeDistErr_le_ciInf_costErr hn)
      (by rw [Cochain.gaugeDistErr_def]; exact le_ciInf hmin')
  rw [← Cochain.gaugeDistErr_def
      (((completeOfFn α hα).replicate ι).relabelComplete (e.trans toLex).symm),
    Cochain.gaugeDistErr_relabelComplete,
    (completeOfFn α hα).gaugeDistErr_replicate_of_forall_le hn hmin', hbase_gd]

/-- Pulling the cluster replication of a normalised ($`\alpha 0 v = 1` for $`0 < v`) skew-symmetric
three-transposition seed on {lean}`Fin 4` back along an arbitrary bijection
{lean}`e : V ≃ Fin 4 × ι` (requiring neither order preservation of {lean}`e` nor any {name}`Fintype`
or {name}`LinearOrder` structure on {lean}`ι`) yields exact cross-degree gauge-cost infimum
{lean}`Fintype.card V ^ 2 / 8` across all gauge degrees $`m + 2 \ge 2`. -/
theorem ciInf₂_sum_filter_lt_distErr_fin_four_prod_of_eq_setOf_isSwap
    {V ι : Type*} [Fintype V] [LinearOrder V] (e : V ≃ Fin 4 × ι)
    (α : Fin 4 → Fin 4 → Perm (Fin 3))
    (hα : ∀ u v : Fin 4, u ≠ v → α v u = (α u v)⁻¹)
    (h0 : ∀ v : Fin 4, 0 < v → α 0 v = 1)
    (hswaps : ({α 1 2, α 1 3, α 2 3} : Set (Perm (Fin 3))) = {σ | σ.IsSwap}) :
    (⨅ (m : ℕ) (β : V → Perm (Fin (m + 2))),
        ∑ p : V × V with p.1 < p.2,
          distErr (if (e p.1).1 = (e p.2).1 then 1 else α (e p.1).1 (e p.2).1)
            (β p.1 * (β p.2)⁻¹)) =
      (Fintype.card V : ℝ) ^ 2 / 8 := by
  have : Finite (Fin 4 × ι) := Finite.of_equiv V e
  have : Finite ι := Finite.prod_right (Fin 4)
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmin : ∀ m : ℕ,
      (⨅ β₀ : Fin 4 → Perm (Fin 3),
          ∑ p : Fin 4 × Fin 4 with p.1 < p.2,
            distErr (α p.1 p.2) (β₀ p.1 * (β₀ p.2)⁻¹)) ≤
        ⨅ β₀ : Fin 4 → Perm (Fin (m + 2)),
          ∑ p : Fin 4 × Fin 4 with p.1 < p.2,
            distErr (α p.1 p.2) (β₀ p.1 * (β₀ p.2)⁻¹) := by
    intro m
    refine le_trans ?_ (le_ciInf (two_le_sum_distErr_fin_four_of_eq_setOf_isSwap α h0 hswaps))
    rw [ciInf_sum_distErr_fin_four_three_of_eq_setOf_isSwap α h0 hswaps]
  have hcard : Fintype.card V = 4 * Fintype.card ι := by
    simpa [Fintype.card_prod] using Fintype.card_congr e
  rw [e.ciInf₂_sum_filter_lt_distErr_prod_eq_card_sq_mul_ciInf_of_le_of_forall_le α hα
      (by decide) hmin,
    ciInf_sum_distErr_fin_four_three_of_eq_setOf_isSwap α h0 hswaps,
    hcard, Nat.cast_mul, Nat.cast_ofNat]
  ring

end Equiv

namespace TauCeti

open Equiv Equiv.Perm TwoComplex

/-- When {lean}`4 ∣ Fintype.card V`, any normalised ($`\alpha 0 v = 1` for $`0 < v`) skew-symmetric
three-transposition seed on {lean}`Fin 4` admits a replicated pullback along a bijection
$`e :` {lean}`V ≃ Fin 4 × Fin (Fintype.card V / 4)` with global cross-degree gauge-cost infimum
{lean}`Fintype.card V ^ 2 / 8`. -/
theorem exists_equiv_fin_four_prod_ciInf₂_sum_distErr_eq_card_sq_div_eight
    {V : Type*} [Fintype V] [LinearOrder V] (h4 : 4 ∣ Fintype.card V)
    (α : Fin 4 → Fin 4 → Perm (Fin 3))
    (hα : ∀ u v : Fin 4, u ≠ v → α v u = (α u v)⁻¹)
    (h0 : ∀ v : Fin 4, 0 < v → α 0 v = 1)
    (hswaps : ({α 1 2, α 1 3, α 2 3} : Set (Perm (Fin 3))) = {σ | σ.IsSwap}) :
    ∃ e : V ≃ Fin 4 × Fin (Fintype.card V / 4),
      (⨅ (m : ℕ) (β : V → Perm (Fin (m + 2))),
          ∑ p : V × V with p.1 < p.2,
            distErr (if (e p.1).1 = (e p.2).1 then 1 else α (e p.1).1 (e p.2).1)
              (β p.1 * (β p.2)⁻¹)) =
        (Fintype.card V : ℝ) ^ 2 / 8 := by
  have hcard : Fintype.card V = Fintype.card (Fin 4 × Fin (Fintype.card V / 4)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  exact ⟨Fintype.equivOfCardEq hcard,
    (Fintype.equivOfCardEq hcard).ciInf₂_sum_filter_lt_distErr_fin_four_prod_of_eq_setOf_isSwap
      α hα h0 hswaps⟩

end TauCeti

end
