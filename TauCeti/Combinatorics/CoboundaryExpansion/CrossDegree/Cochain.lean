/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CoboundaryExpansion.CrossDegree.CheegerConstant
public import TauCeti.Combinatorics.CoboundaryExpansion.CrossDegree.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# Attainment, invariance, and unoriented edge sums for
{name (full := TauCeti.Cochain.costErr)}`costErr`,
{name (full := TauCeti.Cochain.gaugeDistErr)}`gaugeDistErr`, and
{name (full := TauCeti.h1Err)}`h1Err`

This file extends {module}`TauCeti.Combinatorics.CoboundaryExpansion.CrossDegree.CheegerConstant`
with unoriented edge representations, {name (full := Equiv.Perm.movedNorm)}`movedNorm` infimum
identities, linear-order independence, vertex-relabelling and degree-$`2` gauge invariance,
attainment, and uniform $`1 / (n + 1)` non-coboundary lower bounds for
{name (full := TauCeti.Cochain.costErr)}`Cochain.costErr`,
{name (full := TauCeti.Cochain.gaugeDistErr)}`Cochain.gaugeDistErr`, and {name}`TauCeti.h1Err`:

* *Unoriented edge representation and linear-order independence*
  ({forward (full := TauCeti.Cochain.edgeCostErr)}`Cochain.edgeCostErr`,
  {forward (full := TauCeti.Cochain.costErr_eq_sum_edges)}`Cochain.costErr_eq_sum_edges`,
  {forward (full := TauCeti.Cochain.costErr_congr_linearOrder)}`Cochain.costErr_congr_linearOrder`,
  {forward (full := TauCeti.Cochain.gaugeDistErr_congr_linearOrder)}`Cochain.gaugeDistErr_congr_linearOrder`,
  and {forward}`TauCeti.h1Err_congr_linearOrder`): {name (full := TauCeti.Cochain.costErr)}`costErr`
  equals the unoriented sum of {forward (full := TauCeti.Cochain.edgeCostErr)}`edgeCostErr` over
  {name}`TauCeti.TwoComplex.edges` of $`X`, so {name (full := TauCeti.Cochain.costErr)}`costErr`,
  {name (full := TauCeti.Cochain.gaugeDistErr)}`gaugeDistErr`, and
  {name (full := TauCeti.h1Err)}`h1Err` do not depend on the {name}`LinearOrder` chosen on $`V`.
* *Equal-degree {name (full := Equiv.Perm.movedNorm)}`movedNorm` rescaling and upper bounds*
  ({forward (full := TauCeti.Cochain.costErr_eq_cost_div)}`Cochain.costErr_eq_cost_div`,
  {forward (full := TauCeti.Cochain.mul_ciInf_costErr_eq_gaugeDist)}`Cochain.mul_ciInf_costErr_eq_gaugeDist`,
  {forward (full := TauCeti.Cochain.ciInf_costErr_eq_gaugeDist_div)}`Cochain.ciInf_costErr_eq_gaugeDist_div`,
  and
  {forward (full := TauCeti.Cochain.gaugeDistErr_le_ciInf_costErr)}`Cochain.gaugeDistErr_le_ciInf_costErr`):
  in equal nonzero degree $`n`, {name (full := TauCeti.Cochain.costErr)}`costErr` and its gauge
  infimum equal {name (full := TauCeti.Cochain.cost)}`cost` of
  {name (full := Equiv.Perm.movedNorm)}`movedNorm` on {name}`Fin` $`n`, divided by $`n` and
  {name (full := TauCeti.Cochain.gaugeDist)}`gaugeDist` of
  {name (full := Equiv.Perm.movedNorm)}`movedNorm` on {name}`Fin` $`n`, divided by $`n`, and every
  gauge degree $`m \ge 2` upper-bounds {name (full := TauCeti.Cochain.gaugeDistErr)}`gaugeDistErr`.
* *Relabelling invariance and degree-$`2` gauge invariance*
  ({forward (full := TauCeti.Cochain.costErr_relabel)}`Cochain.costErr_relabel`,
  {forward (full := TauCeti.Cochain.costErr_relabelComplete)}`Cochain.costErr_relabelComplete`,
  {forward (full := TauCeti.Cochain.ciInf_costErr_relabel)}`Cochain.ciInf_costErr_relabel`,
  {forward (full := TauCeti.Cochain.ciInf_costErr_relabelComplete)}`Cochain.ciInf_costErr_relabelComplete`,
  {forward (full := TauCeti.Cochain.gaugeDistErr_relabel)}`Cochain.gaugeDistErr_relabel`,
  {forward (full := TauCeti.Cochain.gaugeDistErr_relabelComplete)}`Cochain.gaugeDistErr_relabelComplete`,
  {forward (full := TauCeti.Cochain.ciInf_costErr_smul_of_le)}`Cochain.ciInf_costErr_smul_of_le`,
  {forward (full := TauCeti.Cochain.gaugeDistErr_smul)}`Cochain.gaugeDistErr_smul`,
  {forward}`TauCeti.h1Err_relabel`, {forward}`TauCeti.h1Err_complete_congr`, and
  {forward}`TauCeti.h1Err_complete_eq_of_card_eq`):
  {name (full := TauCeti.Cochain.costErr)}`costErr`,
  {name (full := TauCeti.Cochain.gaugeDistErr)}`gaugeDistErr`, and
  {name (full := TauCeti.h1Err)}`h1Err` are invariant under arbitrary vertex bijections
  $`V \simeq W`, and transforming a degree-$`2` cochain by a degree-$`2` vertex gauge preserves
  {name (full := TauCeti.Cochain.gaugeDistErr)}`gaugeDistErr`.
* *Attainment across fixed and variable gauge degrees*
  ({forward (full := TauCeti.Cochain.exists_costErr_eq_ciInf)}`Cochain.exists_costErr_eq_ciInf` and
  {forward (full := TauCeti.Cochain.exists_costErr_eq_gaugeDistErr)}`Cochain.exists_costErr_eq_gaugeDistErr`):
  both the fixed-degree infimum of {name (full := TauCeti.Cochain.costErr)}`costErr` and the global
  infimum {name (full := TauCeti.Cochain.gaugeDistErr)}`gaugeDistErr` over all degrees
  $`m + 2 \ge 2` are attained.
* *Uniform $`1 / (n + 1)` non-coboundary gap*
  ({forward (full := TauCeti.Cochain.one_div_add_one_le_costErr_of_not_isCoboundary)}`Cochain.one_div_add_one_le_costErr_of_not_isCoboundary`
  and
  {forward (full := TauCeti.Cochain.one_div_add_one_le_gaugeDistErr_of_not_isCoboundary)}`Cochain.one_div_add_one_le_gaugeDistErr_of_not_isCoboundary`):
  every non-coboundary cochain of degree $`n` incurs
  {name (full := TauCeti.Cochain.costErr)}`costErr` and
  {name (full := TauCeti.Cochain.gaugeDistErr)}`gaugeDistErr` at least $`1 / (n + 1)`.

## References

* M. Chapman and A. Lubotzky, *Stability of homomorphisms, coverings and cocycles II: examples,
  applications and open problems*, arXiv:2311.06706v3, Adv. Math. 463 (2025), 110117, §2.2,
  equations (2.8)–(2.9) and the display after (2.9), pp. 6–7.
* J. Beasley, _The Permutation Coboundary Constant of the Complete Complex Is k/3 for Every k≥4_,
  version 7, Zenodo, doi:10.5281/zenodo.23245792, Section 2 and Proposition 10.
-/

public section

open Finset

namespace TauCeti

open Equiv Equiv.Perm TwoComplex

namespace Cochain

section UnorientedEdgeCostErr

variable {V W : Type*} {n m : ℕ}

/-- Reversing a vertex pair inverts both {lean}`α u v` and the gauge quotient {lean}`β u * (β v)⁻¹`,
leaving the edge term {name}`distErr` unchanged. -/
theorem distErr_apply_mul_inv_swap {X : TwoComplex V} (α : Cochain X (Perm (Fin n)))
    (β : V → Perm (Fin m)) (u v : V) :
    distErr (α v u) (β v * (β u)⁻¹) = distErr (α u v) (β u * (β v)⁻¹) := by
  rw [α.apply_swap u v, distErr_inv_mul_inv]

/-- The cross-degree gauge cost contribution of an unoriented edge {lean}`e`, or $`0` if
{lean}`e ∉ X.edges`. -/
noncomputable def edgeCostErr {X : TwoComplex V}
    (α : Cochain X (Perm (Fin n))) (β : V → Perm (Fin m)) (e : Finset V) : ℝ :=
  X.edgeEval (fun u v => distErr (α u v) (β u * (β v)⁻¹)) e

/-- Evaluating {name}`edgeCostErr` on any edge {lean}`e ∈ X.edges` via its two distinct endpoints.
-/
theorem edgeCostErr_of_mem_edges {X : TwoComplex V} (α : Cochain X (Perm (Fin n)))
    (β : V → Perm (Fin m)) {e : Finset V} (he : e ∈ X.edges) {u v : V} (huv : u ≠ v)
    (hu : u ∈ e) (hv : v ∈ e) :
    α.edgeCostErr β e = distErr (α u v) (β u * (β v)⁻¹) :=
  X.edgeEval_of_mem_edges (fun a b _ => α.distErr_apply_mul_inv_swap β a b) he huv hu hv

/-- Evaluating {name}`edgeCostErr` directly on a pair {lean}`{u, v} ∈ X.edges`. -/
@[simp, grind =] theorem edgeCostErr_pair [DecidableEq V] {X : TwoComplex V}
    (α : Cochain X (Perm (Fin n))) (β : V → Perm (Fin m)) {u v : V}
    (he : ({u, v} : Finset V) ∈ X.edges) :
    α.edgeCostErr β {u, v} = distErr (α u v) (β u * (β v)⁻¹) :=
  X.edgeEval_pair (fun a b _ => α.distErr_apply_mul_inv_swap β a b) he

@[simp] theorem edgeCostErr_of_notMem_edges {X : TwoComplex V} (α : Cochain X (Perm (Fin n)))
    (β : V → Perm (Fin m)) {e : Finset V} (he : e ∉ X.edges) : α.edgeCostErr β e = 0 :=
  X.edgeEval_of_notMem_edges _ he

theorem edgeCostErr_nonneg {X : TwoComplex V} (α : Cochain X (Perm (Fin n)))
    (β : V → Perm (Fin m)) (e : Finset V) : 0 ≤ α.edgeCostErr β e :=
  X.edgeEval_nonneg (fun _ _ => distErr_nonneg _ _) e

@[simp] theorem edgeCostErr_relabel {X : TwoComplex V} (α : Cochain X (Perm (Fin n)))
    (γ : W → Perm (Fin m)) (e : V ≃ W) (s : Finset W) :
    (α.relabel e).edgeCostErr γ s = α.edgeCostErr (γ ∘ e) (s.map e.symm.toEmbedding) := by
  rw [edgeCostErr, edgeCostErr, X.edgeEval_relabel e
    (fun u v _ => (α.relabel e).distErr_apply_mul_inv_swap γ u v)]
  congr 1; funext u v; simp [relabel_apply]

@[simp 1100] theorem edgeCostErr_relabel_map {X : TwoComplex V} (α : Cochain X (Perm (Fin n)))
    (γ : W → Perm (Fin m)) (e : V ≃ W) (s : Finset V) :
    (α.relabel e).edgeCostErr γ (s.map e.toEmbedding) = α.edgeCostErr (γ ∘ e) s := by
  rw [edgeCostErr, edgeCostErr, X.edgeEval_relabel_map e
    (fun u v _ => (α.relabel e).distErr_apply_mul_inv_swap γ u v)]
  congr 1; funext u v; simp [relabel_apply]

/-- Multiplying the equal-degree {name}`edgeCostErr` of {lean}`e` by {lean}`n` recovers
{lean}`edgeCost (movedNorm (Fin n))` on {lean}`e`. -/
theorem mul_edgeCostErr_eq_edgeCost {X : TwoComplex V} (α : Cochain X (Perm (Fin n)))
    (β : V → Perm (Fin n)) (e : Finset V) :
    (n : ℝ) * α.edgeCostErr β e = α.edgeCost (movedNorm (Fin n)) β e := by
  by_cases he : e ∈ X.edges
  · rw [α.edgeCostErr_of_mem_edges β he (X.edgePair_ne ⟨e, he⟩)
        (X.edgePair_fst_mem ⟨e, he⟩) (X.edgePair_snd_mem ⟨e, he⟩),
      α.edgeCost_of_mem_edges (movedNorm (Fin n)) β he (X.edgePair_ne ⟨e, he⟩)
        (X.edgePair_fst_mem ⟨e, he⟩) (X.edgePair_snd_mem ⟨e, he⟩),
      mul_distErr_mul_inv_eq_movedNorm, movedNorm_apply]
  · simp [he]

end UnorientedEdgeCostErr

section CrossDegree

variable {V W : Type*} [Fintype V] [LinearOrder V] {X : TwoComplex V} {n m : ℕ}

/-- {name}`costErr` equals the sum of {name}`edgeCostErr` over the unoriented edges {lean}`X.edges`.
-/
theorem costErr_eq_sum_edges (α : Cochain X (Perm (Fin n))) (β : V → Perm (Fin m)) :
    α.costErr β = ∑ e ∈ X.edges, α.edgeCostErr β e := by
  rw [costErr_def, ← X.orientedEdges_def, ← X.sum_orientedEdges (α.edgeCostErr β)]
  exact sum_congr rfl fun p hp => (α.edgeCostErr_pair β (X.mem_orientedEdges.mp hp).2).symm

theorem ciInf_costErr_nonneg (α : Cochain X (Perm (Fin n))) (m : ℕ) :
    0 ≤ ⨅ β : V → Perm (Fin m), α.costErr β :=
  Real.iInf_nonneg α.costErr_nonneg

@[simp] theorem costErr_one_one [NeZero n] :
    (1 : Cochain X (Perm (Fin n))).costErr (1 : V → Perm (Fin n)) = 0 := by
  simp [costErr_def]

/-- In equal nonzero degree {lean}`n`, {name}`costErr` equals {name}`cost` with respect to
{lean}`movedNorm (Fin n)` divided by {lean}`n`. -/
theorem costErr_eq_cost_div [NeZero n] (α : Cochain X (Perm (Fin n))) (β : V → Perm (Fin n)) :
    α.costErr β = α.cost (movedNorm (Fin n)) β / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [eq_div_iff hn, mul_comm, α.mul_costErr_eq_cost β]

/-- In equal degree {lean}`n`, multiplying the {name}`costErr` gauge infimum by {lean}`n` recovers
{lean}`α.gaugeDist (movedNorm (Fin n))`. -/
theorem mul_ciInf_costErr_eq_gaugeDist (α : Cochain X (Perm (Fin n))) :
    (n : ℝ) * (⨅ β : V → Perm (Fin n), α.costErr β) = α.gaugeDist (movedNorm (Fin n)) := by
  rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg n), gaugeDist_def]
  exact iInf_congr (α.mul_costErr_eq_cost)

/-- In equal nonzero degree {lean}`n`, the {name}`costErr` gauge infimum equals
{lean}`α.gaugeDist (movedNorm (Fin n))` divided by {lean}`n`. -/
theorem ciInf_costErr_eq_gaugeDist_div [NeZero n] (α : Cochain X (Perm (Fin n))) :
    (⨅ β : V → Perm (Fin n), α.costErr β) = α.gaugeDist (movedNorm (Fin n)) / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [eq_div_iff hn, mul_comm, α.mul_ciInf_costErr_eq_gaugeDist]

/-- Every gauge degree $`m \ge 2` bounds {lean}`α.gaugeDistErr` from above by its fixed-degree
{name}`costErr` infimum. -/
theorem gaugeDistErr_le_ciInf_costErr (α : Cochain X (Perm (Fin n))) (hm : 2 ≤ m) :
    α.gaugeDistErr ≤ ⨅ β : V → Perm (Fin m), α.costErr β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [gaugeDistErr_def]
  exact ciInf_le α.bddBelow_range_iInf_costErr k

/-- Relabelling a cochain along $`e : V \simeq W` pulls the gauge back along {lean}`e` in
{name}`costErr`. -/
@[simp] theorem costErr_relabel [Fintype W] [LinearOrder W] (α : Cochain X (Perm (Fin n)))
    (γ : W → Perm (Fin m)) (e : V ≃ W) :
    (α.relabel e).costErr γ = α.costErr (γ ∘ e) := by
  rw [costErr_eq_sum_edges, costErr_eq_sum_edges, X.sum_edges_relabel e]
  exact sum_congr rfl fun s _ => α.edgeCostErr_relabel_map γ e s

/-- Relabelling a cochain on {lean}`complete V` along $`e : V \simeq W` pulls the gauge back along
{lean}`e` in {name}`costErr`. -/
@[simp] theorem costErr_relabelComplete [Fintype W] [LinearOrder W]
    (α : Cochain (complete V) (Perm (Fin n))) (γ : W → Perm (Fin m)) (e : V ≃ W) :
    (α.relabelComplete e).costErr γ = α.costErr (γ ∘ e) :=
  (Cochain.congr_complex (fun _ δ => δ.costErr γ) (relabel_complete e).symm
    fun _ _ => by simp).trans (α.costErr_relabel γ e)

/-- Relabelling a cochain along $`e : V \simeq W` preserves the degree-{lean}`m` {name}`costErr`
infimum. -/
theorem ciInf_costErr_relabel [Fintype W] [LinearOrder W] (α : Cochain X (Perm (Fin n)))
    (e : V ≃ W) (m : ℕ) :
    (⨅ γ : W → Perm (Fin m), (α.relabel e).costErr γ) =
      ⨅ β : V → Perm (Fin m), α.costErr β :=
  (Equiv.arrowCongr e.symm (Equiv.refl (Perm (Fin m)))).iInf_congr fun γ =>
    (α.costErr_relabel γ e).symm

/-- Relabelling a cochain on {lean}`complete V` along $`e : V \simeq W` preserves the
degree-{lean}`m` {name}`costErr` infimum. -/
theorem ciInf_costErr_relabelComplete [Fintype W] [LinearOrder W]
    (α : Cochain (complete V) (Perm (Fin n))) (e : V ≃ W) (m : ℕ) :
    (⨅ γ : W → Perm (Fin m), (α.relabelComplete e).costErr γ) =
      ⨅ β : V → Perm (Fin m), α.costErr β :=
  (Equiv.arrowCongr e.symm (Equiv.refl (Perm (Fin m)))).iInf_congr fun γ =>
    (α.costErr_relabelComplete γ e).symm

/-- Relabelling a cochain along $`e : V \simeq W` preserves {name}`gaugeDistErr`. -/
@[simp] theorem gaugeDistErr_relabel [Fintype W] [LinearOrder W] (α : Cochain X (Perm (Fin n)))
    (e : V ≃ W) :
    (α.relabel e).gaugeDistErr = α.gaugeDistErr := by
  simp_rw [gaugeDistErr_def]
  exact iInf_congr fun m => α.ciInf_costErr_relabel e (m + 2)

/-- Relabelling a cochain on {lean}`complete V` along $`e : V \simeq W` preserves
{name}`gaugeDistErr`. -/
@[simp] theorem gaugeDistErr_relabelComplete [Fintype W] [LinearOrder W]
    (α : Cochain (complete V) (Perm (Fin n))) (e : V ≃ W) :
    (α.relabelComplete e).gaugeDistErr = α.gaugeDistErr :=
  (Cochain.congr_complex (fun _ γ => γ.gaugeDistErr) (relabel_complete e).symm
    fun _ _ => by simp).trans (α.gaugeDistErr_relabel e)

/-- When $`n \le m`, the degree-{lean}`m` {name}`costErr` infimum is invariant under the
equal-degree gauge action on {lean}`α`. -/
theorem ciInf_costErr_smul_of_le (γ : V → Perm (Fin n)) (α : Cochain X (Perm (Fin n)))
    (hnm : n ≤ m) :
    (⨅ β : V → Perm (Fin m), (γ • α).costErr β) = ⨅ β : V → Perm (Fin m), α.costErr β := by
  have hL (β : V → Perm (Fin m)) :
      (γ • α).costErr β =
        ∑ p ∈ X.orientedEdges, distErr ((γ p.1)⁻¹ * α p.1 p.2 * γ p.2) (β p.1 * (β p.2)⁻¹) := by
    rw [costErr_def, ← X.orientedEdges_def]
    refine sum_congr rfl fun p hp => ?_
    rw [smul_apply_of_adj γ α
      ((X.adj_iff_pair_mem_edges p.1 p.2).mpr (X.mem_orientedEdges.mp hp).2)]
  simp_rw [hL, costErr_def, ← X.orientedEdges_def]
  exact X.orientedEdges.ciInf_sum_distErr_inv_mul_mul_of_le α γ hnm

/-- Transforming a degree-$`2` cochain by a degree-$`2` gauge preserves {name}`gaugeDistErr`. -/
@[simp] theorem gaugeDistErr_smul (γ : V → Perm (Fin 2)) (α : Cochain X (Perm (Fin 2))) :
    (γ • α).gaugeDistErr = α.gaugeDistErr := by
  simp_rw [gaugeDistErr_def]
  exact iInf_congr fun m => ciInf_costErr_smul_of_le γ α (Nat.le_add_left 2 m)

/-- For every fixed gauge degree $`m : \mathbb{N}`, {lean}`α.costErr` attains its infimum over
{lean}`V → Perm (Fin m)`. -/
theorem exists_costErr_eq_ciInf (α : Cochain X (Perm (Fin n))) (m : ℕ) :
    ∃ β : V → Perm (Fin m), α.costErr β = ⨅ γ : V → Perm (Fin m), α.costErr γ := by
  simp_rw [costErr_def, ← X.orientedEdges_def]
  exact X.orientedEdges.exists_eq_ciInf_sum_distErr_mul_inv α m

/-- The cross-degree gauge distance {name}`gaugeDistErr` is always attained by some gauge of some
degree $`m + 2 \ge 2`. -/
theorem exists_costErr_eq_gaugeDistErr (α : Cochain X (Perm (Fin n))) :
    ∃ (m : ℕ) (β : V → Perm (Fin (m + 2))), α.costErr β = α.gaugeDistErr := by
  simp_rw [gaugeDistErr_def, costErr_def, ← X.orientedEdges_def]
  exact X.orientedEdges.exists_eq_ciInf₂_sum_distErr_mul_inv α

omit [Fintype V] in
private theorem exists_eq_mul_inv_orientedEdges_iff_isCoboundary (α : Cochain X (Perm (Fin n))) :
    (∃ γ : V → Perm (Fin n), ∀ p ∈ X.orientedEdges, α p.1 p.2 = γ p.1 * (γ p.2)⁻¹) ↔
      α.IsCoboundary := by
  rw [isCoboundary_def]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, fun u v huv => ?_⟩
    rcases lt_trichotomy u v with h | rfl | h
    · exact hγ (u, v) (X.mem_orientedEdges.mpr ⟨h, (X.adj_iff_pair_mem_edges u v).mp huv⟩)
    · exact (huv.ne rfl).elim
    · have hvu : α v u = γ v * (γ u)⁻¹ := hγ (v, u)
        (X.mem_orientedEdges.mpr ⟨h, (X.adj_iff_pair_mem_edges v u).mp huv.symm⟩)
      rw [α.apply_swap v u, hvu, mul_inv_rev, inv_inv]
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, fun p hp =>
      hγ p.1 p.2 ((X.adj_iff_pair_mem_edges p.1 p.2).mpr (X.mem_orientedEdges.mp hp).2)⟩

/-- Every non-coboundary cochain of degree {lean}`n` incurs {name}`costErr` at least $`1 / (n + 1)`
against any gauge of any degree {lean}`m`. -/
theorem one_div_add_one_le_costErr_of_not_isCoboundary {α : Cochain X (Perm (Fin n))}
    (hncob : ¬ α.IsCoboundary) (β : V → Perm (Fin m)) :
    1 / ((n : ℝ) + 1) ≤ α.costErr β := by
  rw [costErr_def, ← X.orientedEdges_def]
  exact X.orientedEdges.one_div_add_one_le_sum_distErr_mul_inv_of_not_exists α β
    (mt (exists_eq_mul_inv_orientedEdges_iff_isCoboundary α).mp hncob)

/-- Every non-coboundary cochain of degree {lean}`n` has {name}`gaugeDistErr` at least
$`1 / (n + 1)`. -/
theorem one_div_add_one_le_gaugeDistErr_of_not_isCoboundary {α : Cochain X (Perm (Fin n))}
    (hncob : ¬ α.IsCoboundary) :
    1 / ((n : ℝ) + 1) ≤ α.gaugeDistErr :=
  (α.le_gaugeDistErr_iff).mpr fun _ β =>
    one_div_add_one_le_costErr_of_not_isCoboundary hncob β

@[simp] theorem gaugeDistErr_one (hn : 2 ≤ n) :
    (1 : Cochain X (Perm (Fin n))).gaugeDistErr = 0 :=
  isCoboundary_one.gaugeDistErr_eq_zero hn

end CrossDegree

section LinearOrderInvariance

/-- {name}`costErr` does not depend on the {name}`LinearOrder` chosen on {lean}`V`. -/
theorem costErr_congr_linearOrder {V : Type*} [Fintype V] (l₁ l₂ : LinearOrder V)
    {X : TwoComplex V} {n m : ℕ} (α : Cochain X (Perm (Fin n))) (β : V → Perm (Fin m)) :
    @costErr V _ l₁ X n m α β = @costErr V _ l₂ X n m α β :=
  (@costErr_eq_sum_edges V _ l₁ X n m α β).trans (@costErr_eq_sum_edges V _ l₂ X n m α β).symm

/-- {name}`gaugeDistErr` does not depend on the {name}`LinearOrder` chosen on {lean}`V`. -/
theorem gaugeDistErr_congr_linearOrder {V : Type*} [Fintype V] (l₁ l₂ : LinearOrder V)
    {X : TwoComplex V} {n : ℕ} (α : Cochain X (Perm (Fin n))) :
    @gaugeDistErr V _ l₁ X n α = @gaugeDistErr V _ l₂ X n α := by
  simp only [@gaugeDistErr_def V _ l₁ X n α, @gaugeDistErr_def V _ l₂ X n α,
    costErr_congr_linearOrder l₁ l₂ α]

end LinearOrderInvariance

end Cochain

section CrossDegreeCheegerInvariance

variable {V W : Type*}

/-- {name}`h1Err` does not depend on the {name}`LinearOrder` chosen on {lean}`V`. -/
theorem h1Err_congr_linearOrder [Fintype V] (l₁ l₂ : LinearOrder V) (X : TwoComplex V) :
    @h1Err V _ l₁ X = @h1Err V _ l₂ X := by
  simp only [@h1Err_def V _ l₁ X, @h1Err_def V _ l₂ X,
    Cochain.gaugeDistErr_congr_linearOrder l₁ l₂,
    Cochain.defect_congr_linearOrder l₁ l₂ isConjInvariant_movedNorm]

/-- Relabelling {lean}`X` along $`e : V \simeq W` preserves {name}`h1Err`. -/
@[simp] theorem h1Err_relabel [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    (X : TwoComplex V) (e : V ≃ W) : h1Err (X.relabel e) = h1Err X := by
  rw [h1Err_def, h1Err_def]; congr 1; ext r
  refine exists_congr fun n => ?_
  exact ((Cochain.relabelEquiv X e).exists_congr fun α => by
    simp [α.defect_relabel isConjInvariant_movedNorm e]).symm

/-- {name}`h1Err` on the complete complex is preserved along any bijection $`V \simeq W`. -/
theorem h1Err_complete_congr [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    (e : V ≃ W) : h1Err (complete V) = h1Err (complete W) := by
  rw [← relabel_complete e, h1Err_relabel (complete V) e]

/-- {lean}`h1Err (complete V)` depends on {lean}`V` only through {lean}`Fintype.card V`. -/
theorem h1Err_complete_eq_of_card_eq [Fintype V] [LinearOrder V] [Fintype W] [LinearOrder W]
    (hcard : Fintype.card V = Fintype.card W) : h1Err (complete V) = h1Err (complete W) :=
  h1Err_complete_congr (Fintype.equivOfCardEq hcard)

end CrossDegreeCheegerInvariance

end TauCeti

end
