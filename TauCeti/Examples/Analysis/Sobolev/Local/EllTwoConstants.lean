/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Const
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: bounded sequences of $`\mathcal{l}^2`-valued Sobolev functions need not have convergent
subsequences

Let $`E` be a finite-dimensional real normed space with an additive Haar measure, and let $`e_j` =
{name}`lp.single` applied to $`2`, $`j` and $`1` be the standard orthonormal vectors of
$`\ell^2 = \ell^2(\mathbb{N}; \mathbb{R})`. The constant functions $`u_j(x) = e_j` on $`E`:

* are in $`W^{1,p}_{\mathrm{loc}}` with weak derivative $`0`, as constants
  ({name}`TauCeti.hasWeakFDerivOn_const`, {name}`TauCeti.memW1pLoc_const`; see the examples at the
  end of this file), with the same $`L^p` norm on every set as the constant function $`1`
  ({forward}`TauCeti.Examples.eLpNorm_ellTwoConst`), so on any set of finite measure (e.g. a ball)
  they are bounded in every $`W^{1,p}` norm;
* are pairwise at distance $`\sqrt{2}` at every point, $`\|e_j - e_k\| = \sqrt{2}` for $`j \ne k`
  ({name}`lp.dist_single_one_eq_sqrt_two`);
* hence have no subsequence converging in $`L^p` on a set of positive measure, for $`p \ne 0`
  ({forward}`TauCeti.Examples.not_tendsto_eLpNorm_ellTwoConst_sub`, from
  {name}`TauCeti.not_exists_tendsto_eLpNorm_const_sub`), and no subsequence converging uniformly on
  a nonempty set ({forward}`TauCeti.Examples.not_tendstoUniformlyOn_ellTwoConst`). These two
  statements and the $`L^p` norms hold on every measure space.

So, for Banach-valued Sobolev functions, Morrey continuity gives no Rellich compactness theorem:
bounded subsets of an infinite-dimensional target are not relatively compact.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti.Examples

/-- The constant function on {lean}`E` with value the {lean}`j`-th standard vector of
$`\ell^2(\mathbb{N}; \mathbb{R})`. -/
noncomputable abbrev ellTwoConst (E : Type*) (j : ℕ) : E → lp (fun _ : ℕ ↦ ℝ) 2 :=
  fun _ ↦ lp.single 2 j 1

/-- *No subsequence converges uniformly.* On a nonempty set, no subsequence of $`x \mapsto e_j`
converges uniformly to any function. -/
theorem not_tendstoUniformlyOn_ellTwoConst {X : Type*} {B : Set X} (hB : B.Nonempty) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (v : X → lp (fun _ : ℕ ↦ ℝ) 2) :
    ¬ TendstoUniformlyOn (fun i ↦ ellTwoConst X (φ i)) v atTop B := by
  intro h
  obtain ⟨x, hx⟩ := hB
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 h) (√2 / 2) (by positivity))
  have h1 := hN N le_rfl x hx
  have h2 := hN (N + 1) (by omega) x hx
  have h3 := dist_triangle_left (ellTwoConst X (φ N) x) (ellTwoConst X (φ (N + 1)) x) (v x)
  rw [lp.dist_single_one_eq_sqrt_two (hφ.injective.ne (by omega))] at h3
  linarith

variable {X : Type*} [MeasurableSpace X]

/-- The $`L^p` norm of $`x \mapsto e_j` on any set is that of the constant function $`1`. -/
theorem eLpNorm_ellTwoConst (j : ℕ) (p : ℝ≥0∞) (ν : Measure X) :
    eLpNorm (ellTwoConst X j) p ν = eLpNorm (fun _ : X ↦ (1 : ℝ)) p ν :=
  eLpNorm_congr_norm_ae aestronglyMeasurable_const aestronglyMeasurable_const
    (ae_of_all _ fun _ ↦ by rw [lp.norm_single (by norm_num), norm_one])

/-- *No subsequence converges in $`L^p`.* For $`p \ne 0` and a set {lean}`B` of positive measure, no
subsequence of $`x \mapsto e_j` converges in $`L^p(B)` to any function. -/
theorem not_tendsto_eLpNorm_ellTwoConst_sub {ν : Measure X} {p : ℝ≥0∞} (hp : p ≠ 0) {B : Set X}
    (hB : ν B ≠ 0) (φ : ℕ → ℕ) (hφ : StrictMono φ) (v : X → lp (fun _ : ℕ ↦ ℝ) 2) :
    ¬ Tendsto (fun i ↦ eLpNorm (ellTwoConst X (φ i) - v) p (ν.restrict B)) atTop (𝓝 0) := by
  have : NeZero (ν.restrict B) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  exact fun h ↦ not_exists_tendsto_eLpNorm_const_sub (x := fun n ↦ lp.single 2 n 1) hp
    (Real.sqrt_pos.2 two_pos)
    (fun _ _ hmn ↦ ((dist_eq_norm _ _).symm.trans (lp.dist_single_one_eq_sqrt_two hmn)).ge)
    ⟨φ, hφ, v, h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! $`x \mapsto e_j` has weak derivative $`0` and is in $`W^{1,p}_{\mathrm{loc}}` on every open set.
-/

example (j : ℕ) (Ω : Opens E) : HasWeakFDerivOn μ Ω (ellTwoConst E j) fun _ ↦ 0 :=
  hasWeakFDerivOn_const _

example (j : ℕ) (p : ℝ≥0∞) (Ω : Opens E) : MemW1pLoc p Ω (ellTwoConst E j) μ :=
  memW1pLoc_const _

end TauCeti.Examples
