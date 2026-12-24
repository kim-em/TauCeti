/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.AubinLions.Basic
public import TauCeti.Analysis.Sobolev.GraphStep.LocalCompactness
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Normed.Group.CompactSupport
import TauCeti.Order.Filter.AtTopBot
import scripts.DocRoles

set_option doc.verso true

/-!
# The Aubin–Lions theorem on the whole space

Let $`E` be a finite-dimensional real inner product space with an additive Haar measure $`\mu`, and
$`F` a finite-dimensional real inner product space. Write $`H^1(E, F)` for the first-order Sobolev
space of $`F`-valued fields on $`E` (the graph space {name}`TauCeti.WeakDerivStep` for $`\mu` on
all of $`E`, with exponent $`2` and the identity of $`L^2(E, F)` as base), and $`H^{-1}(E, F)` for
its dual. A field $`u \in H^1(E, F)` acts on $`H^1(E, F)` through the $`L^2` pairing
$`v \mapsto \int \langle u, v \rangle`, which is the Gelfand dual of $`\iota` applied to $`\iota(u)`
for the field map $`\iota : H^1(E, F) \to L^2(E, F)`.

This file proves the local form of the Aubin–Lions theorem used on the whole space: for
$`1 \le p \le \infty`, a sequence $`u_n` bounded in $`L^p(a, b; H^1(E, F))`, whose time derivatives,
taken in $`H^{-1}(E, F)`, are bounded in $`L^r(a, b; H^{-1}(E, F))` for some $`r > 1`, has a
subsequence whose restrictions to $`B` converge in $`L^p(a, b; L^2(B, F))` for every bounded set
$`B \subseteq E`
({forward}`TauCeti.exists_subseq_forall_isBounded_tendsto_eLpNorm_restrictOfSubsetL_of_hasWeakLineDerivOn`).
This is the compactness step in the construction of Leray–Hopf weak solutions of the Navier–Stokes
equations on the whole space, with $`p = 2`.

The conclusion is only local, and global convergence in $`L^p(a, b; L^2(E, F))` fails in general.
When $`E` has positive dimension, pick a nonzero vector $`e \in E`: the translates $`u(\cdot - n e)`
of a fixed nonzero $`u \in H^1(E, F)`, constant in time, are bounded with zero time derivative, and
have no subsequence converging in $`L^2(E, F)`.

## Proof

Fix a smooth cutoff $`\chi` with compact support, equal to one on a ball. Multiplication by $`\chi`
followed by the field map, $`u \mapsto \chi u`, is a compact operator $`H^1(E, F) \to L^2(E, F)`
({name}`TauCeti.WeakDerivStep.isCompactOperator_comp_prevL_comp_smulLeftCLM`), and multiplication by
$`\chi` is symmetric for the $`L^2` pairing ({name}`TauCeti.WeakDerivStep.inner_prev_smulLeftCLM`).
The form of the abstract theorem with the time derivative in the dual,
{name}`IsCompactOperator.exists_subseq_tendsto_eLpNorm_of_hasWeakLineDerivOn_gelfandDual`, then
gives a subsequence along which $`\chi u_n` converges in $`L^p(a, b; L^2(E, F))`, hence $`u_n`
converges on the ball where $`\chi = 1`. A diagonal extraction over the balls of integer radius
gives one subsequence for every bounded set.

## References

* J.-L. Lions, _Quelques méthodes de résolution des problèmes aux limites non linéaires_,
  Dunod, 1969, Chapitre 1, Théorème 5.1.
* J. Simon, _Compact sets in the space $`L^p(0, T; B)`_, Ann. Mat. Pura Appl. *146* (1987),
  65–96, Corollary 4.
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {p r : ℝ≥0∞} {a b : ℝ}
  {M M' : ℝ≥0}
  {u : ℕ → ℝ → WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E))))}
  {u' : ℕ → ℝ → StrongDual ℝ
    (WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E)))))}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth function with compact support is bounded on {lean}`⊤ : Opens E`, the bound that
{name}`WeakDerivStep.smulLeftCLM` asks of a multiplier on the whole space. -/
private theorem exists_forall_mem_top_norm_le {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : ∃ C, ∀ x ∈ (⊤ : Opens E), ‖ψ x‖ ≤ C :=
  hψ.continuous.continuousOn.exists_forall_norm_le_of_hasCompactSupport (⊤ : Opens E).isOpen hc
    (subset_univ _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth function with compact support has bounded derivative on {lean}`⊤ : Opens E`, the
derivative bound that {name}`WeakDerivStep.smulLeftCLM` asks of a multiplier on the whole space. -/
private theorem exists_forall_mem_top_norm_fderiv_le {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : ∃ C, ∀ x ∈ (⊤ : Opens E), ‖fderiv ℝ ψ x‖ ≤ C :=
  (hψ.of_le (by exact_mod_cast le_top)).contDiffOn
    |>.exists_forall_norm_fderiv_le_of_hasCompactSupport (⊤ : Opens E).isOpen hc (subset_univ _)

/-- Multiplication by a smooth function {lean}`ψ` with compact support, as an operator on
$`H^1(E, F)`. -/
private noncomputable def cutoffL {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E)))) →L[ℝ]
      WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E)))) :=
  WeakDerivStep.smulLeftCLM ψ hψ.contDiffOn (exists_forall_mem_top_norm_le hψ hc)
    (exists_forall_mem_top_norm_fderiv_le hψ hc) fun _ _ ↦ rfl

/-- If $`\psi = 1` almost everywhere on {lean}`B`, then multiplication by {lean}`ψ` leaves the
restriction to {lean}`B` of the field of $`w \in H^1(E, F)` unchanged. -/
private theorem restrictOfSubsetL_prev_cutoffL {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {B : Set E} (hB : ∀ᵐ x ∂μ.restrict B, ψ x = 1)
    (w : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E))))) :
    Lp.restrictOfSubsetL (t := ((⊤ : Opens E) : Set E)) (subset_univ B)
        (WeakDerivStep.prev _ (cutoffL hψ hc w)) =
      Lp.restrictOfSubsetL (subset_univ B) (WeakDerivStep.prev _ w) := by
  have hψw : ⇑(WeakDerivStep.prev _ (cutoffL hψ hc w)) =ᵐ[μ.restrict (⊤ : Opens E)]
      fun x ↦ ψ x • WeakDerivStep.prev _ w x := by
    unfold cutoffL
    exact WeakDerivStep.prev_smulLeftCLM_ae _ _ _ _ w
  refine Lp.ext ?_
  filter_upwards
    [Lp.coeFn_restrictOfSubsetL (subset_univ B) (WeakDerivStep.prev _ (cutoffL hψ hc w)),
    Lp.coeFn_restrictOfSubsetL (subset_univ B) (WeakDerivStep.prev _ w),
    ae_mono (Measure.restrict_mono_set μ (subset_univ B)) hψw, hB] with x hx₁ hx₂ hx₃ hx
  rw [hx₁, hx₂, hx₃, hx, one_smul]

/-- The Aubin–Lions theorem on the whole space for the localized fields $`\psi u n`, where {lean}`ψ`
is a smooth function with compact support: a subsequence of $`\psi u n` converges in
$`L^p(a, b; L^2(E, F))`. -/
private theorem exists_subseq_tendsto_eLpNorm_prev_cutoffL {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hp : 1 ≤ p) (hr : 1 < r)
    (huM : ∀ n, eLpNorm (u n) p (volume.restrict (Ioo a b)) ≤ M)
    (hderiv : ∀ n, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (WeakDerivStep.prevL
        (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E))))).gelfandDual
          (WeakDerivStep.prev _ (u n t))) (u' n) 1)
    (hu'M : ∀ n, eLpNorm (u' n) r (volume.restrict (Ioo a b)) ≤ M') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → Lp F 2 (μ.restrict (⊤ : Opens E)),
      MemLp g p (volume.restrict (Ioo a b)) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ WeakDerivStep.prev _ (cutoffL hψ hc (u (φ n) t)) - g t) p
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
  have hm (v w : WeakDerivStep μ ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E))))) :
      ⟪WeakDerivStep.prevL _ (cutoffL hψ hc v), WeakDerivStep.prevL _ w⟫_ℝ =
        ⟪WeakDerivStep.prevL _ v, WeakDerivStep.prevL _ (cutoffL hψ hc w)⟫_ℝ := by
    simpa only [cutoffL, WeakDerivStep.prevL_apply] using
      WeakDerivStep.inner_prev_smulLeftCLM hψ.contDiffOn (exists_forall_mem_top_norm_le hψ hc)
        (exists_forall_mem_top_norm_fderiv_le hψ hc) (fun _ _ ↦ rfl) v w
  have hi : IsCompactOperator ((WeakDerivStep.prevL
      (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E))))).comp (cutoffL hψ hc)) := by
    simpa only [cutoffL, ContinuousLinearMap.id_comp] using
      WeakDerivStep.isCompactOperator_comp_prevL_comp_smulLeftCLM
        (T := ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E)))) (fun _ _ ↦ rfl)
        hψ.contDiffOn (exists_forall_mem_top_norm_le hψ hc)
        (exists_forall_mem_top_norm_fderiv_le hψ hc) hc (subset_univ _)
  obtain ⟨φ, hφ, g, hg, hconv⟩ :=
    hi.exists_subseq_tendsto_eLpNorm_of_hasWeakLineDerivOn_gelfandDual hm hp hr huM
      (fun n ↦ by simpa only [WeakDerivStep.prevL_apply] using hderiv n) hu'M
  exact ⟨φ, hφ, g, hg, by simpa only [WeakDerivStep.prevL_apply] using hconv⟩

/-- The Aubin–Lions theorem on the whole space, for the sets inside one ball: the subsequence
may depend on the radius. -/
private theorem exists_subseq_forall_subset_ball_tendsto_eLpNorm (hp : 1 ≤ p) (hr : 1 < r)
    (huM : ∀ n, eLpNorm (u n) p (volume.restrict (Ioo a b)) ≤ M)
    (hderiv : ∀ n, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (WeakDerivStep.prevL
        (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E))))).gelfandDual
          (WeakDerivStep.prev _ (u n t))) (u' n) 1)
    (hu'M : ∀ n, eLpNorm (u' n) r (volume.restrict (Ioo a b)) ≤ M') (R : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ B ⊆ ball (0 : E) R, ∃ g : ℝ → Lp F 2 (μ.restrict B),
      MemLp g p (volume.restrict (Ioo a b)) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ Lp.restrictOfSubsetL (t := ((⊤ : Opens E) : Set E))
          (subset_univ B) (WeakDerivStep.prev _ (u (φ n) t)) - g t) p
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
  -- A smooth cutoff `χ`, equal to one on `ball 0 R` and with compact support.
  let χ : ContDiffBump (0 : E) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  obtain ⟨φ, hφ, g, hg, hconv⟩ := exists_subseq_tendsto_eLpNorm_prev_cutoffL χ.contDiff
    χ.hasCompactSupport hp hr huM hderiv hu'M
  refine ⟨φ, hφ, fun B hB ↦ ?_⟩
  set L := Lp.restrictOfSubsetL (F := F) (μ := μ) (p := 2) (t := ((⊤ : Opens E) : Set E))
    (subset_univ B) with hL
  refine ⟨fun t ↦ L (g t), L.comp_memLp' hg, ?_⟩
  -- On `B`, `χ u = u`, and restriction to `B` does not increase norms.
  have hB' : ∀ᵐ x ∂μ.restrict B, x ∈ closedBall (0 : E) χ.rIn :=
    ae_mono (Measure.restrict_mono_set μ (hB.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (le_max_left R 1))))) (ae_restrict_mem measurableSet_closedBall)
  have hχB : ∀ᵐ x ∂μ.restrict B, χ x = 1 := hB'.mono fun _ hx ↦ χ.one_of_mem_closedBall hx
  have hL1 : ‖L‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Lp.norm_restrictOfSubsetL_le _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ ↦ zero_le)
    fun n ↦ ?_
  calc _ = eLpNorm (fun t ↦ L (WeakDerivStep.prev _
          (cutoffL χ.contDiff χ.hasCompactSupport (u (φ n) t)) - g t)) p
        (volume.restrict (Ioo a b)) := by
          simp only [map_sub, hL, restrictOfSubsetL_prev_cutoffL _ _ hχB]
    _ ≤ _ := L.eLpNorm_comp_le.trans (mul_le_of_le_one_left' hL1)

/-- *The Aubin–Lions theorem on the whole space, local form.* Let $`1 \le p \le \infty` and
$`1 < r \le \infty`. Let $`u(n)` be bounded in $`L^p(a, b; H^1(E, F))`, and let the
$`H^{-1}(E, F)`-valued functions $`t \mapsto (v \mapsto \int \langle u(n, t), v \rangle)` have weak
time derivatives $`u'(n)` on $`(a, b)` bounded in $`L^r(a, b; H^{-1}(E, F))`. Then for one
subsequence of $`u(n)`, the restrictions of the fields to $`B` ({name}`Lp.restrictOfSubsetL`)
converge in $`L^p(a, b; L^2(B, F))` for every bounded set $`B \subseteq E`. -/
theorem exists_subseq_forall_isBounded_tendsto_eLpNorm_restrictOfSubsetL_of_hasWeakLineDerivOn
    (hp : 1 ≤ p)
    (hr : 1 < r) (huM : ∀ n, eLpNorm (u n) p (volume.restrict (Ioo a b)) ≤ M)
    (hderiv : ∀ n, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (WeakDerivStep.prevL
        (ContinuousLinearMap.id ℝ (Lp F 2 (μ.restrict (⊤ : Opens E))))).gelfandDual
          (WeakDerivStep.prev _ (u n t))) (u' n) 1)
    (hu'M : ∀ n, eLpNorm (u' n) r (volume.restrict (Ioo a b)) ≤ M') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ B : Set E, Bornology.IsBounded B →
      ∃ g : ℝ → Lp F 2 (μ.restrict B), MemLp g p (volume.restrict (Ioo a b)) ∧
        Tendsto (fun n ↦ eLpNorm (fun t ↦ Lp.restrictOfSubsetL (t := ((⊤ : Opens E) : Set E))
            (subset_univ B) (WeakDerivStep.prev _ (u (φ n) t)) - g t) p
          (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
  -- Extract diagonally over the balls of radius `k`, passing to further subsequences.
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_antitone
    (P := fun k l ↦ ∀ B ⊆ ball (0 : E) k, ∃ g : ℝ → Lp F 2 (μ.restrict B),
      MemLp g p (volume.restrict (Ioo a b)) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ Lp.restrictOfSubsetL (t := ((⊤ : Opens E) : Set E))
          (subset_univ B) (WeakDerivStep.prev _ (u n t)) - g t) p
        (volume.restrict (Ioo a b))) l (𝓝 0))
    (fun _ _ _ hl h B hB ↦ (h B hB).imp fun _ hg ↦ ⟨hg.1, hg.2.mono_left hl⟩) fun k ψ _ ↦ by
      obtain ⟨ψ', hψ', h⟩ := exists_subseq_forall_subset_ball_tendsto_eLpNorm (u := fun n ↦ u (ψ n))
        hp hr (fun n ↦ huM (ψ n)) (fun n ↦ hderiv (ψ n)) (fun n ↦ hu'M (ψ n)) k
      exact ⟨ψ', hψ', fun B hB ↦ (h B hB).imp fun _ hg ↦ ⟨hg.1, tendsto_map'_iff.2 hg.2⟩⟩
  refine ⟨φ, hφ, fun B hB ↦ ?_⟩
  obtain ⟨R, hR⟩ := hB.subset_ball 0
  obtain ⟨k, hk⟩ := exists_nat_gt R
  exact (hP k B (hR.trans (ball_subset_ball hk.le))).imp fun _ hg ↦
    ⟨hg.1, tendsto_map'_iff.1 hg.2⟩

end TauCeti
