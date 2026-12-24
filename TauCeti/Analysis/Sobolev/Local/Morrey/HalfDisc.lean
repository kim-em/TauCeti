/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Morrey
public import TauCeti.Analysis.Sobolev.Local.Reflection
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
import TauCeti.MeasureTheory.Function.LocalRepresentative
import scripts.DocRoles

set_option doc.verso true

/-!
# Morrey's embedding on half-discs

Let $`\Omega \subseteq \mathbb{C}` be open and let $`U = \Omega \cap \{0 \le \operatorname{im}\}` be
the corresponding relatively open subset of the closed upper half-plane. The local Sobolev class
{name}`TauCeti.MemWkpLoc` (with parameters $`p`, $`U`, $`k`) tests weak derivatives on the interior
$`\Omega \cap \{0 < \operatorname{im}\}` and imposes $`L^p` bounds on compact subsets of $`U`, which
may reach the real axis. This file proves Morrey's embedding up to the real axis: for
$`2 < p \le \infty` and a finite-dimensional codomain, a map in
{name (full := TauCeti.MemWkpLoc)}`MemWkpLoc` (with parameters $`p`, $`U`, $`1`) has a
representative that is continuous on $`U` and Hölder continuous with exponent $`1 - 2 / p` on
compact subsets of $`U`, with the local Morrey inequality across the axis.

The representative is {forward}`TauCeti.halfPlanePreciseRepresentative` applied to $`u`, the precise
representative of the even reflection
{forward_lean (ns := TauCeti)}`TauCeti.planarReflection (higherReflectionCoeff 1) u` of $`u` across
the real axis. In the open upper half-plane it is the precise representative of $`u` itself
({forward}`TauCeti.halfPlanePreciseRepresentative_of_im_pos`). The proof reflects: the reflection is
in $`W^{1,p}_{\mathrm{loc}}` of the reflection core of $`\Omega`, an open neighbourhood of $`U` in
$`\Omega` that is stable under the node dilations of points below the real axis
({name}`TauCeti.MemWkpLoc.planarReflection_higherReflectionCoeff_reflectionCore`, in
{module}`TauCeti.Analysis.Sobolev.Local.Reflection`). The interior Morrey theorems of
{module}`TauCeti.Analysis.Sobolev.Local.Morrey` then apply to the reflection.

At higher order, for $`2 < p` a map in {name (full := TauCeti.MemWkpLoc)}`MemWkpLoc` (with
parameters $`p`, $`U`, $`k + 1`) agrees almost everywhere on $`U` with a map that is $`C^k` on an
open neighbourhood of $`U` in $`\Omega`, so $`C^k` up to the real axis, and whose $`k`-th derivative
is Hölder continuous with exponent $`1 - 2 / p` on compact subsets of $`U`. Here the
order-$`(k + 1)` reflection
{forward_lean (ns := TauCeti)}`TauCeti.planarReflection (higherReflectionCoeff (k + 1)) u` is in
$`W^{k+1,p}_{\mathrm{loc}}` of a neighbourhood of $`U`, and the interior higher-order Morrey
theorems of {module}`TauCeti.Analysis.Sobolev.Local.Morrey.Higher` apply to it. Such a
representative is unique on $`U` together with its derivatives up to order $`k`, including on the
real axis, because $`U` lies in the closure of the upper half
$`\Omega \cap \{0 < \operatorname{im}\}`, where two continuous representatives agree. For every
$`p`, the derivatives of a $`C^k` representative up to the axis lie in the half-disc classes of the
corresponding lower orders, with $`L^p` bounds reaching the axis: apply
{name}`TauCeti.MemWkpLoc.hasWeakFDerivOn_fderiv_of_contDiffOn` and
{name}`TauCeti.MemWkpLoc.iteratedFDeriv_of_contDiffOn` with
{name (scope := "TauCeti.MeasureTheory.Measure.Lebesgue.Complex")}`TauCeti.inter_setOf_im_nonneg_ae_eq_interior`.
This is the form in which regularity up to the boundary is iterated.

The converse fails: $`z \mapsto \sqrt{\operatorname{Im} z}` is continuous on the closed half-disc
and in $`W^{1,p}_{\mathrm{loc}}` of the open half-disc for every $`p`
({name (scope := "TauCeti.Analysis.Sobolev.Local.Examples")}`TauCeti.memWkpLoc_sqrt_im_ball_inter_im_pos`),
but not in $`\operatorname{MemWkpLoc}(p, B(0, 1) \cap \{0 \le \operatorname{im}\}, 1)` for
$`p \ge 2`
({name (scope := "TauCeti.Analysis.Sobolev.Local.Examples")}`TauCeti.memWkpLoc_sqrt_im_iff`).

## Main declarations

* {forward}`TauCeti.halfPlanePreciseRepresentative`: the representative up to the real axis.
* {forward}`TauCeti.MemWkpLoc.continuousOn_halfPlanePreciseRepresentative` and
  {forward}`TauCeti.MemWkpLoc.ae_eq_halfPlanePreciseRepresentative`: it is a continuous
  representative.
* {forward}`TauCeti.MemWkpLoc.memWkpLoc_top_inter_setOf_im_nonneg`: for $`p > 2`, $`W^{k+1,p}` up to
  the axis embeds in $`W^{k,\infty}` up to the axis.
* {forward}`TauCeti.MemWkpLoc.exists_holderOnWith_halfPlanePreciseRepresentative_of_isCompact`:
  Hölder continuity with exponent $`1 - 2 / p` on compact subsets of
  $`\Omega \cap \{0 \le \operatorname{im}\}`; the endpoint $`p = \infty` is
  {forward}`TauCeti.MemWkpLoc.exists_lipschitzOnWith_halfPlanePreciseRepresentative_of_isCompact`.
* {forward}`TauCeti.MemWkpLoc.exists_dist_halfPlanePreciseRepresentative_le`: the local Morrey
  inequality on conjugation-invariant domains, bounded by the $`L^p` norm of the derivative on the
  upper half of a disc and its mirror image.
* {forward}`TauCeti.MemWkpLoc.exists_contDiffOn_ae_eq_inter_setOf_im_nonneg`: for $`p > 2`, a map in
  $`\operatorname{MemWkpLoc}(p, \Omega \cap \{0 \le \operatorname{im}\}, k + 1)` has a
  representative that is $`C^k` on an open neighbourhood of
  $`\Omega \cap \{0 \le \operatorname{im}\}`.
* {forward}`TauCeti.MemWkpLoc.contDiffOn_of_continuousOn_inter_setOf_im_nonneg`: for $`p > 2`, a
  continuous map in $`\operatorname{MemWkpLoc}(p, \Omega \cap \{0 \le \operatorname{im}\}, k + 1)`
  is $`C^k` on $`\Omega \cap \{0 \le \operatorname{im}\}`.
* {forward}`TauCeti.MemWkpLoc.exists_holderOnWith_iteratedFDeriv_of_isCompact_inter_setOf_im_nonneg`:
  the $`k`-th derivative of such a representative is Hölder continuous with exponent $`1 - 2 / p` on
  compact subsets of $`\Omega \cap \{0 \le \operatorname{im}\}`.
* {forward}`TauCeti.eqOn_iteratedFDeriv_inter_setOf_im_nonneg_of_ae_eq`: $`C^k` representatives up
  to the axis have the same derivatives of order at most $`k` on
  $`\Omega \cap \{0 \le \operatorname{im}\}`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1 (Sobolev spaces on half-discs).
* R. A. Adams, J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 5.19 (extension by
  reflection).
-/

public section

noncomputable section

open Metric Set MeasureTheory TopologicalSpace TauCeti.MeasureTheory Complex
open scoped ENNReal NNReal ComplexConjugate

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens ℂ}
  {u : ℂ → F}

/-! ### The representative up to the real axis -/

variable (u) in
/-- The representative of a half-disc Sobolev map up to the real axis: the precise representative of
its even reflection {lean}`TauCeti.planarReflection (higherReflectionCoeff 1) u` across the real
axis. In the open upper half-plane it is the precise representative of {lean}`u`
({forward}`TauCeti.halfPlanePreciseRepresentative_of_im_pos`); for
$`u \in \operatorname{MemWkpLoc}(p, \Omega \cap \{0 \le \operatorname{im}\}, 1)` with $`p > 2` it is
continuous on $`\Omega \cap \{0 \le \operatorname{im}\}`
({forward}`TauCeti.MemWkpLoc.continuousOn_halfPlanePreciseRepresentative`). -/
def halfPlanePreciseRepresentative : ℂ → F :=
  preciseRepresentative volume (TauCeti.planarReflection (higherReflectionCoeff 1) u)

variable (u) in
/-- The defining equation of {name}`TauCeti.halfPlanePreciseRepresentative`: the precise
representative of the even reflection. -/
theorem halfPlanePreciseRepresentative_def :
    halfPlanePreciseRepresentative u =
      preciseRepresentative volume (TauCeti.planarReflection (higherReflectionCoeff 1) u) := by
  rw [halfPlanePreciseRepresentative]

/-- Off the real axis the representative is the precise representative of {lean}`u`: the reflection
agrees with {lean}`u` on the open upper half-plane. -/
theorem halfPlanePreciseRepresentative_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    halfPlanePreciseRepresentative u z = preciseRepresentative volume u z :=
  preciseRepresentative_congr_ae_nhds ((isOpen_lt continuous_const continuous_im).mem_nhds hz)
    (ae_restrict_of_forall_mem (measurableSet_lt measurable_const measurable_im) fun _ hw =>
      planarReflection_of_nonneg _ _ (le_of_lt hw))

/-- The representative {lean}`TauCeti.halfPlanePreciseRepresentative u` agrees with {lean}`u` almost
everywhere on $`\Omega \cap \{0 \le \operatorname{im}\}`. -/
theorem MemWkpLoc.ae_eq_halfPlanePreciseRepresentative [CompleteSpace F] (hp : 1 ≤ p)
    (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 u) :
    u =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] halfPlanePreciseRepresentative u := by
  have hV := hu.planarReflection_higherReflectionCoeff_reflectionCore hp
  have hU : MeasurableSet ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :=
    Ω.isOpen.measurableSet.inter (measurableSet_le measurable_const measurable_im)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    Ω.inter_setOf_im_nonneg_subset_reflectionCore
    (hV.memLpLoc.ae_eq_preciseRepresentative hp), ae_restrict_mem hU] with z hz hzU
  rw [halfPlanePreciseRepresentative_def, ← hz, planarReflection_of_nonneg _ _ hzU.2]

variable [FiniteDimensional ℝ F]

/-- *Continuity up to the real axis.* For $`2 < p`, the representative
{lean}`TauCeti.halfPlanePreciseRepresentative u` of
{lean}`MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 u` is continuous on
$`\Omega \cap \{0 \le \operatorname{im}\}`. -/
theorem MemWkpLoc.continuousOn_halfPlanePreciseRepresentative (hp : 2 < p)
    (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 u) :
    ContinuousOn (halfPlanePreciseRepresentative u) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :=
  ((hu.planarReflection_higherReflectionCoeff_reflectionCore (one_le_two.trans hp.le))
    |>.continuousOn_preciseRepresentative hp).mono Ω.inter_setOf_im_nonneg_subset_reflectionCore

/-- *$`W^{1,p}` is locally bounded up to the real axis.* For $`2 < p`, a map in
{lean}`MemWkpLoc (F := F) p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1` is locally $`L^{\infty}` on
$`\Omega \cap \{0 \le \operatorname{im}\}`, including near the axis: it agrees almost everywhere
with the continuous representative {lean}`TauCeti.halfPlanePreciseRepresentative u`. -/
theorem MemWkpLoc.memLpLoc_top_inter_setOf_im_nonneg (hp : 2 < p)
    (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 u) :
    MemLpLoc ⊤ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) u :=
  (hu.continuousOn_halfPlanePreciseRepresentative hp).memLpLoc.congr_ae
    (hu.ae_eq_halfPlanePreciseRepresentative (one_le_two.trans hp.le)).symm

/-- *Sobolev embedding into $`W^{k,\infty}` up to the real axis.* For $`2 < p`, a map in
$`\operatorname{MemWkpLoc}(p, \Omega \cap \{0 \le \operatorname{im}\}, k + 1)` is in
{lean}`MemWkpLoc (F := F) ⊤ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k`: each weak derivative of order at most
{lean}`k` is in $`W^{1,p}` up to the axis, hence locally bounded there. -/
theorem MemWkpLoc.memWkpLoc_top_inter_setOf_im_nonneg {k : ℕ} (hp : 2 < p)
    (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u) :
    MemWkpLoc ⊤ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k u := by
  induction k generalizing F with
  | zero => exact memWkpLoc_zero_iff.2 (hu.memLpLoc_top_inter_setOf_im_nonneg hp)
  | succ k ih =>
    obtain ⟨-, D, hD, hDk⟩ := memWkpLoc_succ_iff.1 hu
    exact memWkpLoc_succ_iff.2 ⟨(hu.of_le (by omega)).memLpLoc_top_inter_setOf_im_nonneg hp,
      D, hD, ih hDk⟩

/-- *Morrey's embedding up to the real axis.* For $`2 < p \le \infty`, the representative
{lean}`TauCeti.halfPlanePreciseRepresentative u` of
{lean}`MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 u` is Hölder continuous with exponent
$`1 - 2 / p` on every compact subset of $`\Omega \cap \{0 \le \operatorname{im}\}`, including
compact sets meeting the real axis. -/
theorem MemWkpLoc.exists_holderOnWith_halfPlanePreciseRepresentative_of_isCompact (hp : 2 < p)
    (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 u) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - 2 / p).toNNReal
      (halfPlanePreciseRepresentative u) K :=
  (hu.planarReflection_higherReflectionCoeff_reflectionCore (one_le_two.trans hp.le))
    |>.exists_holderOnWith_preciseRepresentative_of_isCompact hp hK
      (hKU.trans Ω.inter_setOf_im_nonneg_subset_reflectionCore)

/-- *$`W^{1,\infty}` maps on half-discs are Lipschitz up to the real axis.* At $`p = \infty` the
representative {lean}`TauCeti.halfPlanePreciseRepresentative u` is Lipschitz on every compact subset
of $`\Omega \cap \{0 \le \operatorname{im}\}`. -/
theorem MemWkpLoc.exists_lipschitzOnWith_halfPlanePreciseRepresentative_of_isCompact
    (hu : MemWkpLoc ∞ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 u) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    ∃ C : ℝ≥0, LipschitzOnWith C (halfPlanePreciseRepresentative u) K :=
  (hu.planarReflection_higherReflectionCoeff_reflectionCore le_top)
    |>.exists_lipschitzOnWith_preciseRepresentative_of_isCompact hK
      (hKU.trans Ω.inter_setOf_im_nonneg_subset_reflectionCore)

/-! ### The local Morrey inequality across the real axis -/

/-- *The local Morrey inequality across the real axis.* Let $`2 < p \le \infty` and
$`\alpha = 1 - 2 / p`. There is a constant $`C > 0`, depending only on {lean}`p` and {lean}`F`, such
that the following holds. Let $`\Omega` be open and invariant under complex conjugation, let
$`u \in \operatorname{MemWkpLoc}(p, \Omega \cap \{0 \le \operatorname{im}\}, 1)` with weak
derivative $`D` on $`\Omega \cap \{0 < \operatorname{im}\}`, and let $`x, y` be points with
$`\operatorname{closedBall}(x, \rho) \subseteq \Omega`, $`\rho = 2 |x - y|`. Then the representative
$`u^*`, that is {name}`TauCeti.halfPlanePreciseRepresentative` of $`u`, satisfies

$`\|u^*(x) - u^*(y)\| \le C \|D\|_{L^p((B(x, \rho) \cup B(\operatorname{conj}(x), \rho)) \cap \{0 \le \operatorname{im}\})} |x - y|^{\alpha}`.

The mirror disc $`B(\operatorname{conj}(x), \rho)` enters because the even reflection samples the
lower half of $`B(x, \rho)` at its conjugate points. -/
theorem MemWkpLoc.exists_dist_halfPlanePreciseRepresentative_le (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens ℂ}, (∀ z ∈ Ω, conj z ∈ Ω) → ∀ {u : ℂ → F}
      {D : ℂ → ℂ →L[ℝ] F}, MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 u →
      HasWeakFDerivOn volume (Opens.interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) u D →
      ∀ {x y : ℂ}, closedBall x (2 * dist x y) ⊆ Ω →
        dist (halfPlanePreciseRepresentative u x) (halfPlanePreciseRepresentative u y) ≤
          C * (eLpNorm D p (volume.restrict
            ((ball x (2 * dist x y) ∪ ball (conj x) (2 * dist x y)) ∩ {z | 0 ≤ z.im}))).toReal *
            dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
  have hp1 : 1 ≤ p := one_le_two.trans hp.le
  obtain ⟨C, hC, h⟩ := MemWkpLoc.exists_dist_preciseRepresentative_le (F := F) hp
  refine ⟨2 * C, by positivity, fun {Ω} hΩ {u D} hu hD {x y} hxy => ?_⟩
  set ρ := 2 * dist x y
  set S : Set ℂ := ball x ρ ∪ ball (conj x) ρ
  set H : Set ℂ := {z | 0 ≤ z.im}
  set Dr := planarReflectionFDeriv (higherReflectionCoeff 1) D with hDr_def
  have hconj := imDilation_higherReflectionNode_fin_one_mem fun z hz _ => hΩ z hz
  have hDp := hu.memLpLoc_of_hasWeakFDerivOn_inter_setOf_im_nonneg hD
  have hext := hu.planarReflection_higherReflectionCoeff hp1 hconj
  have hDr : HasWeakFDerivOn volume Ω (TauCeti.planarReflection (higherReflectionCoeff 1) u)
      (Dr) :=
    hD.planarReflection hconj (hu.memLpLoc.mono_exponent hp1) (hDp.mono_exponent hp1)
      (by simp [higherReflectionCoeff_one])
  -- The reflected derivative is bounded pointwise by the reflection of `‖D‖`.
  have hpt (z : ℂ) :
      ‖Dr z‖ ≤ TauCeti.planarReflection (higherReflectionCoeff 1) (fun w => ‖D w‖) z := by
    rw [hDr_def]
    rcases le_or_gt 0 z.im with hz | hz
    · rw [planarReflectionFDeriv_of_nonneg _ _ hz, planarReflection_of_nonneg _ _ hz]
    · rw [planarReflectionFDeriv_of_neg _ _ hz, planarReflection_of_neg _ _ hz]
      simp only [Fin.sum_univ_one, higherReflectionCoeff_one, one_smul]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right
        (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_))
      rw [one_mul]
      refine norm_imDilation_le ?_ w
      rw [higherReflectionNode_eq]
      simp
  have hS : ∀ z ∈ S, z.im < 0 → ∀ j : Fin 1, imDilation (higherReflectionNode j) z ∈ S := by
    intro z hz _ j
    rw [imDilation_higherReflectionNode_fin_one]
    rcases hz with hz | hz
    · right
      rwa [mem_ball, Complex.dist_conj_conj]
    · left
      rwa [mem_ball, ← Complex.dist_conj_conj, Complex.conj_conj]
  have hbound : planarReflectionBound (higherReflectionCoeff 1) p = 2 := by
    rw [planarReflectionBound_higherReflectionCoeff, higherReflectionBound_eq]
    simp [higherReflectionCoeff_one, higherReflectionNode_eq]
    norm_num
  -- `D` is `Lᵖ` on `S ∩ H`: `S ∩ H` lies in a compact subset of `Ω ∩ H`.
  have hDS : MemLp D p (volume.restrict (S ∩ H)) := by
    have hxy' : closedBall (conj x) ρ ⊆ Ω := fun z hz => by
      have hz' : conj z ∈ closedBall x ρ := by
        rwa [mem_closedBall, ← Complex.dist_conj_conj, Complex.conj_conj]
      simpa using hΩ _ (hxy hz')
    have hK : IsCompact ((closedBall x ρ ∪ closedBall (conj x) ρ) ∩ H) :=
      ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).inter_right
        (isClosed_le continuous_const continuous_im)
    refine ((memLpLoc_iff.1 hDp _ (inter_subset_inter_left _ (union_subset hxy hxy')) hK)
      |>.mono_measure (Measure.restrict_mono (inter_subset_inter_left _
        (union_subset_union ball_subset_closedBall ball_subset_closedBall)) le_rfl))
  have hDrm : AEStronglyMeasurable Dr (volume.restrict (ball x ρ)) :=
    ((memLpLoc_iff.1 (hext.memLpLoc_of_hasWeakFDerivOn hDr) _ hxy (isCompact_closedBall _ _))
      |>.mono_measure (Measure.restrict_mono ball_subset_closedBall le_rfl)).aestronglyMeasurable
  have hle : eLpNorm Dr p (volume.restrict (ball x ρ)) ≤
      2 * eLpNorm D p (volume.restrict (S ∩ H)) :=
    calc eLpNorm Dr p (volume.restrict (ball x ρ))
        ≤ eLpNorm (TauCeti.planarReflection (higherReflectionCoeff 1) (fun w => ‖D w‖)) p
          (volume.restrict (ball x ρ)) := eLpNorm_mono_real hDrm hpt
      _ ≤ eLpNorm (TauCeti.planarReflection (higherReflectionCoeff 1) (fun w => ‖D w‖)) p
          (volume.restrict S) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_left le_rfl)
      _ ≤ 2 * eLpNorm (fun w => ‖D w‖) p (volume.restrict (S ∩ H)) := by
          rw [← hbound]
          exact eLpNorm_planarReflection_le hp1 hS _ _
      _ = 2 * eLpNorm D p (volume.restrict (S ∩ H)) := by
          rw [eLpNorm_norm]
          exact hDS.aestronglyMeasurable
  refine (h hext hDr hxy).trans ?_
  have hle' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hDS.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hle'
  calc C * (eLpNorm Dr p (volume.restrict (ball x ρ))).toReal *
        dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ)
      ≤ C * (2 * (eLpNorm D p (volume.restrict (S ∩ H))).toReal) *
        dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by gcongr
    _ = _ := by ring

/-! ### Higher order -/

section Higher

variable {k : ℕ} {g g₁ g₂ : ℂ → F}

omit [FiniteDimensional ℝ F] in
/-- *Representatives up to the real axis are unique, with their derivatives.* If {lean}`g₁` and
{lean}`g₂` are $`C^k` on open sets containing $`\Omega \cap \{0 \le \operatorname{im}\}` and agree
almost everywhere on $`\Omega \cap \{0 \le \operatorname{im}\}`, then their derivatives of every
order $`i \le k` agree at every point of $`\Omega \cap \{0 \le \operatorname{im}\}`, including the
points of the real axis. -/
theorem eqOn_iteratedFDeriv_inter_setOf_im_nonneg_of_ae_eq {V₁ V₂ : Set ℂ} (hV₁ : IsOpen V₁)
    (hV₂ : IsOpen V₂) (hUV₁ : (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ V₁)
    (hUV₂ : (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ V₂) (hg₁ : ContDiffOn ℝ k g₁ V₁)
    (hg₂ : ContDiffOn ℝ k g₂ V₂) (h : g₁ =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] g₂)
    {i : ℕ} (hi : i ≤ k) :
    EqOn (iteratedFDeriv ℝ i g₁) (iteratedFDeriv ℝ i g₂) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :=
  eqOn_iteratedFDeriv_of_ae_eq (subset_closure_interior_inter_setOf_im_nonneg Ω.isOpen) hV₁ hV₂
    hUV₁ hUV₂ hg₁ hg₂ h (by exact_mod_cast hi)

/-- The reflection of {lean}`MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u` lies in
$`W^{k+1,p}_{\mathrm{loc}}` of an open set $`V` between $`\Omega \cap \{0 \le \operatorname{im}\}`
and {lean}`Ω`, and has a $`C^k` representative on $`V`, which is also a representative of {lean}`u`
on $`\Omega \cap \{0 \le \operatorname{im}\}`. -/
private theorem MemWkpLoc.exists_planarReflection_contDiffOn_ae_eq (hp : 2 < p)
    (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u) :
    ∃ V : Opens ℂ, (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ V ∧ (V : Set ℂ) ⊆ Ω ∧
      MemWkpLoc p V (k + 1) (TauCeti.planarReflection (higherReflectionCoeff (k + 1)) u) ∧
      ∃ g : ℂ → F, ContDiffOn ℝ k g V ∧
        TauCeti.planarReflection (higherReflectionCoeff (k + 1)) u =ᵐ[volume.restrict V] g ∧
        u =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] g := by
  have hUV := Ω.inter_setOf_im_nonneg_subset_reflectionCore
  have hV := hu.planarReflection_higherReflectionCoeff_reflectionCore (one_le_two.trans hp.le)
  obtain ⟨g, hg, hRg⟩ := hV.exists_contDiffOn_ae_eq hp
  refine ⟨Ω.reflectionCore, hUV, Ω.reflectionCore_le, hV, g, hg, hRg, ?_⟩
  have hU : MeasurableSet ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :=
    Ω.isOpen.measurableSet.inter (measurableSet_le measurable_const measurable_im)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hUV hRg, ae_restrict_mem hU] with z hz hzU
  rw [← hz, planarReflection_of_nonneg _ _ hzU.2]

/-- *Morrey's embedding $`W^{k+1,p} \subseteq C^k` up to the real axis.* For $`2 < p`, a map
{lean}`MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u` agrees almost everywhere on
$`\Omega \cap \{0 \le \operatorname{im}\}` with a map $`g` that is $`C^k` on an open set $`V` with
$`\Omega \cap \{0 \le \operatorname{im}\} \subseteq V \subseteq \Omega`: the representative is
$`C^k` up to the real axis, and extends as a $`C^k` map across it. Its derivatives on
$`\Omega \cap \{0 \le \operatorname{im}\}` do not depend on the choice of $`g`
({name}`TauCeti.eqOn_iteratedFDeriv_inter_setOf_im_nonneg_of_ae_eq`), and the {lean}`k`-th
derivative is Hölder continuous with exponent $`1 - 2 / p` on compact subsets of
$`\Omega \cap \{0 \le \operatorname{im}\}`
({forward}`TauCeti.MemWkpLoc.exists_holderOnWith_iteratedFDeriv_of_isCompact_inter_setOf_im_nonneg`).
-/
theorem MemWkpLoc.exists_contDiffOn_ae_eq_inter_setOf_im_nonneg (hp : 2 < p)
    (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u) :
    ∃ V : Opens ℂ, (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ V ∧ (V : Set ℂ) ⊆ Ω ∧ ∃ g : ℂ → F,
      ContDiffOn ℝ k g V ∧ u =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] g := by
  obtain ⟨V, hUV, hVΩ, -, g, hg, -, hug⟩ := hu.exists_planarReflection_contDiffOn_ae_eq hp
  exact ⟨V, hUV, hVΩ, g, hg, hug⟩

/-- *Continuous representatives are $`C^k` up to the real axis.* For $`2 < p`, a map
{lean}`MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u` that is continuous on
$`\Omega \cap \{0 \le \operatorname{im}\}` is $`C^k` on $`\Omega \cap \{0 \le \operatorname{im}\}`,
including at the points of the real axis: it agrees on $`\Omega \cap \{0 \le \operatorname{im}\}`
with the $`C^k` representative of
{name}`TauCeti.MemWkpLoc.exists_contDiffOn_ae_eq_inter_setOf_im_nonneg`, since
$`\Omega \cap \{0 \le \operatorname{im}\}` lies in the closure of its interior. -/
theorem MemWkpLoc.contDiffOn_of_continuousOn_inter_setOf_im_nonneg (hp : 2 < p)
    (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u)
    (hc : ContinuousOn u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})) :
    ContDiffOn ℝ k u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
  obtain ⟨V, hUV, -, g, hg, hug⟩ := hu.exists_contDiffOn_ae_eq_inter_setOf_im_nonneg hp
  exact (hg.mono hUV).congr (Measure.eqOn_of_ae_eq hug hc (hg.continuousOn.mono hUV)
    (subset_closure_interior_inter_setOf_im_nonneg Ω.isOpen))

/-- *Morrey's embedding at higher order up to the real axis.* If $`2 < p \le \infty`, {lean}`g` is
$`C^k` on an open set {lean}`V` and agrees almost everywhere on
$`\Omega \cap \{0 \le \operatorname{im}\}` with
{lean}`MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u`, then {lean}`iteratedFDeriv ℝ k g` is
Hölder continuous with exponent $`1 - 2 / p` on every compact subset of
{lean}`((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ∩ V`, including compact sets meeting the real axis: the
representative need only be smooth near the compact set. -/
theorem MemWkpLoc.exists_holderOnWith_iteratedFDeriv_of_isCompact_inter_setOf_im_nonneg
    (hp : 2 < p) (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 1) u) {V : Set ℂ}
    (hV : IsOpen V) (hg : ContDiffOn ℝ k g V)
    (hug : u =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] g) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (hKV : K ⊆ V) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - 2 / p).toNNReal (iteratedFDeriv ℝ k g) K := by
  obtain ⟨V₀, hUV₀, -, hR, g₀, hg₀, hRg₀, hug₀⟩ :=
    hu.exists_planarReflection_contDiffOn_ae_eq hp
  obtain ⟨C, hC⟩ :=
    hR.exists_holderOnWith_iteratedFDeriv_of_isCompact hp hg₀ hRg₀ hK (hKU.trans hUV₀)
  have hsub : ((Ω ⊓ ⟨V, hV⟩ : Opens ℂ) : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆
      (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} := fun z hz => ⟨hz.1.1, hz.2⟩
  have hug' : u =ᵐ[volume.restrict (((Ω ⊓ ⟨V, hV⟩ : Opens ℂ) : Set ℂ) ∩ {z | 0 ≤ z.im})] g :=
    ae_restrict_of_ae_restrict_of_subset hsub hug
  have hug₀' : u =ᵐ[volume.restrict (((Ω ⊓ ⟨V, hV⟩ : Opens ℂ) : Set ℂ) ∩ {z | 0 ≤ z.im})] g₀ :=
    ae_restrict_of_ae_restrict_of_subset hsub hug₀
  have hgg₀ := hug'.symm.trans hug₀'
  have heq := eqOn_iteratedFDeriv_inter_setOf_im_nonneg_of_ae_eq (Ω := Ω ⊓ ⟨V, hV⟩)
    hV V₀.isOpen (fun z hz => hz.1.2) (fun z hz => hUV₀ (hsub hz)) hg hg₀ hgg₀ le_rfl
  refine ⟨C, fun x hx y hy => ?_⟩
  rw [heq ⟨⟨(hKU hx).1, hKV hx⟩, (hKU hx).2⟩,
    heq ⟨⟨(hKU hy).1, hKV hy⟩, (hKU hy).2⟩]
  exact hC x hx y hy

end Higher

end TauCeti
