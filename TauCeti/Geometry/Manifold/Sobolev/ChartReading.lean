/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Schwartz
public import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LocalizedChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.LocalizedChangeOfVariables
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Basic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the chart of a Sobolev or Besov reading of a function on a manifold

Let $`M` be a manifold modelled on $`\mathbb{R}^n`. A complex-valued smooth function $`u` on $`M` is
read in a chart $`e` of the maximal atlas through a cutoff $`\tau` as the Schwartz function
$`\tau \cdot (u \circ e^{-1})` on $`\mathbb{R}^n`
({name}`OpenPartialHomeomorph.cutoffPushforwardSchwartz`). This file shows that the $`H^{s,p}` norm
of such a reading is controlled by the reading in any other chart: if $`\Psi` is a cutoff $`\psi` in
a chart $`e'` read on $`M`, then for every real $`s` and $`1 < p < \infty`

$`\|\tau \cdot (\Psi(g) \circ e^{-1})\|_{H^{s,p}} \le C \|\psi \cdot (g \circ e'^{-1})\|_{H^{s,p}}`

({forward}`TauCeti.exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_mulLeft_le`), and
that the same holds for the Besov norms $`B^s_{p,q}`, $`1 \le p, q \le \infty`, among them the
Hölder–Zygmund norms $`\mathcal{C}^s = B^s_{\infty,\infty}`
({forward}`TauCeti.exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_mulLeft_le`). The reading
in $`e` is $`\theta \cdot (w \circ \kappa)` for the reading $`w` in $`e'`, the transition map
$`\kappa = e' \circ e^{-1}` and a cutoff $`\theta` with compact support in the source of $`\kappa`
({name}`OpenPartialHomeomorph.overlapCutoff`,
{forward}`TauCeti.cutoffPushforwardSchwartz_mulLeft_ofReal_cutoffPullback_apply`). So changing the
chart of a reading is bounded in every norm in which such localized changes of variables are bounded
({forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_mulLeft_le`), among them the norms of
$`H^{s,p}` ({name}`BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp`)
and of $`B^s_{p,q}` ({name}`TauCeti.BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp`).

The readings through a fixed cutoff $`\varphi` are all fixed in every $`H^t` by multiplication by
one Schwartz function
({forward}`TauCeti.exists_smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz`). So
readings bounded in $`H^s` through finitely many fixed cutoffs form a relatively compact set in
$`H^r` for $`r < s`, by Rellich's theorem for a common compact support
({forward}`TauCeti.isCompact_closure_image_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_of_norm_le`).

## Main results

* {forward}`TauCeti.cutoffPushforwardSchwartz_mulLeft_ofReal_cutoffPullback_apply`: the reading of
  $`\Psi g` in $`e` as a localized change of variables of the reading of $`g` in $`e'`.
* {forward}`TauCeti.exists_norm_cutoffPushforwardSchwartz_mulLeft_le`: changing the chart of a
  reading costs a constant in every norm in which localized changes of variables are bounded.
* {forward}`TauCeti.exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_mulLeft_le`:
  changing the chart of a reading costs a constant in the $`H^{s,p}` norm.
* {forward}`TauCeti.smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz`: a reading
  through a cutoff is fixed in $`H^t` by multiplication by a Schwartz function equal to $`1` on its
  support.
* {forward}`TauCeti.exists_smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz`: the
  readings through a cutoff are fixed in every $`H^t` by multiplication by one Schwartz function.
* {forward}`TauCeti.isCompact_closure_image_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_of_norm_le`:
  Rellich's theorem for chart readings, from $`H^s` to $`H^r` for $`r < s`.
* {forward}`TauCeti.exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_mulLeft_le`: changing the
  chart of a reading costs a constant in the $`B^s_{p,q}` norm.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds, defined through a partition of unity and charts).
* H. Triebel, _Theory of Function Spaces II_, Birkhäuser, 1992, §7.2 (Besov spaces on manifolds,
  defined through charts and a partition of unity).
-/

public section

noncomputable section

open Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap ENNReal Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- *A reading in a second chart.* Let {lean}`ψ` be a cutoff in a chart {lean}`e'`, with $`\Psi` the
smooth function $`\psi \circ e'` on {lean}`M`, extended by $`0`, {lean}`τ` a cutoff in a chart
{lean}`e` and {lean}`ψ₁` a cutoff in {lean}`e'` equal to $`1` near the support of {lean}`ψ`. The
reading $`\tau \cdot ((\Psi g) \circ e^{-1})` of $`\Psi g` in {lean}`e` is
$`\theta \cdot (w \circ \kappa)` for the reading $`w = \psi \cdot (g \circ e'^{-1})` of {lean}`g` in
{lean}`e'`, the transition map $`\kappa = e' \circ e^{-1}` and the cutoff
$`\theta = \tau \cdot (\psi_1 \circ \kappa)` ({name}`OpenPartialHomeomorph.overlapCutoff`), which
has compact support in the source of $`\kappa`. -/
theorem cutoffPushforwardSchwartz_mulLeft_ofReal_cutoffPullback_apply
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (τ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    {ψ₁ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (y : CoordinateSpace n) :
    e.cutoffPushforwardSchwartz he τ
        (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)) g) y =
      overlapCutoff he' he τ ψ₁ y • e'.cutoffPushforwardSchwartz he' ψ g (e.symm.trans e' y) := by
  rw [cutoffPushforwardSchwartz_apply, cutoffPushforwardSchwartz_apply, coe_trans,
    Function.comp_apply]
  by_cases hy : e.symm y ∈ e'.source
  · rw [overlapCutoff_apply_of_mem he' he τ ψ₁ hy, e'.left_inv hy]
    simp only [LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.ofReal_apply, cutoffPullback_one_apply_of_mem he' _ hy]
    by_cases hψ : ψ (e' (e.symm y)) = 0
    · simp [hψ]
    · rw [hψ₁.self_of_nhdsSet _ (subset_tsupport _ hψ), mul_one, ← Complex.real_smul]
  · rw [overlapCutoff_apply he' he, cutoffPullback_apply_of_notMem he' _ _ hy]
    simp [cutoffPullback_apply_of_notMem he' _ _ hy]

/-- *Changing the chart of a reading, in an abstract norm.* Let {lean}`L` be a map out of
$`\mathcal{S}(\mathbb{R}^n, \mathbb{C})` into a seminormed group in whose norm every localized
change of variables $`u \mapsto \theta \cdot (u \circ \kappa)` is bounded, {lean}`ψ` a cutoff in a
chart {lean}`e'`, with $`\Psi` the smooth function $`\psi \circ e'` on {lean}`M`, extended by $`0`,
and {lean}`τ` a cutoff in a chart {lean}`e`. There is a constant $`C` such that for every smooth
$`g` on {lean}`M`, the reading $`\tau \cdot ((\Psi g) \circ e^{-1})` of $`\Psi g` in {lean}`e`
satisfies

$`\|L (\tau \cdot ((\Psi g) \circ e^{-1}))\| \le C \|L (\psi \cdot (g \circ e'^{-1}))\|`. -/
theorem exists_norm_cutoffPushforwardSchwartz_mulLeft_le {X G : Type*} [SeminormedAddCommGroup X]
    [FunLike G 𝓢(CoordinateSpace n, ℂ) X] (L : G)
    (hL : ∀ {κ : OpenPartialHomeomorph (CoordinateSpace n) (CoordinateSpace n)},
      ContDiffOn ℝ ∞ κ κ.source → ContDiffOn ℝ ∞ κ.symm κ.target →
      ∀ {θ : CoordinateSpace n → ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ κ.source → ∃ C, ∀ u v : 𝓢(CoordinateSpace n, ℂ),
          (∀ x, v x = θ x • u (κ x)) → ‖L v‖ ≤ C * ‖L u‖)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (τ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ∃ C, ∀ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖L (e.cutoffPushforwardSchwartz he τ
          (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)) g))‖ ≤
        C * ‖L (e'.cutoffPushforwardSchwartz he' ψ g)‖ := by
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨e'.target, e'.open_target⟩) (n := ⊤) ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  obtain ⟨hθ, hθc, hθs⟩ := overlapCutoff_spec he' he τ ψ₁
  obtain ⟨C, hC⟩ := hL (contDiffOn_symm_trans_of_mem_maximalAtlas he he')
    (fun _ hz ↦ (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he he' hz).contDiffWithinAt)
    hθ hθc hθs
  exact ⟨C, fun g ↦ hC _ _
    (cutoffPushforwardSchwartz_mulLeft_ofReal_cutoffPullback_apply he he' τ ψ hψ₁ g)⟩

/-- *Changing the chart of a reading.* Let {lean}`ψ` be a cutoff in a chart {lean}`e'`, with $`\Psi`
the smooth function $`\psi \circ e'` on {lean}`M`, extended by $`0`, and {lean}`τ` a cutoff in a
chart {lean}`e`. For every real {lean}`s` and $`1 < p < \infty` there is a constant $`C` such that
for every smooth $`g` on {lean}`M`, the reading $`\tau \cdot ((\Psi g) \circ e^{-1})` of $`\Psi g`
in {lean}`e` satisfies

$`\|\tau \cdot (\Psi(g) \circ e^{-1})\|_{H^{s,p}} \le C \|\psi \cdot (g \circ e'^{-1})\|_{H^{s,p}}`.
-/
theorem exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_mulLeft_le
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (τ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) :
    ∃ C, ∀ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM s p (e.cutoffPushforwardSchwartz he τ
          (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)) g))‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s p (e'.cutoffPushforwardSchwartz he' ψ g)‖ :=
  exists_norm_cutoffPushforwardSchwartz_mulLeft_le _ (fun hκ hκ' _ hθ hθc hθs ↦
    BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc
      hθs hp hp_top s) he he' τ ψ

/-- *Changing the chart of a Besov reading.* Let {lean}`ψ` be a cutoff in a chart {lean}`e'`, with
$`\Psi` the smooth function $`\psi \circ e'` on {lean}`M`, extended by $`0`, and {lean}`τ` a cutoff
in a chart {lean}`e`. For every real {lean}`s` and all $`1 \le p, q \le \infty` there is a constant
$`C` such that for every smooth $`g` on {lean}`M`, the reading $`\tau \cdot ((\Psi g) \circ e^{-1})`
of $`\Psi g` in {lean}`e` satisfies

$`\|\tau \cdot (\Psi(g) \circ e^{-1})\|_{B^s_{p,q}} \le C \|\psi \cdot (g \circ e'^{-1})\|_{B^s_{p,q}}`.
-/
theorem exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_mulLeft_le
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (τ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (φ : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] :
    ∃ C, ∀ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p q (e.cutoffPushforwardSchwartz he τ
          (LinearMap.mulLeft ℂ (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)) g))‖ ≤
        C * ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p q (e'.cutoffPushforwardSchwartz he' ψ g)‖ :=
  exists_norm_cutoffPushforwardSchwartz_mulLeft_le _ (fun hκ hκ' _ hθ hθc hθs ↦
    BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs φ s p q) he he'
    τ ψ

omit [T2Space M] in
/-- *Cutoffs equal to one on the support fix a reading.* If a Schwartz function {lean}`θ` equals
$`1` on the support of a cutoff {lean}`φ` in a chart {lean}`e`, then multiplication by {lean}`θ`
fixes the reading $`\varphi \cdot (u \circ e^{-1})` of every smooth function {lean}`u` on {lean}`M`
in $`H^t(\mathbb{R}^n)`. -/
theorem smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {θ : 𝓢(CoordinateSpace n, ℂ)}
    (hθ : EqOn θ 1 (tsupport φ)) (t : ℝ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    BesselPotentialSpace.smulLeftCLM t θ
        (SchwartzMap.toBesselPotentialSpaceCLM t 2 (e.cutoffPushforwardSchwartz he φ u)) =
      SchwartzMap.toBesselPotentialSpaceCLM t 2 (e.cutoffPushforwardSchwartz he φ u) := by
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  congr 1
  ext y
  rw [SchwartzMap.smulLeftCLM_apply_apply θ.hasTemperateGrowth, cutoffPushforwardSchwartz_apply]
  by_cases hy : φ y = 0
  · simp [hy]
  · rw [hθ (subset_tsupport _ hy), Pi.one_apply, one_smul]

omit [T2Space M] in
/-- *A reading is fixed by a Schwartz cutoff.* For a cutoff {lean}`φ` in a chart {lean}`e`, there is
a Schwartz function $`\chi`, independent of the function $`u` on {lean}`M` and of $`t`, such that
multiplication by $`\chi` fixes the reading $`\varphi \cdot (u \circ e^{-1})` in every $`H^t`. (The
proof takes $`\chi` equal to $`1` near the support of {lean}`φ`.) -/
theorem exists_smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ χ : 𝓢(CoordinateSpace n, ℂ), ∀ (t : ℝ) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      BesselPotentialSpace.smulLeftCLM t χ
          (SchwartzMap.toBesselPotentialSpaceCLM t 2 (e.cutoffPushforwardSchwartz he φ u)) =
        SchwartzMap.toBesselPotentialSpaceCLM t 2 (e.cutoffPushforwardSchwartz he φ u) := by
  obtain ⟨θ, hθ, -⟩ := TestFunction.exists_eventually_eq_one
    (Ω := ⟨e.target, e.open_target⟩) (n := ⊤) φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨χ, hχ⟩ : ∃ χ : 𝓢(CoordinateSpace n, ℂ), ∀ y, χ y = θ y :=
    ⟨(θ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp θ.contDiff), HasCompactSupport.toSchwartzMap_toFun _ _⟩
  exact ⟨χ, smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz he
    fun y hy ↦ by simp [hχ, hθ.self_of_nhdsSet y hy]⟩

omit [T2Space M] in
/-- *Rellich's theorem for chart readings.* Let $`\varphi_j` be cutoffs in charts $`e_j` and
$`g_j u` smooth functions on {lean}`M` depending on a parameter $`u`. If the readings
$`\varphi_j \cdot ((g_j u) \circ e_j^{-1})` in $`H^s` are bounded by $`C_j N(u)` for a nonnegative
{lean}`N`, then for $`r < s` their readings $`(\varphi_j \cdot ((g_j u) \circ e_j^{-1}))_j` in
$`H^r`, over the $`u` with $`N(u) \le B`, form a set with compact closure: in each chart they are
bounded in $`H^s` and fixed by multiplication by one Schwartz function, so relatively compact in
$`H^r` ({name}`BesselPotentialSpace.isCompact_closure_image_inclusion_of_smulLeftCLM_eq`). -/
theorem isCompact_closure_image_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_of_norm_le
    {ν X : Type*} {e : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ))
    (g : ν → X → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {N : X → ℝ} (hN : ∀ u, 0 ≤ N u)
    {s : ℝ} (hC : ∀ j, ∃ C, ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
      ((e j).cutoffPushforwardSchwartz (he j) (φ j) (g j u))‖ ≤ C * N u)
    {r : ℝ} (hrs : r < s) (B : ℝ) :
    IsCompact (closure ((fun u j ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2
      ((e j).cutoffPushforwardSchwartz (he j) (φ j) (g j u))) '' {u | N u ≤ B})) := by
  choose C hC using hC
  -- The readings in `H^s` in the chart `eⱼ` are bounded.
  let S (j : ν) := (fun u ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2
    ((e j).cutoffPushforwardSchwartz (he j) (φ j) (g j u))) '' {u | N u ≤ B}
  have hS (j : ν) : Bornology.IsBounded (S j) := by
    refine isBounded_iff_forall_norm_le.2 ⟨|C j| * B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (hC j u).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (hN u)).trans
      (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))
  -- They are all supported in the fixed compact set `supp φⱼ`, so Rellich's theorem applies.
  choose θ hθ using fun j ↦
    exists_smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz (he j) (φ j)
  have hK (j : ν) : IsCompact (closure (BesselPotentialSpace.inclusion hrs.le '' S j)) :=
    BesselPotentialSpace.isCompact_closure_image_inclusion_of_smulLeftCLM_eq hrs (hS j)
      (φ := θ j) (by rintro _ ⟨u, -, rfl⟩; exact hθ j _ _)
  refine (isCompact_univ_pi hK).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_set_pi fun j _ ↦ isClosed_closure))
  rintro _ ⟨u, hu, rfl⟩ j -
  exact subset_closure
    ⟨_, ⟨u, hu, rfl⟩, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM _ _⟩

end TauCeti
