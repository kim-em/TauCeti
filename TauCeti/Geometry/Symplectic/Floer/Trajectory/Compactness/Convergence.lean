/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.EnergyCount
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Geometry.Symplectic.Floer.Breaking.Levels
import TauCeti.Geometry.Symplectic.Floer.CylinderAction.WeaklyExact
import TauCeti.Geometry.Symplectic.Floer.Stationary
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.EndAction
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.FirstVariation
import TauCeti.Order.Filter.AtTopBot
import TauCeti.Order.Interval.Finite
import TauCeti.Topology.Sequences.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer cylinders in a closed weakly exact manifold converge to broken trajectories

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M` that is weakly exact, its
integral over every sphere vanishing ({name}`TauCeti.IsWeaklyExact`), as for the symplectic form of
a closed symplectically aspherical manifold. Let $`H` be a smooth Hamiltonian of period one in time,
all of whose one-periodic orbits are nondegenerate, and $`J_t` almost complex structures tamed by
$`\omega`. A Floer cylinder is a map $`u : \mathbb{R} \times \mathbb{R} \to M` of period one in $`t`
solving $`\partial_s u + J_t(u)(\partial_t u - X_{H_t}(u)) = 0`; along it the action $`A_H` of
contractible loops ({name}`TauCeti.contractibleLoopAction`) decreases.

This file proves *Floer compactness up to breaking* on such a target
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact)}`IsNondegenerate.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`,
in the namespace {name}`TauCeti.SmoothTwoForm`). Let $`u_k` be Floer cylinders whose actions run
from $`a_0` at $`s \to -\infty` to $`a_1 < a_0` at $`s \to \infty`, and whose loops converge to the
loops $`x_0` and $`x_1` at the two ends. Measure sizes in $`M` through an embedding $`e : M \to F`
into a finite-dimensional normed space, such as a Whitney embedding. Along a subsequence there are
$`\mathcal{l} + 1` levels $`g_0, \ldots, g_{\mathcal{l}}`, shifts $`\tau_j k` and loops
$`e \circ x_0 = y_0, y_1, \ldots, y_{\mathcal{l}+1} = e \circ x_1` of $`F` such that:

* the translates $`(s, t) \mapsto u_k(s + \tau_j k, t)` converge to $`g_j`: locally uniformly after
  $`e`, pointwise in $`M` and in $`C^1` in every extended chart, and the shifts of consecutive
  levels drift apart, $`\tau_{j+1} k - \tau_j k \to \infty`;
* each level $`g_j` is a nonstationary $`C^2` Floer cylinder of period one in $`t`, with integrable
  energy density;
* the loops $`e \circ g_j(s, \cdot)` converge uniformly to $`y_j` as $`s \to -\infty` and to
  $`y_{j+1}` as $`s \to \infty`: the end of each level is the start of the next, the first level
  starts at $`x_0` and the last one ends at $`x_1`;
* *no energy is lost*: there are critical values
  $`a_0 = c_0 > c_1 > \cdots > c_{\mathcal{l}+1} = a_1`, actions of one-periodic orbits with caps,
  such that the actions of the loops of $`g_j` tend to $`c_j` as $`s \to -\infty` and to $`c_{j+1}`
  as $`s \to \infty`. So the energy of $`g_j` is $`c_j - c_{j+1}`, and the energies of the levels
  add up to $`a_0 - a_1`, the energy of every $`u_k`.

In a weakly exact manifold no sphere bubbles off. The proof assembles the steps proved in
{module}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Level` and
{module}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.EnergyCount`, as for Floer
trajectories in a symplectic vector space
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Convergence`).

* *Regular values.* The nondegenerate orbits are finite in number
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.finite_periodicSolutions_hamiltonianVectorField`),
  so their actions are. The end actions $`a_0` and $`a_1` are among them
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact)}`exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact`),
  and values $`b_0 > b_1 > \cdots > b_m` that are not actions of orbits separate them: $`a_0` is the
  only orbit action in $`[b_0, a_0]`, $`a_1` the only one in $`[a_1, b_m]`, and each
  $`[b_{i+1}, b_i]` contains exactly one
  ({name}`Set.Finite.exists_strictMono_notMem_inter_Icc_eq_singleton`).
* *Normalization.* Each cylinder $`u_k` has loops of action $`b_i` at shifts $`\sigma_i k`,
  increasing in $`i`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_uIcc_contractibleLoopAction_eq`), and
  along a common subsequence the translates at every $`\sigma_i` converge to a nonstationary limit
  $`g_i`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction)}`exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction`).
  The energy bound for compactness is the drop $`a_0 - a_1` of the action
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction)}`IsNondegenerate.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction`
  in {name}`TauCeti.SmoothTwoForm`).
* *Consecutive limits.* Along a further subsequence each difference $`\sigma_{i+1} - \sigma_i`
  converges or tends to infinity. In the first case $`g_{i+1}` is a translate of $`g_i`; in the
  second, the two meet across the neck between them
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_isWeaklyExact)}`exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_isWeaklyExact`).
  The first limit starts at $`x_0` and the last one ends at $`x_1`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_isWeaklyExact)}`tendstoUniformlyOn_atBot_of_isWeaklyExact`,
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_isWeaklyExact)}`tendstoUniformlyOn_atTop_of_isWeaklyExact`).
* *Levels.* Keeping one limit out of each run of translates gives the levels
  ({name}`TauCeti.Floer.exists_levels_of_translate_or_neck`), whose junctions record both the loop
  and the action there. The first level starts at the action $`a_0` and the last one ends at $`a_1`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendsto_contractibleLoopAction_atBot_of_isWeaklyExact)}`tendsto_contractibleLoopAction_atBot_of_isWeaklyExact`,
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendsto_contractibleLoopAction_atTop_of_isWeaklyExact)}`tendsto_contractibleLoopAction_atTop_of_isWeaklyExact`),
  and two levels meeting across a neck share the critical value there
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_contractibleLoopAction_atTop_and_tendsto_atBot_of_isWeaklyExact)}`exists_tendsto_contractibleLoopAction_atTop_and_tendsto_atBot_of_isWeaklyExact`).
* *Energies.* The energy of each level is the drop of its action
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction)}`IsNondegenerate.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction`
  in {name}`TauCeti.SmoothTwoForm`). It is positive, since a Floer cylinder of zero energy is
  stationary
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.lt_of_tendsto_contractibleLoopAction)}`IsNondegenerate.lt_of_tendsto_contractibleLoopAction`
  in {name}`TauCeti.SmoothTwoForm`), so the critical values at the junctions decrease strictly, and
  the energies of the levels telescope to $`a_0 - a_1`.

For nonstationary cylinders between two fixed loops no end actions need be prescribed: along a
subsequence they are common critical values $`a_0 > a_1`, since there are finitely many. The end
loops of each level are then one-periodic orbits of $`M`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates)}`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates`),
so the junction loops are $`e \circ y_j` for one-periodic orbits
$`x_0 = y_0, \ldots, y_{\mathcal{l}+1} = x_1`, and the levels converge to them uniformly in $`t`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_subseq_forall_tendstoLocallyUniformly_comp_add_mem_periodicSolutions_of_isWeaklyExact)}`exists_subseq_forall_tendstoLocallyUniformly_comp_add_mem_periodicSolutions_of_isWeaklyExact`).

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact)}`IsNondegenerate.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`:
  a sequence of Floer cylinders between fixed end loops in a closed weakly exact manifold has a
  subsequence converging to a broken trajectory, with no energy lost: the energies of its levels add
  up to the energy of the cylinders.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_subseq_forall_tendstoLocallyUniformly_comp_add_mem_periodicSolutions_of_isWeaklyExact)}`exists_subseq_forall_tendstoLocallyUniformly_comp_add_mem_periodicSolutions_of_isWeaklyExact`:
  (also in {name (full := TauCeti.SmoothTwoForm.IsNondegenerate)}`IsNondegenerate`) a sequence of
  nonstationary Floer cylinders between two fixed orbits has a subsequence converging to a broken
  trajectory whose levels are joined at one-periodic orbits.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, §3.1, on compactness up to breaking.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

/-- *Regular values between the end actions.* Let $`u_k` be Floer cylinders as in
{forward}`exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`, whose actions run
from {lean}`a₀` to $`a_1 < a_0`. Each has energy $`a_0 - a_1`, and there are values
$`v 0, \ldots, v m`, none of them the action of a one-periodic orbit with a cap, such that
{lean}`a₀` is the only orbit action in $`[v 0, a_0]`, {lean}`a₁` the only one in $`[a_1, v m]`, and
each $`[v(i + 1), v(i)]` contains at most one, and shifts $`\sigma i k`, increasing in $`i`, at
which the loop of $`u_k` has action $`v(i)`. -/
private theorem exists_forall_contractibleLoopAction_eq [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₀ a₁ : ℝ} (ha : a₁ < a₀)
    (hu₀ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atBot (𝓝 a₀))
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop
      (𝓝 a₁)) :
    (∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z = a₀ - a₁) ∧
    a₀ ∈ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∧
    a₁ ∈ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∧
    ∃ m : ℕ, ∃ v : Fin (m + 1) → ℝ,
      (∀ i, v i ∉ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}) ∧
      contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
          Icc (v 0) a₀ ⊆ {a₀} ∧
      contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
          Icc a₁ (v (Fin.last m)) ⊆ {a₁} ∧
      (∀ i : Fin m, (contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
          Icc (v i.succ) (v i.castSucc)).Subsingleton) ∧
      ∃ σ : Fin (m + 1) → ℕ → ℝ,
        (∀ i k, contractibleLoopAction ω.val H (fun t ↦ u k (σ i k, t)) = v i) ∧
        ∀ (i : Fin m) k, σ i.castSucc k ≤ σ i.succ k := by
  -- The nondegenerate orbits are finite in number, so are their actions, the critical values.
  set Λ := contractibleLoopAction ω.val H ''
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}
  have hfin : Λ.Finite := ((hω.finite_periodicSolutions_hamiltonianVectorField
    (hH.of_le (by norm_num)) hnd).subset (sep_subset _ _)).image _
  -- The end actions are critical values.
  have hΛ₀ : a₀ ∈ Λ := by
    obtain ⟨x, hx, hxc, hxL⟩ :=
      exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact hω hωe hH
        hHper hJ hJper hJt hJ₀ (hu 0) (hper 0) (hfl 0) (hint 0) (hcap 0)
    exact ⟨x, ⟨hx, hxc⟩, tendsto_nhds_unique hxL (hu₀ 0)⟩
  have hΛ₁ : a₁ ∈ Λ := by
    obtain ⟨x, hx, hxc, hxL⟩ :=
      exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact hω hωe hH
        hHper hJ hJper hJt hJ₀ (hu 0) (hper 0) (hfl 0) (hint 0) (hcap 0)
    exact ⟨x, ⟨hx, hxc⟩, tendsto_nhds_unique hxL (hu₁ 0)⟩
  -- Values `b 0 < ⋯ < b m` separating the critical values in `[a₁, a₀]`, taken in reverse order.
  obtain ⟨m, b, hb, hbΛ, hb0, hbm, h0, h1, hgaps⟩ :=
    hfin.exists_strictMono_notMem_inter_Icc_eq_singleton hΛ₁ hΛ₀ ha
  -- Each cylinder has a loop of action `b i`, by the intermediate value theorem.
  have hσ (i : Fin (m + 1)) (k : ℕ) :
      ∃ σ, contractibleLoopAction ω.val H (fun t ↦ u k (σ, t)) = b (Fin.rev i) := by
    obtain ⟨s, hs⟩ := ((hu₀ k).eventually
      (lt_mem_nhds ((hb.monotone (Fin.le_last _)).trans_lt hbm))).exists
    obtain ⟨s', hs'⟩ := ((hu₁ k).eventually
      (gt_mem_nhds (hb0.trans_le (hb.monotone (Fin.zero_le _))))).exists
    obtain ⟨σ, -, hσ⟩ := hω.exists_mem_uIcc_contractibleLoopAction_eq hωe (hH.of_le (by norm_num))
      ((hu k).of_le (by simp)) (fun z ↦ hper k z.1 z.2) (hcap k) hs.le hs'.le
    exact ⟨σ, hσ⟩
  choose σ hσ using hσ
  refine ⟨fun k ↦ ?_, hΛ₀, hΛ₁, m, fun i ↦ b (Fin.rev i), fun i ↦ hbΛ _, ?_, ?_, fun i ↦ ?_, σ, hσ,
    fun i k ↦ ?_⟩
  · -- The energy of each cylinder is the drop of the action.
    exact hω.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction hωe
      (hH.of_le (by norm_num)) ((hu k).of_le (by simp)) (fun z ↦ hper k z.1 z.2) _
      (fun z _ ↦ hJt _ _) (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl k z))
      (hint k) (hcap k) (hu₀ k) (hu₁ k)
  · simp only [Fin.rev_zero]
    exact h1.subset
  · simp only [Fin.rev_last]
    exact h0.subset
  · obtain ⟨c', hc'⟩ := hgaps (Fin.rev i)
    simp only [Fin.rev_succ, Fin.rev_castSucc, hc']
    exact subsingleton_singleton
  · -- The action decreases along each cylinder, so the shifts increase with `i`.
    by_contra! h
    have hanti := hω.antitone_contractibleLoopAction hωe (hH.of_le (by norm_num)) hJt
      ((hu k).of_le (by simp)) (hper k) (hfl k) (hcap k) h.le
    simp only [hσ] at hanti
    exact (hb (Fin.rev_lt_rev.2 (Fin.castSucc_lt_succ (i := i)))).not_ge hanti

omit [T2Space M] in
/-- *Normalized limits and the gaps between them.* Let $`u_k` be Floer cylinders as in
{forward}`exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`, of energy at most
{lean}`E₀`, let $`v 0, \ldots, v m` be values none of which is the action of a one-periodic orbit
with a cap, and let $`\sigma i k` be shifts, increasing in $`i`, at which the loop of $`u_k` has
action $`v(i)`. Then along a subsequence $`\varphi`:

* for every $`i`, the translates of $`u(\varphi(n))` at the shifts $`\sigma(i, \varphi(n))` converge
  to a nonstationary $`C^2` Floer cylinder $`g(i)` of period one in $`t`, with integrable energy
  density: locally uniformly after {lean}`e`, pointwise in {lean}`M` and in $`C^1` in every extended
  chart;
* for every $`i < m`, either the differences $`\sigma(i + 1, \varphi(n)) - \sigma(i, \varphi(n))`
  converge to some $`\delta` and $`g(i + 1)` is the translate $`z \mapsto g i (z + (\delta, 0))`, or
  they tend to infinity. -/
private theorem exists_subseq_forall_translate_or_tendsto_atTop [CompactSpace M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F} (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (univ ×ˢ Ico 0 1))
    {E₀ : ℝ} (hE : ∀ k, ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z ≤ E₀)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hvΛ : ∀ i, v i ∉ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    {σ : Fin (m + 1) → ℕ → ℝ}
    (hσ : ∀ i k, contractibleLoopAction ω.val H (fun t ↦ u k (σ i k, t)) = v i)
    (hσσ' : ∀ (i : Fin m) k, σ i.castSucc k ≤ σ i.succ k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Fin (m + 1) → ℝ × ℝ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (g i) ∧ (∀ s t, g i (s, t + 1) = g i (s, t)) ∧
        (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g i z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (g i) z).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g i))
          (univ ×ˢ Ico 0 1) ∧
        ∃ s t, g i (s, t) ≠ g i (0, t)) ∧
      (∀ i, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (σ i (φ n), 0)))
          (e ∘ g i) atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (σ i (φ n), 0))) atTop (𝓝 (g i z))) ∧
        ∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (σ i (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ g i)) atTop (g i ⁻¹' (extChartAt I α).source)) ∧
      ∀ i : Fin m,
        (∃ δ, Tendsto (fun n ↦ σ i.succ (φ n) - σ i.castSucc (φ n)) atTop (𝓝 δ) ∧
          ∀ z, g i.succ z = g i.castSucc (z + (δ, 0))) ∨
        Tendsto (fun n ↦ σ i.succ (φ n) - σ i.castSucc (φ n)) atTop atTop := by
  -- The properties of a limit `g` of the translates at the shifts `σ i` along `ψ`, kept by
  -- further subsequences.
  let Lim : Fin (m + 1) → (ℕ → ℕ) → (ℝ × ℝ → M) → Prop := fun i ψ g ↦
    TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (ψ n) (z + (σ i (ψ n), 0))) (e ∘ g) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (ψ n) (z + (σ i (ψ n), 0))) atTop (𝓝 (g z))) ∧
      ∀ α, TendstoLocallyUniformlyOn
        (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (ψ n) (z + (σ i (ψ n), 0))))
        (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source)
  have hLim (i : Fin (m + 1)) (ψ ψ' : ℕ → ℕ) (hψ' : StrictMono ψ') (g : ℝ × ℝ → M)
      (h : Lim i ψ g) : Lim i (ψ ∘ ψ') g :=
    ⟨h.1.comp_tendsto hψ'.tendsto_atTop, fun z ↦ (h.2.1 z).comp hψ'.tendsto_atTop,
      fun α ↦ (h.2.2 α).comp_tendsto hψ'.tendsto_atTop⟩
  -- Along one subsequence the translates at every `σ i` converge, to nonstationary limits.
  obtain ⟨φ₀, hφ₀, hconv⟩ := extraction_forall_mem_finset (s := Finset.univ)
    (P := fun i ψ ↦ ∃ g, (ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g) (univ ×ˢ Ico 0 1)
        volume ∧
      ∃ s t, g (s, t) ≠ g (0, t)) ∧ Lim i ψ g)
    (fun i _ ψ _ ↦ by
      obtain ⟨φ, g, hφ, hg, hgper, hc, hpt, hd, hgfl, hgint, -, -, -, hns⟩ :=
        exists_subseq_tendstoLocallyUniformly_comp_add_of_contractibleLoopAction hω hωe hH
          hHper hJ hJper hJt hJ₀ he he_inj (u := fun k ↦ u (ψ k)) (σ := fun k ↦ σ i (ψ k))
          (fun _ ↦ hu _) (fun _ ↦ hper _) (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hE _)
          (fun k ↦ exists_isCap_of_exists_isCap ((hu _).of_le (by simp)) (fun z ↦ hper _ z.1 z.2)
            (hcap _) _)
          (hvΛ i) (by simp only [hσ]; exact tendsto_const_nhds)
      exact ⟨φ, hφ, g, ⟨hg, hgper, hgfl, hgint, hns⟩, hc, hpt, hd⟩)
    fun i _ ψ ψ' hψ' ⟨g, hg, h⟩ ↦ ⟨g, hg, hLim i ψ ψ' hψ' g h⟩
  choose g hgood hg using fun i ↦ hconv i (Finset.mem_univ i)
  -- Along a further subsequence each difference of consecutive shifts converges or diverges.
  obtain ⟨ψ, hψ, hgap⟩ := exists_subseq_forall_tendsto_or_tendsto_atTop
    (x := fun (i : Fin m) n ↦ σ i.succ (φ₀ n) - σ i.castSucc (φ₀ n))
    fun i ↦ ⟨0, forall_mem_range.2 fun n ↦ sub_nonneg.2 (hσσ' i _)⟩
  refine ⟨φ₀ ∘ ψ, hφ₀.comp hψ, g, hgood, fun i ↦ hLim i φ₀ ψ hψ (g i) (hg i), fun i ↦
    (hgap i).imp_left fun ⟨δ, hδ⟩ ↦ ⟨δ, hδ, fun z ↦ he_inj ?_⟩⟩
  -- Converging shifts: the later limit is the translate of the earlier one by `δ`.
  exact TendstoLocallyUniformly.apply_eq_apply_add_of_tendsto_sub
    (u := fun n w ↦ e (u (φ₀ (ψ n)) w)) (σ := fun n ↦ (σ i.castSucc (φ₀ (ψ n)), 0))
    (σ' := fun n ↦ (σ i.succ (φ₀ (ψ n)), 0)) (g' := e ∘ g i.succ)
    (hLim _ φ₀ ψ hψ _ (hg _)).1 (he.continuous.comp (hgood _).1.continuous).continuousAt
    (by simpa using hδ.prodMk_nhds tendsto_const_nhds)
    ((he.continuous.tendsto _).comp ((hLim _ φ₀ ψ hψ _ (hg _)).2.1 z))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- A translate $`g'(s, t) = g(s + \delta, t)` of a cylinder {lean}`g` starts where {lean}`g` does:
its loops converge after {lean}`e` to the same loop, and their actions to the same value, as
$`s \to -\infty`. -/
private theorem tendstoUniformlyOn_and_tendsto_atBot_of_eq_comp_add {F : Type*} [UniformSpace F]
    {e : M → F} {g g' : ℝ × ℝ → M} {δ : ℝ} (hg' : ∀ z, g' z = g (z + (δ, 0)))
    {y : (ℝ → F) × ℝ}
    (hy : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) y.1 atBot (Icc 0 1) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atBot (𝓝 y.2)) :
    TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) y.1 atBot (Icc 0 1) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g' (s, t)) atBot (𝓝 y.2) := by
  have heq : (fun s t ↦ e (g' (s, t))) = (fun s t ↦ e (g (s, t))) ∘ (· + δ) := by
    ext s t
    simp [hg']
  have heqA : (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g' (s, t)) =
      (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) ∘ (· + δ) := by
    ext s
    simp [hg']
  have hδ := tendsto_atBot_add_const_right atBot δ tendsto_id
  exact ⟨heq ▸ hy.1.comp_tendsto hδ, heqA ▸ hy.2.comp hδ⟩

/-- *Levels across a neck meet at a loop and a critical value.* Let $`u_k` be Floer cylinders as in
{forward}`exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`, and $`\sigma_k`,
$`\sigma'_k` shifts with $`\sigma'_k - \sigma_k \to \infty` at which the loops of $`u_k` have the
actions {lean}`b` and {lean}`b'`, with at most one critical value in $`[b', b]`. If the translates
at $`\sigma_k` and $`\sigma'_k` converge to levels {lean}`g` and {lean}`g'`, then the end of
{lean}`g` is the start of {lean}`g'`: there are a loop $`y_1` of {lean}`F` and a critical value
$`y_2` such that the loops $`e \circ g(s, \cdot)` converge to $`y_1` and their actions to $`y_2` as
$`s \to \infty`, and those of {lean}`g'` likewise as $`s \to -\infty`. -/
private theorem exists_junction_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : M → F} (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    {σ σ' : ℕ → ℝ} (hσ : Tendsto (fun k ↦ σ' k - σ k) atTop atTop) {b b' : ℝ}
    (hb : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ k, t)) = b)
    (hb' : ∀ k, contractibleLoopAction ω.val H (fun t ↦ u k (σ' k, t)) = b')
    (hspec : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc b' b).Subsingleton)
    {g g' : ℝ × ℝ → M} (hgC : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g) (hgper : ∀ s t, g (s, t + 1) = g (s, t))
    (hgU : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ k, 0))) (e ∘ g) atTop)
    (hgD : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g)) atTop (g ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z).toLinearMap)
    (hgint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g)
      (univ ×ˢ Ico 0 1))
    (hg'C : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 g') (hg'per : ∀ s t, g' (s, t + 1) = g' (s, t))
    (hg'U : TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ' k, 0))) (e ∘ g') atTop)
    (hg'D : ∀ α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ' k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g')) atTop (g' ⁻¹' (extChartAt I α).source))
    (hg'fl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g' z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g' z).toLinearMap)
    (hg'int : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g')
      (univ ×ˢ Ico 0 1)) :
    ∃ y : (ℝ → F) × ℝ, y.2 ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∧
      (TendstoUniformlyOn (fun s t ↦ e (g (s, t))) y.1 atTop (Icc 0 1) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 y.2)) ∧
      (TendstoUniformlyOn (fun s t ↦ e (g' (s, t))) y.1 atBot (Icc 0 1) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g' (s, t)) atBot (𝓝 y.2)) := by
  obtain ⟨y, hy, hy'⟩ :=
    exists_tendstoUniformlyOn_atTop_and_tendstoUniformlyOn_atBot_of_isWeaklyExact hω hωe hH
      hHper hJ hJper hJt hJ₀ he he_inj hde hc hJc hiso hu hper hfl hcap hσ hb hb' hspec hgC hgper
      hgU hgD hgfl hgint hg'C hg'per hg'U hg'D hg'fl hg'int
  obtain ⟨a, ha, hga, hga'⟩ :=
    exists_tendsto_contractibleLoopAction_atTop_and_tendsto_atBot_of_isWeaklyExact hω hωe
      hH hHper hJ hJper hJt hJ₀ he he_inj (fun k ↦ (hu k).of_le (by norm_num)) hper hfl hcap hσ
      hb hb' hspec hgC hgper hgU hgD hgfl hgint hg'C hg'per hg'U hg'D hg'fl hg'int
  exact ⟨(y, a), ha, ⟨hy, hga⟩, hy', hga'⟩

/-- *The levels of the broken limit with their junction loops and critical values.* Let $`u_k` be
Floer cylinders as in
{forward}`exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`, whose actions run
from {lean}`a₀` to {lean}`a₁` and whose loops converge to {lean}`x₀` and {lean}`x₁` at the two ends.
Let $`\sigma i k`, for $`i \le m`, be shifts at which the loops of $`u_k` have the actions $`v(i)`,
separated as in {name}`exists_forall_contractibleLoopAction_eq`, and let the translates at
$`\sigma i` converge to limits $`g(i)`, consecutive ones being translates of each other or separated
by diverging shifts. Keeping one limit out of each run of translates gives levels $`g(r(j))` and
junctions $`y`, each a loop of {lean}`F` and a critical value, from $`(e \circ x_0, a_0)` to
$`(e \circ x_1, a_1)`: the loops of each level converge after {lean}`e` to the loops of its two
junctions, and their actions to the critical values there. -/
private theorem exists_levels_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : M → F} (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    {a₀ a₁ : ℝ}
    (hu₀ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atBot (𝓝 a₀))
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁))
    {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1))
    (hx₁ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1))
    (hΛ₀ : a₀ ∈ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    (hΛ₁ : a₁ ∈ contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
    {m : ℕ} {v : Fin (m + 1) → ℝ}
    (hv0 : contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc (v 0) a₀ ⊆ {a₀})
    (hvm : contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc a₁ (v (Fin.last m)) ⊆ {a₁})
    (hspec : ∀ i : Fin m, (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x} ∩
        Icc (v i.succ) (v i.castSucc)).Subsingleton)
    {σ : Fin (m + 1) → ℕ → ℝ}
    (hσ : ∀ i k, contractibleLoopAction ω.val H (fun t ↦ u k (σ i k, t)) = v i)
    {g : Fin (m + 1) → ℝ × ℝ → M} (hgC : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (g i))
    (hgper : ∀ i s t, g i (s, t + 1) = g i (s, t))
    (hgU : ∀ i, TendstoLocallyUniformly (fun k ↦ e ∘ fun z ↦ u k (z + (σ i k, 0))) (e ∘ g i)
      atTop)
    (hgD : ∀ i α, TendstoLocallyUniformlyOn
      (fun k ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u k (z + (σ i k, 0))))
      (fderiv ℝ (extChartAt I α ∘ g i)) atTop (g i ⁻¹' (extChartAt I α).source))
    (hgfl : ∀ i z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g i z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (g i) z).toLinearMap)
    (hgint : ∀ i, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g i))
      (univ ×ˢ Ico 0 1))
    (hgap : ∀ i : Fin m,
      (∃ δ, Tendsto (fun k ↦ σ i.succ k - σ i.castSucc k) atTop (𝓝 δ) ∧
        ∀ z, g i.succ z = g i.castSucc (z + (δ, 0))) ∨
      Tendsto (fun k ↦ σ i.succ k - σ i.castSucc k) atTop atTop) :
    ∃ ℓ : ℕ, ∃ r : Fin (ℓ + 1) → Fin (m + 1), ∃ y : Fin (ℓ + 2) → (ℝ → F) × ℝ,
      y 0 = (fun t ↦ e (x₀ t), a₀) ∧ y (Fin.last (ℓ + 1)) = (fun t ↦ e (x₁ t), a₁) ∧
      (∀ i, (y i).2 ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}) ∧
      (∀ j, (TendstoUniformlyOn (fun s t ↦ e (g (r j) (s, t))) (y j.castSucc).1 atBot (Icc 0 1) ∧
          Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (r j) (s, t)) atBot
            (𝓝 (y j.castSucc).2)) ∧
        TendstoUniformlyOn (fun s t ↦ e (g (r j) (s, t))) (y j.succ).1 atTop (Icc 0 1) ∧
          Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (r j) (s, t)) atTop
            (𝓝 (y j.succ).2)) ∧
      ∀ j : Fin ℓ, Tendsto (fun k ↦ σ (r j.succ) k - σ (r j.castSucc) k) atTop atTop := by
  have hu₂ (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u k) := (hu k).of_le (by norm_num)
  -- The first limit starts at `x₀` and the action `a₀`, and the last one ends at `x₁` and `a₁`.
  have hstart := tendstoUniformlyOn_atBot_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt hJ₀ he
    he_inj hde hc hJc hiso hu hper hfl hcap hu₀ hx₀ (hσ 0) hv0 (hgC 0) (hgper 0) (hgU 0) (hgD 0)
    (hgfl 0) (hgint 0)
  have hstartA := tendsto_contractibleLoopAction_atBot_of_isWeaklyExact hω hωe hH hHper hJ hJper
    hJt hJ₀ he he_inj hu₂ hper hfl hcap hu₀ (hσ 0) hv0 (hgC 0) (hgper 0) (hgU 0) (hgD 0) (hgfl 0)
    (hgint 0)
  have hend := tendstoUniformlyOn_atTop_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt hJ₀ he
    he_inj hde hc hJc hiso hu hper hfl hcap hu₁ hx₁ (hσ _) hvm (hgC _) (hgper _) (hgU _) (hgD _)
    (hgfl _) (hgint _)
  have hendA := tendsto_contractibleLoopAction_atTop_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt
    hJ₀ he he_inj hu₂ hper hfl hcap hu₁ (hσ _) hvm (hgC _) (hgper _) (hgU _) (hgD _) (hgfl _)
    (hgint _)
  -- Keep one limit out of each run of translates, recording at each junction its loop and the
  -- critical value of the action there.
  obtain ⟨ℓ, r, y, hy0, hyl, hyΛ, hends, hdiv, -⟩ :=
    Floer.exists_levels_of_translate_or_neck (β := (ℝ → F) × ℝ)
      (P := fun y ↦ y.2 ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x})
      (S := fun g y ↦ TendstoUniformlyOn (fun s t ↦ e (g (s, t))) y.1 atBot (Icc 0 1) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atBot (𝓝 y.2))
      (T := fun g y ↦ TendstoUniformlyOn (fun s t ↦ e (g (s, t))) y.1 atTop (Icc 0 1) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g (s, t)) atTop (𝓝 y.2)) m σ g
      (fun t ↦ e (x₀ t), a₀) (fun t ↦ e (x₁ t), a₁) hΛ₀ hΛ₁ ⟨hstart, hstartA⟩ ⟨hend, hendA⟩
      fun i ↦ (hgap i).imp
        (fun ⟨δ, hδ, hg'⟩ ↦
          ⟨δ, hδ, fun _ ↦ tendstoUniformlyOn_and_tendsto_atBot_of_eq_comp_add hg'⟩)
        fun hdiv ↦ ⟨hdiv, exists_junction_of_isWeaklyExact hω hωe hH hHper hJ hJper hJt hJ₀ he
          he_inj hde hc hJc hiso hu hper hfl hcap hdiv (hσ _) (hσ _) (hspec i) (hgC _) (hgper _)
          (hgU _) (hgD _) (hgfl _) (hgint _) (hgC _) (hgper _) (hgU _) (hgD _) (hgfl _)
          (hgint _)⟩
  exact ⟨ℓ, r, y, hy0, hyl, hyΛ, hends, hdiv⟩

/-- *Floer compactness up to breaking in a closed weakly exact manifold.* Let {lean}`ω` be a
nondegenerate weakly exact two-form on a closed manifold {lean}`M`, {lean}`H` a smooth Hamiltonian
of period one in time all of whose one-periodic orbits are nondegenerate, and $`J_t` almost complex
structures of period one in time, tamed by {lean}`ω`, each a smooth almost complex structure on
{lean}`M` and smooth in $`t` in the charts of {lean}`M`. Let $`e : M \to F` be an injective
immersion into a finite-dimensional normed space for which $`c \|d e(v)\|^2 \le \omega(v, J_t v)`
with $`c > 0`, such as a Whitney embedding. Let $`u_k` be smooth Floer cylinders of period one in
$`t`, with integrable energy density over the strip $`\mathbb{R} \times [0, 1)` and one loop with a
cap, whose actions tend to {lean}`a₀` as $`s \to -\infty` and to $`a_1 < a_0` as $`s \to \infty`,
and whose loops converge uniformly after {lean}`e` to the loops {lean}`x₀` as $`s \to -\infty` and
{lean}`x₁` as $`s \to \infty`.

Then there are a subsequence $`u(\varphi(n))`, a number $`\mathcal{l} + 1` of levels $`g(j)`, shifts
$`\tau j n` and loops $`e \circ x_0 = y 0, y 1, \ldots, y (\mathcal{l} + 1) = e \circ x_1` of
{lean}`F` such that:

* the translates $`(s, t) \mapsto u(\varphi(n))(s + \tau(j, n), t)` converge to $`g(j)`, locally
  uniformly after {lean}`e`, pointwise in {lean}`M` and in $`C^1` in every extended chart, and
  $`\tau (j + 1) n - \tau j n \to \infty`;
* each $`g(j)` is a nonstationary $`C^2` Floer cylinder of period one in $`t` with integrable energy
  density;
* the loops $`e \circ g j (s, \cdot)` converge uniformly to $`y(j)` as $`s \to -\infty` and to
  $`y(j + 1)` as $`s \to \infty`;
* there are actions $`a_0 = a 0 > a 1 > \cdots > a (\mathcal{l} + 1) = a_1` of one-periodic orbits
  with caps such that the actions of the loops of $`g(j)` tend to $`a(j)` as $`s \to -\infty` and to
  $`a(j + 1)` as $`s \to \infty`; the energy of $`g(j)` over the strip $`\mathbb{R} \times [0, 1)`
  is $`a(j) - a(j + 1)`, and the energies of the levels add up to $`a_0 - a_1`, the energy of every
  $`u_k`: no energy is lost in the limit. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : M → F} (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t)) {a₀ a₁ : ℝ} (ha : a₁ < a₀)
    (hu₀ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atBot (𝓝 a₀))
    (hu₁ : ∀ k, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u k (s, t)) atTop (𝓝 a₁))
    {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₀ t)) atBot (Icc 0 1))
    (hx₁ : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (s, t))) (fun t ↦ e (x₁ t)) atTop (Icc 0 1)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ y : Fin (ℓ + 2) → ℝ → F,
      y 0 = (fun t ↦ e (x₀ t)) ∧ y (Fin.last (ℓ + 1)) = (fun t ↦ e (x₁ t)) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z))) ∧
        ∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (τ j n, 0))))
          (fderiv ℝ (extChartAt I α ∘ g j)) atTop (g j ⁻¹' (extChartAt I α).source)) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (g j) ∧ (∀ s t, g j (s, t + 1) = g j (s, t)) ∧
        (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j))
          (univ ×ˢ Ico 0 1) ∧
        ∃ s t, g j (s, t) ≠ g j (0, t)) ∧
      (∀ j, TendstoUniformlyOn (fun s t ↦ e (g j (s, t))) (y j.castSucc) atBot (Icc 0 1) ∧
        TendstoUniformlyOn (fun s t ↦ e (g j (s, t))) (y j.succ) atTop (Icc 0 1)) ∧
      ∃ a : Fin (ℓ + 2) → ℝ, a 0 = a₀ ∧ a (Fin.last (ℓ + 1)) = a₁ ∧ StrictAnti a ∧
        (∀ i, a i ∈ contractibleLoopAction ω.val H ''
          {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}) ∧
        (∀ j, Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g j (s, t)) atBot
            (𝓝 (a j.castSucc)) ∧
          Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ g j (s, t)) atTop
            (𝓝 (a j.succ)) ∧
          ∫ z in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z =
            a j.castSucc - a j.succ) ∧
        ∑ j, ∫ z in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z = a₀ - a₁ := by
  have hH₃ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H) := hH.of_le (by norm_num)
  have hJ₂ (α : M) : ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target) := (hJ α).of_le (by norm_num)
  have hu₃ (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k) := (hu k).of_le (by simp)
  -- Nondegenerate orbits are isolated.
  have hiso (x) (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :=
    hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq (hH.of_le (by norm_num))
      hx (hnd x hx)
  -- The energy `a₀ - a₁` of each cylinder, the end actions `a₀` and `a₁` as critical values,
  -- regular values `v 0 > ⋯ > v m` separating the critical values, and shifts `σ i k` at which
  -- the loops have these actions.
  obtain ⟨hE, hΛ₀, hΛ₁, m, v, hvΛ, hv0, hvm, hspec, σ, hσ, hσσ'⟩ :=
    exists_forall_contractibleLoopAction_eq hω hωe hH₃ hHper hnd hJ₂ hJper hJt hJ₀ hu
      hper hfl hint hcap ha hu₀ hu₁
  -- Along a subsequence the translates at the shifts converge, consecutive limits being
  -- translates of each other or separated by diverging shifts.
  obtain ⟨φ, hφ, g, hgood, hlim, hgap⟩ := exists_subseq_forall_translate_or_tendsto_atTop hω hωe
    hH₃ hHper hJ₂ hJper hJt hJ₀ he he_inj hu hper hfl hint (fun k ↦ (hE k).le) hcap hvΛ hσ hσσ'
  simp only [forall_and] at hgood hlim
  obtain ⟨hgC, hgper, hgfl, hgint, hgns⟩ := hgood
  obtain ⟨hlimU, hlimPt, hlimD⟩ := hlim
  -- The levels, with the loops and the critical values at their junctions.
  obtain ⟨ℓ, r, y, hy0, hyl, hyΛ, hends, hdiv⟩ := exists_levels_of_isWeaklyExact hω hωe hH hHper hJ
    hJper hJt hJ₀ he he_inj hde hc hJc hiso (u := fun k ↦ u (φ k)) (fun _ ↦ hu₃ _)
    (fun _ ↦ hper _) (fun _ ↦ hfl _) (fun _ ↦ hcap _) (fun _ ↦ hu₀ _) (fun _ ↦ hu₁ _)
    (fun _ ↦ hx₀ _) (fun _ ↦ hx₁ _) hΛ₀ hΛ₁ hv0 hvm hspec (fun i k ↦ hσ i (φ k)) hgC hgper hlimU
    hlimD hgfl hgint hgap
  -- Each level has a loop with a cap, so its energy is the drop of the action across it, which is
  -- positive since the level is not stationary.
  have hcapg (i : Fin (m + 1)) : ∃ s w, IsCap I w fun t ↦ g i (s, t) :=
    ⟨0, (exists_isCap_and_tendsto_contractibleLoopAction_add_of_tendstoLocallyUniformly hωe
      hH.continuous he.continuous he_inj (u := fun k ↦ u (φ k))
      (fun _ ↦ (hu₃ _).of_le (by norm_num)) (fun _ ↦ hper _) (fun _ ↦ hcap _) (hgC i) (hgper i)
      (hlimU i) (hlimD i) 0).1⟩
  have hfloer (i : Fin (m + 1)) (z : ℝ × ℝ) (_ : z ∈ (univ : Set ℝ) ×ˢ Icc 0 1) :=
    isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hgfl i z)
  have hE (j : Fin (ℓ + 1)) :=
    hω.setIntegral_floerEnergyDensity_eq_sub_of_tendsto_contractibleLoopAction hωe
      (hH.of_le (by norm_num)) (hgC (r j)) (fun z ↦ hgper (r j) z.1 z.2) _ (fun _ _ ↦ hJt _ _)
      (hfloer (r j)) (hgint (r j)) (hcapg (r j)) (hends j).1.2 (hends j).2.2
  have hanti : StrictAnti fun i ↦ (y i).2 := Fin.strictAnti_iff_succ_lt.2 fun j ↦
    hω.lt_of_tendsto_contractibleLoopAction hωe (hH.of_le (by norm_num)) (hgC (r j)) (hgper (r j))
      _ (fun _ _ ↦ hJt _ _) (hfloer (r j)) (hcapg (r j)) (hends j).1.2 (hends j).2.2 (hgns (r j))
  refine ⟨φ, hφ, ℓ, fun j n ↦ σ (r j) (φ n), fun j ↦ g (r j), fun i ↦ (y i).1,
    congrArg Prod.fst hy0, congrArg Prod.fst hyl,
    fun j ↦ ⟨hlimU (r j), hlimPt (r j), hlimD (r j)⟩, hdiv,
    fun j ↦ ⟨hgC (r j), hgper (r j), hgfl (r j), hgint (r j), hgns (r j)⟩,
    fun j ↦ ⟨(hends j).1.1, (hends j).2.1⟩, fun i ↦ (y i).2, congrArg Prod.snd hy0,
    congrArg Prod.snd hyl, hanti, hyΛ, fun j ↦ ⟨(hends j).1.2, (hends j).2.2, hE j⟩, ?_⟩
  -- The energies of the levels add up to the drop `a₀ - a₁` of the action.
  rw [Finset.sum_congr rfl fun j _ ↦ hE j, Fin.sum_univ_castSucc_sub_succ fun i ↦ (y i).2]
  simp [hy0, hyl]

/-- *The end actions of a sequence of Floer cylinders.* Along a subsequence, the actions of the
loops of nonstationary Floer cylinders $`u_k` of finite energy all tend to the same critical value
$`a_0` at $`s \to -\infty` and to the same critical value $`a_1 < a_0` at $`s \to \infty`, when the
critical values form a finite set. -/
private theorem exists_subseq_tendsto_contractibleLoopAction [CompactSpace M]
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (hfin : (contractibleLoopAction ω.val H ''
      {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}).Finite)
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    (hns : ∀ k, ∃ s t, u k (s, t) ≠ u k (0, t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a₀ ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      ∃ a₁ ∈ contractibleLoopAction ω.val H ''
        {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x},
      a₁ < a₀ ∧ ∀ n,
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (φ n) (s, t)) atBot (𝓝 a₀) ∧
        Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (φ n) (s, t)) atTop (𝓝 a₁) := by
  set C := contractibleLoopAction ω.val H ''
    {x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}
  have hH₃ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H) := hH.of_le (by norm_num)
  have hJ₂ (α : M) := (hJ α).of_le (m := 2) (by norm_num)
  -- Each cylinder runs from a critical value at `s = -∞` to a critical value at `s = ∞`.
  choose x₀ hx₀ hx₀c h₀ using fun k ↦
    exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atBot_of_isWeaklyExact hω hωe hH₃
      hHper hJ₂ hJper hJt hJ₀ (hu k) (hper k) (hfl k) (hint k) (hcap k)
  choose x₁ hx₁ hx₁c h₁ using fun k ↦
    exists_mem_periodicSolutions_tendsto_contractibleLoopAction_atTop_of_isWeaklyExact hω hωe hH₃
      hHper hJ₂ hJper hJt hJ₀ (hu k) (hper k) (hfl k) (hint k) (hcap k)
  -- The pairs of end actions range over a finite set, so one pair occurs infinitely often.
  have := (hfin.prod hfin).to_subtype
  obtain ⟨⟨⟨a₀, a₁⟩, ha₀, ha₁⟩, hp⟩ := Finite.exists_infinite_fiber fun k ↦
    (⟨(contractibleLoopAction ω.val H (x₀ k), contractibleLoopAction ω.val H (x₁ k)),
      ⟨x₀ k, ⟨hx₀ k, hx₀c k⟩, rfl⟩, ⟨x₁ k, ⟨hx₁ k, hx₁c k⟩, rfl⟩⟩ : ↥(C ×ˢ C))
  obtain ⟨φ, hφ, hφp⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hp))
  have hends (n : ℕ) : contractibleLoopAction ω.val H (x₀ (φ n)) = a₀ ∧
      contractibleLoopAction ω.val H (x₁ (φ n)) = a₁ :=
    Prod.ext_iff.1 (congrArg Subtype.val (Set.mem_singleton_iff.1 (hφp n)))
  have hlim (n : ℕ) :
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (φ n) (s, t)) atBot (𝓝 a₀) ∧
      Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (φ n) (s, t)) atTop (𝓝 a₁) := by
    rw [← (hends n).1, ← (hends n).2]
    exact ⟨h₀ (φ n), h₁ (φ n)⟩
  refine ⟨φ, hφ, a₀, ha₀, a₁, ha₁, ?_, hlim⟩
  -- The actions along `u_k` lie between `a₁` and `a₀`; if these agreed, `u_k` would be stationary.
  have hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hH.of_le (by norm_num)
  have hu₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (u (φ 0)) := (hu _).of_le (by simp)
  have hanti := hω.antitone_contractibleLoopAction hωe hH₁ hJt hu₂ (hper _) (hfl _) (hcap _)
  have hlo (r : ℝ) := hanti.le_of_tendsto (hlim 0).2 r
  have hhi (r : ℝ) := hanti.ge_of_tendsto (hlim 0).1 r
  by_contra! hle
  obtain ⟨s, t, hst⟩ := hns (φ 0)
  exact hst (hω.forall_apply_eq_of_forall_contractibleLoopAction_eq hωe hH₁ hu₂ (hper _)
    (fun z ↦ J z.2 (u (φ 0) z)) (fun _ _ ↦ hJt _ _)
    (fun z _ ↦ isComplexLinearMap_perturbedMFDeriv_zero_left_iff.1 (hfl _ z)) (hcap _)
    (fun r ↦ le_antisymm ((hhi r).trans (hle.trans (hlo 0))) ((hhi 0).trans (hle.trans (hlo r))))
    s t)

omit [T2Space M] in
/-- The loops to which a finite-energy Floer cylinder {lean}`v` converges at its two ends, uniformly
after the injective {lean}`e`, are one-periodic orbits, when all one-periodic orbits are
nondegenerate. -/
private theorem mem_periodicSolutions_of_tendstoUniformly [CompactSpace M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {e : M → F}
    (hω : ω.IsNondegenerate) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1)
        (x 0))
    {v : ℝ × ℝ → M} (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) (hvper : ∀ s t, v (s, t + 1) = v (s, t))
    (hvfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (v z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z).toLinearMap)
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v)
      (univ ×ˢ Ico 0 1)) {x₀ x₁ : ℝ → M}
    (hx₀ : TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x₀) atBot)
    (hx₁ : TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x₁) atTop) :
    x₀ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ∧
      x₁ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  obtain ⟨y₀, hy₀, hy₀v, -⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hcyl α).1) he he_inj hde hc hJc hnd (Z := ∅)
      hv.contMDiffOn hvper (fun y _ ↦ hvfl y) hvint
  obtain ⟨y₁, hy₁, hy₁v, -⟩ :=
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hcyl α).1) he he_inj hde hc hJc hnd (Z := ∅)
      hv.contMDiffOn hvper (fun y _ ↦ hvfl y) hvint
  -- Uniform limits are pointwise limits, which are unique, and `e` is injective.
  rw [show x₀ = y₀ from funext fun t ↦
      he_inj (tendsto_nhds_unique (hx₀.tendsto_at t) (hy₀v.tendsto_at t)),
    show x₁ = y₁ from funext fun t ↦
      he_inj (tendsto_nhds_unique (hx₁.tendsto_at t) (hy₁v.tendsto_at t))]
  exact ⟨hy₀, hy₁⟩

/-- *Floer compactness up to breaking between two orbits of a closed weakly exact manifold.* Let
{lean}`ω`, {lean}`H`, $`J_t` and {lean}`e` be as in
{name}`exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`. Let $`u_k` be smooth
Floer cylinders of period one in $`t`, with integrable energy density over the strip, one loop of
each having a cap, not stationary, whose loops converge uniformly after {lean}`e` to the loop
{lean}`x₀` as $`s \to -\infty` and to the loop {lean}`x₁` as $`s \to \infty`. No end actions are
prescribed: along a subsequence they are common critical values.

Then there are a subsequence $`u(\varphi(n))`, a number $`\mathcal{l} + 1` of levels $`g(j)`, shifts
$`\tau j n` and one-periodic orbits $`x_0 = y 0, y 1, \ldots, y (\mathcal{l} + 1) = x_1` of
{lean}`H`, such that:

* the translates $`(s, t) \mapsto u(\varphi(n))(s + \tau(j, n), t)` converge to $`g(j)`, locally
  uniformly after {lean}`e`, pointwise in {lean}`M` and in $`C^1` in every extended chart, and
  $`\tau (j + 1) n - \tau j n \to \infty`;
* each $`g(j)` is a nonstationary $`C^2` Floer cylinder: a solution of the Floer equation of period
  one in $`t`, with integrable energy density over the strip;
* the loops of $`g(j)` converge uniformly after {lean}`e` to $`y(j)` as $`s \to -\infty` and to
  $`y(j + 1)` as $`s \to \infty`. -/
theorem exists_subseq_forall_tendstoLocallyUniformly_comp_add_mem_periodicSolutions_of_isWeaklyExact
    [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : M → F} (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0))
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ p, Injective (mvfderiv I e p)) {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J t x v))
    {u : ℕ → ℝ × ℝ → M} (hu : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k))
    (hper : ∀ k s t, u k (s, t + 1) = u k (s, t))
    (hfl : ∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u k z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k) z).toLinearMap)
    (hint : ∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (u k))
      (univ ×ˢ Ico 0 1))
    (hcap : ∀ k, ∃ s w, IsCap I w fun t ↦ u k (s, t))
    (hns : ∀ k, ∃ s t, u k (s, t) ≠ u k (0, t)) {x₀ x₁ : ℝ → M}
    (hx₀ : ∀ k, TendstoUniformly (fun s t ↦ e (u k (s, t))) (e ∘ x₀) atBot)
    (hx₁ : ∀ k, TendstoUniformly (fun s t ↦ e (u k (s, t))) (e ∘ x₁) atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ℓ : ℕ, ∃ τ : Fin (ℓ + 1) → ℕ → ℝ,
      ∃ g : Fin (ℓ + 1) → ℝ × ℝ → M, ∃ y : Fin (ℓ + 2) → ℝ → M,
      y 0 = x₀ ∧ y (Fin.last (ℓ + 1)) = x₁ ∧
      (∀ i, y i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) ∧
      (∀ j, TendstoLocallyUniformly (fun n ↦ e ∘ fun z ↦ u (φ n) (z + (τ j n, 0))) (e ∘ g j)
          atTop ∧
        (∀ z, Tendsto (fun n ↦ u (φ n) (z + (τ j n, 0))) atTop (𝓝 (g j z))) ∧
        ∀ α, TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (extChartAt I α ∘ fun z ↦ u (φ n) (z + (τ j n, 0))))
          (fderiv ℝ (extChartAt I α ∘ g j)) atTop (g j ⁻¹' (extChartAt I α).source)) ∧
      (∀ j : Fin ℓ, Tendsto (fun n ↦ τ j.succ n - τ j.castSucc n) atTop atTop) ∧
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 (g j) ∧ (∀ s t, g j (s, t + 1) = g j (s, t)) ∧
        (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g j z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j) z).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (g j))
          (univ ×ˢ Ico 0 1) ∧
        ∃ s t, g j (s, t) ≠ g j (0, t)) ∧
      ∀ j, TendstoUniformly (fun s t ↦ e (g j (s, t))) (e ∘ y j.castSucc) atBot ∧
        TendstoUniformly (fun s t ↦ e (g j (s, t))) (e ∘ y j.succ) atTop := by
  have hH₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 (uncurry H) := hH.of_le (by norm_num)
  -- Nondegenerate orbits are finitely many, and two of them agreeing at `t = 0` are equal.
  have hfin : (contractibleLoopAction ω.val H '' {x ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (H t)) 1 | ∃ w, IsCap I w x}).Finite :=
    ((hω.finite_periodicSolutions_hamiltonianVectorField hH₂ hnd).subset (sep_subset _ _)).image _
  have huniq {x x' : ℝ → M} (hx : x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
      (hx' : x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
      (h : e (x' 0) = e (x 0)) : x' = x :=
    (hω.eventually_forall_mem_periodicSolutions_hamiltonianVectorField_eq hH₂ hx (hnd x hx)
      ).self_of_nhds x' hx' (he_inj h)
  -- The end loops `x₀` and `x₁` of the cylinders are one-periodic orbits.
  obtain ⟨hx₀P, hx₁P⟩ := mem_periodicSolutions_of_tendstoUniformly hω hH hHper hJ he he_inj hde hc
    hJc hnd ((hu 0).of_le (by simp)) (hper 0) (hfl 0) (hint 0) (hx₀ 0) (hx₁ 0)
  -- Along a subsequence the cylinders run between the same critical values `a₀ > a₁`.
  obtain ⟨ψ, hψ, a₀, -, a₁, -, ha, hends⟩ := exists_subseq_tendsto_contractibleLoopAction hω hωe
    hH hHper hJ hJper hJt hJ₀ hfin hu hper hfl hint hcap hns
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy0, hyl, hconv, hdiv, hg, hgy, -⟩ :=
    exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact hω hωe hH hHper hnd hJ
      hJper hJt hJ₀ he he_inj hde hc hJc (u := fun k ↦ u (ψ k)) (fun _ ↦ hu _) (fun _ ↦ hper _)
      (fun _ ↦ hfl _) (fun _ ↦ hint _) (fun _ ↦ hcap _) ha (fun n ↦ (hends n).1)
      (fun n ↦ (hends n).2) (fun _ ↦ (hx₀ _).tendstoUniformlyOn)
      (fun _ ↦ (hx₁ _).tendstoUniformlyOn)
  -- Each level starts and ends at one-periodic orbits.
  have hcyl (α : M) :=
    hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      (hH.of_le (by norm_num)) (fun α ↦ (hJ α).of_le (by norm_num)) α
  choose xs hxsP hxs using fun j ↦
    hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hcyl α).1) he he_inj hde hc hJc hnd (Z := ∅)
      ((hg j).1.of_le one_le_two).contMDiffOn (hg j).2.1 (fun z _ ↦ (hg j).2.2.1 z) (hg j).2.2.2.1
  choose xe hxeP hxe using fun j ↦
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates
      (hH.of_le (by norm_num)) hHper (fun α ↦ (hcyl α).1) he he_inj hde hc hJc hnd (Z := ∅)
      ((hg j).1.of_le one_le_two).contMDiffOn (hg j).2.1 (fun z _ ↦ (hg j).2.2.1 z) (hg j).2.2.2.1
  have hmem : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hstart (j : Fin (ℓ + 1)) : y j.castSucc 0 = e (xs j 0) :=
    tendsto_nhds_unique (((hgy j).1.tendsto_at hmem)) ((hxs j).1.tendsto_at 0)
  have hend (j : Fin (ℓ + 1)) : y j.succ 0 = e (xe j 0) :=
    tendsto_nhds_unique (((hgy j).2.tendsto_at hmem)) ((hxe j).1.tendsto_at 0)
  -- The orbits at the junctions: the start orbits of the levels, and `x₁`.
  set y' : Fin (ℓ + 2) → ℝ → M := Fin.lastCases x₁ xs with hy'_def
  have hy'P (i : Fin (ℓ + 2)) :
      y' i ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
    induction i using Fin.lastCases with
    | last => simpa [hy'_def] using hx₁P
    | cast j => simpa [hy'_def] using hxsP j
  have hy' (i : Fin (ℓ + 2)) : y i 0 = e (y' i 0) := by
    induction i using Fin.lastCases with
    | last => simp [hy'_def, hyl]
    | cast j => simpa [hy'_def] using hstart j
  refine ⟨ψ ∘ φ, hψ.comp hφ, ℓ, τ, g, y', huniq hx₀P (hy'P 0) ((hy' 0).symm.trans (by simp [hy0])),
    by simp [hy'_def], hy'P, hconv, hdiv, hg, fun j ↦ ⟨by simpa [hy'_def] using (hxs j).1, ?_⟩⟩
  -- The end orbit of each level is the next junction orbit.
  rw [← huniq (hy'P j.succ) (hxeP j) ((hend j).symm.trans (hy' j.succ))]
  exact (hxe j).1

end TauCeti.SmoothTwoForm.IsNondegenerate
