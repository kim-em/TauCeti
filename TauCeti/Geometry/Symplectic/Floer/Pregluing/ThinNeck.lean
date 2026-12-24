/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.Basic
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# Thin necks of Floer cylinders converging to a broken trajectory

Let $`(V, \omega)` be a finite-dimensional symplectic vector space, $`H` a $`C^3` Hamiltonian of
period one in time, and $`J_t(y)` a family of almost complex structures of period one tamed by
$`\omega` on a compact set $`K`, all of whose one-periodic orbits are nondegenerate. Let $`w_k` be
Floer cylinders with loops in $`K`, and $`R_k \to \infty` gluing parameters, such that the
translates $`w_k(s - R_k, t)` and $`w_k(s + R_k, t)` converge in $`C^1`, locally uniformly, to Floer
cylinders $`u` and $`v`: the sequence converges to the trajectory broken once, at an orbit $`x`,
into $`u` from $`x_-` to $`x` and $`v` from $`x` to $`x_+`. This file shows that the sequence then
has _thin necks and ends_: for every $`\delta > 0` there is a $`T` such that, for all large $`k`,

* on the neck $`[-(R_k - T), R_k - T] \times [0, 1]`, $`w_k` is $`\delta`-close to $`x` and has
  energy at most $`\delta`
  ({forward (full := TauCeti.SymplecticForm.exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck)}`SymplecticForm.exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`);
* on every window $`[a, -(R_k + T)] \times [0, 1]` of the negative end, $`w_k` is $`\delta`-close to
  $`x_-` and has energy at most $`\delta`
  ({forward (full := TauCeti.SymplecticForm.exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd)}`SymplecticForm.exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd`);
* on every window $`[R_k + T, b] \times [0, 1]` of the positive end, $`w_k` is $`\delta`-close to
  $`x_+` and has energy at most $`\delta`
  ({forward (full := TauCeti.SymplecticForm.exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd)}`SymplecticForm.exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd`).

These are the neck and end hypotheses of the a priori estimate for Floer cylinders near a broken
trajectory,
{name}`TauCeti.SymplecticForm.eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck`. With
them that estimate holds for every sequence converging to the broken trajectory in this sense: for
$`1 \le p < \infty` and $`r > 0`, the differences $`w_k - w_{R_k}` from the pre-glued maps
eventually have $`W^{1,p}` norm at most $`r`
({forward (full := TauCeti.SymplecticForm.eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction)}`SymplecticForm.eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction`).
There the convergence of $`u` and $`v` to their asymptotic orbits is exponential in $`C^1`, as the
estimate requires, and supplies the convergence of their loops and actions used here.

The convergence to the broken trajectory is assumed in the form that involves no energy loss: the
actions $`A_H` of the loops of $`w_k` tend to $`A_H(x_-)` and $`A_H(x_+)` at the two ends, those of
$`u` to $`A_H(x_-)` and $`A_H(x)`, and those of $`v` to $`A_H(x)` and $`A_H(x_+)`. Only the
convergence $`u(s, 0) \to x(0)`, $`u(s, 0) \to x_-(0)` and $`v(s, 0) \to x_+(0)` at the time
$`t = 0` is used.

The proof is energy accounting followed by the isolation of nondegenerate orbits.

* *Energy accounting.* The energy of a Floer cylinder over a window $`[a, b] \times [0, 1]` is the
  increase $`A_H(w(b, \cdot)) - A_H(w(a, \cdot))` of the action
  ({name}`TauCeti.SymplecticForm.integral_floerEnergyDensity_eq_hamiltonianAction_sub`), which is
  monotone in $`s` ({name}`TauCeti.SymplecticForm.monotone_hamiltonianAction_of_floer`). The actions
  of the loops of $`w_k` at $`\mp R_k + s` tend to those of $`u` and $`v` at $`s`
  ({name}`TauCeti.SymplecticForm.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly`). So
  the energy of the neck tends to $`A_H(v(-T, \cdot)) - A_H(u(T, \cdot))`, which is small for large
  $`T`, and the energy of the negative end beyond $`-(R_k + T)` is at most
  $`A_H(w_k(-(R_k + T), \cdot)) - A_H(x_-)`, which tends to $`A_H(u(-T, \cdot)) - A_H(x_-)`.
* *Isolation.* A window of small energy runs near a single orbit, and that orbit is the one near
  which the window passes at one point
  ({name}`TauCeti.SymplecticForm.exists_pos_forall_dist_lt_of_floer_of_dist_lt`). At the edge of the
  neck next to $`u`, the loop of $`w_k` is close to that of $`u` at a large $`s`, hence to $`x`.

Both steps are local in $`s`: the window estimate behind them
({forward}`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le`)
only sees a Floer solution on $`S \times \mathbb{R}` for an open interval $`S` of heights. So the
neck $`[b_k + T, c_k - T]` between a level $`u` reached at the offsets $`b_k` and a level $`v`
reached at the offsets $`c_k`, with $`c_k - b_k \to \infty`, is thin as soon as the maps solve the
Floer equation on $`(b_k + a_0, c_k - a_0) \times \mathbb{R}`, with the convergence to the levels
only asked for loop by loop, at $`t = 0` and in action ({name}`TauCeti.SymplecticForm`.
{forward (full := TauCeti.SymplecticForm.eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Ioo)}`eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Ioo`).
This covers Floer half-cylinders $`w_k` on $`(a_0, \infty) \times \mathbb{R}`, such as the readings
of Floer solutions on a punctured surface in the chart of a cylindrical end, with $`b_k = 0`
({name}`TauCeti.SymplecticForm`.
{forward (full := TauCeti.SymplecticForm.eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck)}`eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`),
and the same accounting shows that every window $`[c_k + T, b]` beyond the last level reached at
offsets $`c_k \ge 0` is thin ({name}`TauCeti.SymplecticForm`.
{forward (full := TauCeti.SymplecticForm.eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end)}`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end`).
It also covers cylinders $`w_k` that solve the Floer equation only on
$`(-\infty, R_k - S_0) \times \mathbb{R}`, or only on $`(R_k + S_0, \infty) \times \mathbb{R}`, such
as cylinders with domain-dependent data translated by $`-R_k` which are cylindrical outside
$`[-S_0, S_0] \times \mathbb{R}`: their neck and negative end, respectively their positive end, are
thin ({name}`TauCeti.SymplecticForm`.
{forward (full := TauCeti.SymplecticForm.eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Iio)}`eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Iio`,
{name}`TauCeti.SymplecticForm`.
{forward (full := TauCeti.SymplecticForm.eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd_of_Iio)}`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd_of_Iio`
and {name}`TauCeti.SymplecticForm`.
{forward (full := TauCeti.SymplecticForm.eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd_of_Ioi)}`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd_of_Ioi`;
their uniform exponential bounds are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.ThinNeck`), and the
statements for Floer cylinders above are their special case. The loop convergence these ask for
follows from $`C^1` convergence, locally uniformly: on the surface, read through the chart of the
end
({name}`TauCeti.SymplecticForm.tendsto_comp_and_tendsto_hamiltonianAction_of_tendstoLocallyUniformlyOn`),
and for the translates by the offsets $`c_k`
({name}`TauCeti.SymplecticForm.tendsto_hamiltonianAction_comp_add`).

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind gluing.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

/-- *A window of small action increase near an orbit at one point.* Let {lean}`y` be a one-periodic
orbit in {lean}`K`, under the hypotheses of {name}`exists_pos_forall_dist_lt_of_floer_of_dist_lt`.
For every $`\varepsilon > 0` there are $`\delta`, $`\rho` and $`\eta > 0` such that the following
holds for a Floer solution $`w` on $`S \times \mathbb{R}`, for an open interval $`S` of heights,
with loops of period one in {lean}`K`, such as a Floer cylinder on $`\mathbb{R} \times \mathbb{R}`,
the reading of a Floer solution in a cylindrical end chart, or a cylinder with domain-dependent data
on the part where the data are cylindrical. If $`[a, b] \subseteq S`, the action increases by less
than $`\delta` from the loop at $`a` to the loop at $`b`, with $`a + \rho \le b - \rho`, and
$`w(s_0, 0)` is within $`\eta` of $`y(0)` for some $`s_0 \in [a + \rho, b - \rho]`, then on every
window $`[c, d] \subseteq [a + \rho, b - \rho]` the map $`w` is {lean}`ε`-close to {lean}`y` and has
energy at most {lean}`ε`. -/
theorem exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
    {y : ℝ → V} (hyper : Periodic y 1)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hyK : ∀ t, y t ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ ρ > 0, ∃ η > 0, ∀ ⦃w : ℝ × ℝ → V⦄ ⦃S : Set ℝ⦄, IsOpen S → S.OrdConnected →
      ContDiffOn ℝ 3 w (S ×ˢ univ) →
      (∀ s ∈ S, Periodic (fun t ↦ w (s, t)) 1) → (∀ s ∈ S, ∀ t, w (s, t) ∈ K) →
      (∀ z ∈ S ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (w z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) w z : ℝ × ℝ →ₗ[ℝ] V)) →
      ∀ ⦃a b : ℝ⦄, Icc a b ⊆ S → a + ρ ≤ b - ρ →
        ω.hamiltonianAction H (fun t ↦ w (b, t)) - ω.hamiltonianAction H (fun t ↦ w (a, t)) < δ →
        ∀ s₀ ∈ Icc (a + ρ) (b - ρ), dist (w (s₀, 0)) (y 0) < η →
        ∀ ⦃c d : ℝ⦄, a + ρ ≤ c → d ≤ b - ρ →
          (∀ z ∈ Icc c d ×ˢ Icc 0 1, ‖w z - y z.2‖ ≤ ε) ∧
          ∫ z in Icc c d ×ˢ Icc 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) w z ≤ ε := by
  obtain ⟨δ, hδ, ρ, hρ, η, hη, hclose⟩ := exists_pos_forall_dist_lt_of_floer_of_dist_lt hH hHper
    hW hJ hJper hK hKW hJt hL hnd hyper hy hyK hε
  refine ⟨min δ ε, lt_min hδ hε, ρ, hρ, η, hη,
    fun w S hS hSc hw hwper hwK hwF a b hab hρab hA s₀ hs₀ h₀ c d hc hd ↦ ⟨fun z hz ↦ ?_, ?_⟩⟩
  · -- The energy of the open window is at most the increase of the action over the closed one.
    have hE : ∫⁻ z in Ioo a b ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) w z) <
          ENNReal.ofReal δ := by
      refine (lintegral_mono_set (Set.prod_mono Ioo_subset_Icc_self le_rfl)).trans_lt ?_
      rw [ω.setLIntegral_floerEnergyDensity_eq_ofReal_hamiltonianAction_sub
        (J := fun z ↦ J z.2 (w z)) (fun z hz ↦ hJt _ _ (hwK _ (hab hz.1) _))
        (hH.of_le (by norm_num)) (hS.prod isOpen_univ) (hw.of_le (by norm_num))
        (by linarith [hρ]) (fun z hz ↦ ⟨hab hz.1, mem_univ _⟩)
        (fun s hs ↦ by simpa using hwper s (hab hs) 0)
        fun z hz ↦ hwF z ⟨hab hz.1, hz.2⟩]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (hA.trans_le (min_le_left _ _))
    have hIoo : ∀ s ∈ Ioo a b, s ∈ S := fun s hs ↦ hab (Ioo_subset_Icc_self hs)
    rw [← dist_eq_norm]
    exact (hclose hρab (hw.mono (Set.prod_mono (fun s hs ↦ hIoo s hs) le_rfl))
      (fun s hs ↦ hwper s (hIoo s hs)) (fun s hs ↦ hwK s (hIoo s hs))
      (fun z hz ↦ hwF z ⟨hIoo _ hz.1, hz.2⟩) hE s₀ hs₀ h₀ z.1
      ⟨hc.trans hz.1.1, hz.1.2.trans hd⟩ z.2).le
  · rcases le_or_gt c d with hcd | hcd
    · -- The energy of `[c, d]` is the increase of the action, which is monotone along `w`.
      have hmono := ω.monotoneOn_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (w z))
        hS (hH.of_le (by norm_num)) (hw.of_le (by norm_num)) hwper
        (fun z hz ↦ hJt _ _ (hwK _ hz.1 _)) hwF
      have hcd' : Icc c d ⊆ Icc a b := Icc_subset_Icc (by linarith [hρ]) (by linarith [hρ])
      rw [ω.integral_floerEnergyDensity_eq_hamiltonianAction_sub (hH.of_le (by norm_num))
        (hS.prod isOpen_univ) (hw.of_le (by norm_num)) hcd
        (fun z hz ↦ ⟨hab (hcd' hz.1), mem_univ _⟩)
        (fun s hs ↦ by simpa using hwper s (hab (hcd' hs)) 0)]
      have h₁ := hmono (hab (left_mem_Icc.2 (by linarith [hρ])))
        (hab (hcd' (left_mem_Icc.2 hcd))) (by linarith)
      have h₂ := hmono (hab (hcd' (right_mem_Icc.2 hcd)))
        (hab (right_mem_Icc.2 (by linarith [hρ]))) (by linarith)
      linarith [min_le_right δ ε]
    · rw [Icc_eq_empty (not_le.2 hcd), empty_prod, Measure.restrict_empty, integral_zero_measure]
      exact hε.le

/-! ### Half-cylinders

The energy accounting applies to maps that solve the Floer equation on
$`(b_k + a_0, c_k - a_0) \times \mathbb{R}` between two levels reached at the offsets $`b_k` and
$`c_k`, and so to Floer half-cylinders $`w_k` on $`(a_0, \infty) \times \mathbb{R}`, such as the
readings of Floer solutions on a punctured surface in the chart of a cylindrical end, with the
convergence to the levels of the limit only asked for loop by loop: at the heights $`s` near the
first level $`u`, and at the heights $`s + c_k` near a level $`v` broken off along the end. -/

/-- *The neck between two levels reached at offsets is thin.* Let {lean}`H`, {lean}`J` and {lean}`K`
be as in {forward}`exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`, and let
{lean}`x` be a one-periodic orbit in {lean}`K`. Let {lean}`u` and {lean}`v` be maps whose loops have
actions tending to $`A_H(x)` as $`s \to \infty`, respectively $`s \to -\infty`, with
$`u(s, 0) \to x(0)` as $`s \to \infty`. Let $`b_k` and $`c_k` be offsets with
$`c_k - b_k \to \infty`, and $`w_k` be $`C^3` solutions of the Floer equation on
$`(b_k + a_0, c_k - a_0) \times \mathbb{R}` with loops of period one in {lean}`K` there, such that
for all large $`s` the loops $`w_k(s + b_k, \cdot)` converge to $`u(s, \cdot)` at $`t = 0` and in
action, and for all $`s` near $`-\infty` the actions of the loops $`w_k(s + c_k, \cdot)` converge to
that of $`v(s, \cdot)`.

Then for every $`\delta > 0` and every large $`T`, for all large $`k`, $`w_k` is {lean}`δ`-close to
{lean}`x` and has energy at most {lean}`δ` on the neck $`[b_k + T, c_k - T] \times [0, 1]`. -/
theorem eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Ioo
    {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {x : ℝ → V} (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxK : ∀ t, x t ∈ K)
    {u v : ℝ × ℝ → V} (hux : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (x 0)))
    (hAu : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (hAv : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H x)))
    {w : ι → ℝ × ℝ → V} {a₀ : ℝ} {b c : ι → ℝ} (hbc : Tendsto (fun k ↦ c k - b k) l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (Ioo (b k + a₀) (c k - a₀) ×ˢ univ))
    (hwper : ∀ k, ∀ s ∈ Ioo (b k + a₀) (c k - a₀), Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ s ∈ Ioo (b k + a₀) (c k - a₀), ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ Ioo (b k + a₀) (c k - a₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwu : ∀ᶠ s in atTop, Tendsto (fun k ↦ w k (s + b k, 0)) l (𝓝 (u (s, 0))))
    (hAwu : ∀ᶠ s in atTop, Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ w k (s + b k, t))) l
      (𝓝 (ω.hamiltonianAction H (fun t ↦ u (s, t)))))
    (hAwv : ∀ᶠ s in atBot,
      Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ w k (s + c k, t))) l
        (𝓝 (ω.hamiltonianAction H (fun t ↦ v (s, t))))) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc (b k + T) (c k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (b k + T) (c k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  obtain ⟨δ₁, hδ₁, ρ, -, η, hη, hwin⟩ :=
    exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le hH hHper hW hJ hJper hK hKW
      hJt hL hnd hxper hx hxK hδ
  set A := ω.hamiltonianAction H x
  have hsub : Tendsto (fun T : ℝ ↦ T - ρ) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b + ρ, fun T hT ↦ by linarith⟩
  have hneg : Tendsto (fun T : ℝ ↦ ρ - T) atTop atBot :=
    tendsto_atTop_atBot.2 fun b ↦ ⟨ρ - b, fun T hT ↦ by linarith⟩
  -- For large `T`: the action of `u(T - ρ, ·)` is above `A_H(x) - δ₁ / 2`, that of `v(ρ - T, ·)`
  -- below `A_H(x) + δ₁ / 2`, `u(T, 0)` is within `η / 2` of `x(0)`, and the loops converge there.
  filter_upwards [hsub.eventually (hAu.eventually (lt_mem_nhds (show A - δ₁ / 2 < A by linarith))),
    hneg.eventually (hAv.eventually (gt_mem_nhds (show A < A + δ₁ / 2 by linarith))),
    hux.eventually (Metric.ball_mem_nhds _ (half_pos hη)), hwu, hsub.eventually hAwu,
    hneg.eventually hAwv, eventually_gt_atTop (a₀ + ρ)] with T hTu hTv hTx hwT hAwT hAvT hT
  replace hTx : dist (u (T, 0)) (x 0) < η / 2 := Metric.mem_ball.1 hTx
  filter_upwards [(hAvT.sub hAwT).eventually (gt_mem_nhds (show
      ω.hamiltonianAction H (fun t ↦ v (ρ - T, t)) -
        ω.hamiltonianAction H (fun t ↦ u (T - ρ, t)) < δ₁ by linarith)),
    hwT.eventually (Metric.ball_mem_nhds _ (half_pos hη)), hbc.eventually_ge_atTop (2 * T)]
    with k hAk hxk hck
  replace hxk : dist (w k (T + b k, 0)) (u (T, 0)) < η / 2 := Metric.mem_ball.1 hxk
  -- The window `(T - ρ + b_k, ρ - T + c_k)`, at whose left inner edge `w_k` is within `η` of
  -- `x(0)`.
  exact hwin isOpen_Ioo ordConnected_Ioo (hw k) (hwper k) (hwK k) (hwF k) (a := T - ρ + b k)
    (b := ρ - T + c k) (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by linarith) hAk
    (T + b k) ⟨by linarith, by linarith⟩
    ((dist_triangle _ (u (T, 0)) _).trans_lt (by linarith)) (by linarith) (by linarith)

/-- *The neck of Floer half-cylinders breaking along their end is thin.* Let {lean}`H`, {lean}`J`
and {lean}`K` be as in
{forward}`exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`, and let {lean}`x`
be a one-periodic orbit in {lean}`K`. Let {lean}`u` and {lean}`v` be maps whose loops have actions
tending to $`A_H(x)` as $`s \to \infty`, respectively $`s \to -\infty`, with $`u(s, 0) \to x(0)` as
$`s \to \infty`. Let $`w_k` be $`C^3` solutions of the Floer equation on the half-cylinder
$`(a_0, \infty) \times \mathbb{R}` with loops of period one in {lean}`K`, and $`c_k \to \infty`
offsets, such that for all large $`s` the loops $`w_k(s, \cdot)` converge to $`u(s, \cdot)` at
$`t = 0` and in action, and for all $`s` near $`-\infty` the actions of the loops
$`w_k(s + c_k, \cdot)` converge to that of $`v(s, \cdot)`.

Then for every $`\delta > 0` and every large $`T`, for all large $`k`, $`w_k` is {lean}`δ`-close to
{lean}`x` and has energy at most {lean}`δ` on the neck $`[T, c_k - T] \times [0, 1]`. -/
theorem eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck {ι : Type*}
    {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {x : ℝ → V} (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxK : ∀ t, x t ∈ K)
    {u v : ℝ × ℝ → V} (hux : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (x 0)))
    (hAu : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (hAv : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H x)))
    {w : ι → ℝ × ℝ → V} {a₀ : ℝ} {c : ι → ℝ} (hc : Tendsto c l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (Ioi a₀ ×ˢ univ))
    (hwper : ∀ k, ∀ s ∈ Ioi a₀, Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ s ∈ Ioi a₀, ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ Ioi a₀ ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwu : ∀ᶠ s in atTop, Tendsto (fun k ↦ w k (s, 0)) l (𝓝 (u (s, 0))))
    (hAwu : ∀ᶠ s in atTop, Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) l
      (𝓝 (ω.hamiltonianAction H (fun t ↦ u (s, t)))))
    (hAwv : ∀ᶠ s in atBot,
      Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ w k (s + c k, t))) l
        (𝓝 (ω.hamiltonianAction H (fun t ↦ v (s, t))))) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (c k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (c k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  -- The case `b_k = 0`, on `(a₀, c_k - a₀) ⊆ (a₀, ∞)`.
  have hU (k : ι) : Ioo (0 + a₀) (c k - a₀) ⊆ Ioi a₀ := fun s hs ↦ mem_Ioi.2 (by linarith [hs.1])
  simpa only [zero_add] using
    eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Ioo hH hHper hW
      hJ hJper hK hKW hJt hL hnd hxper hx hxK hux hAu hAv (b := fun _ ↦ 0)
      (by simpa only [sub_zero] using hc) (fun k ↦ (hw k).mono (prod_mono (hU k) le_rfl))
      (fun k s hs ↦ hwper k s (hU k hs)) (fun k s hs ↦ hwK k s (hU k hs))
      (fun k z hz ↦ hwF k z ⟨hU k hz.1, hz.2⟩) (by simpa only [add_zero] using hwu)
      (by simpa only [add_zero] using hAwu) hAwv

/-- *The end of Floer half-cylinders beyond a broken-off level is thin.* Let {lean}`H`, {lean}`J`
and {lean}`K` be as in
{forward}`exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`, and let {lean}`y`
be a one-periodic orbit in {lean}`K`. Let {lean}`g` be a map whose loops have actions tending to
$`A_H(y)` as $`s \to \infty`, with $`g(s, 0) \to y(0)`. Let $`w_k` be $`C^3` solutions of the Floer
equation on the half-cylinder $`(a_0, \infty) \times \mathbb{R}` with loops of period one in
{lean}`K`, whose loops have actions tending to $`A_H(y)` as $`s \to \infty` for all large $`k`, and
$`c_k \ge 0` offsets such that for all large $`s` the loops $`w_k(s + c_k, \cdot)` converge to
$`g(s, \cdot)` at $`t = 0` and in action.

Then for every $`\delta > 0` and every large $`T`, for all large $`k` and every $`b`, $`w_k` is
{lean}`δ`-close to {lean}`y` and has energy at most {lean}`δ` on the window
$`[c_k + T, b] \times [0, 1]`. With $`c_k = 0` and {lean}`g` the first level this is the end of a
sequence that does not break; with $`c_k \to \infty` and {lean}`g` the level broken off last, the
end beyond it. -/
theorem eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end
    {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {y : ℝ → V} (hyper : Periodic y 1)
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hyK : ∀ t, y t ∈ K)
    {g : ℝ × ℝ → V} (hgy : Tendsto (fun s ↦ g (s, 0)) atTop (𝓝 (y 0)))
    (hAg : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ g (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    {w : ι → ℝ × ℝ → V} {a₀ : ℝ} {c : ι → ℝ} (hc : ∀ᶠ k in l, 0 ≤ c k)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) (Ioi a₀ ×ˢ univ))
    (hwper : ∀ k, ∀ s ∈ Ioi a₀, Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ s ∈ Ioi a₀, ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ Ioi a₀ ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwy : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H y)))
    (hwg : ∀ᶠ s in atTop, Tendsto (fun k ↦ w k (s + c k, 0)) l (𝓝 (g (s, 0))))
    (hAwg : ∀ᶠ s in atTop,
      Tendsto (fun k ↦ ω.hamiltonianAction H (fun t ↦ w k (s + c k, t))) l
        (𝓝 (ω.hamiltonianAction H (fun t ↦ g (s, t))))) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (c k + T) b ×ˢ Icc 0 1, ‖w k z - y z.2‖ ≤ δ) ∧
      ∫ z in Icc (c k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  obtain ⟨δ₁, hδ₁, ρ, hρ, η, hη, hwin⟩ :=
    exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le hH hHper hW hJ hJper hK hKW
      hJt hL hnd hyper hy hyK hδ
  set A := ω.hamiltonianAction H y
  have hsub : Tendsto (fun T : ℝ ↦ T - ρ) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b + ρ, fun T hT ↦ by linarith⟩
  -- For large `T`: the action of `g(T - ρ, ·)` is above `A_H(y) - δ₁ / 2`, `g(T, 0)` is within
  -- `η / 2` of `y(0)`, and the loops converge there.
  filter_upwards [hsub.eventually (hAg.eventually (lt_mem_nhds (show A - δ₁ / 2 < A by linarith))),
    hgy.eventually (Metric.ball_mem_nhds _ (half_pos hη)), hwg, hsub.eventually hAwg,
    eventually_gt_atTop (a₀ + ρ)] with T hTg hTy hwT hAwT hT
  replace hTy : dist (g (T, 0)) (y 0) < η / 2 := Metric.mem_ball.1 hTy
  filter_upwards [hAwT.eventually (lt_mem_nhds (show A - δ₁ <
      ω.hamiltonianAction H (fun t ↦ g (T - ρ, t)) by linarith)),
    hwT.eventually (Metric.ball_mem_nhds _ (half_pos hη)), hAwy, hc] with k hAk hxk hAwk hck b
  replace hxk : dist (w k (T + c k, 0)) (g (T, 0)) < η / 2 := Metric.mem_ball.1 hxk
  -- The actions of the loops of `w_k` are at most `A_H(y)`, being monotone with limit `A_H(y)`.
  have hmono := ω.monotoneOn_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (w k z))
    isOpen_Ioi (hH.of_le (by norm_num)) ((hw k).of_le (by norm_num)) (hwper k)
    (fun z hz ↦ hJt _ _ (hwK k _ hz.1 _)) (hwF k)
  have hb : a₀ < max b (c k + T) + ρ := by linarith [le_max_right b (c k + T)]
  have hup : ω.hamiltonianAction H (fun t ↦ w k (max b (c k + T) + ρ, t)) ≤ A :=
    ge_of_tendsto hAwk ((eventually_ge_atTop _).mono fun s hs ↦ hmono hb (hb.trans_le hs) hs)
  -- The window `(T - ρ + c_k, b')`, with `b' - ρ = max b (c_k + T)`, at whose left inner edge
  -- `w_k` is within `η` of `y(0)`.
  exact hwin isOpen_Ioi ordConnected_Ioi (hw k) (hwper k) (hwK k) (hwF k) (a := T - ρ + c k)
    (b := max b (c k + T) + ρ) (fun s hs ↦ mem_Ioi.2 (by linarith [hs.1]))
    (by linarith [le_max_right b (c k + T)]) (by linarith) (T + c k)
    ⟨by linarith, by linarith [le_max_right b (c k + T)]⟩
    ((dist_triangle _ (g (T, 0)) _).trans_lt (by linarith)) (by linarith)
    (by linarith [le_max_left b (c k + T)])

/-! ### Cylinders solving the Floer equation of $`H` up to or beyond the neck

Let $`w_k` be cylinders that solve the Floer equation of $`H_t dt` on
$`(-\infty, R_k - S_0) \times \mathbb{R}`, such as cylinders with domain-dependent data translated
by $`-R_k` which are $`H_t dt` for $`s \le -S_0`, at whose negative end a Floer cylinder $`u` breaks
off. Their neck and their negative end lie in that region, and the energy accounting of Floer
cylinders applies there through the window estimate
{forward}`exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le` on the open interval
$`(-\infty, R_k - S_0)` of heights. Likewise, if $`w_k` solves the Floer equation of $`H_t dt` on
$`(R_k + S_0, \infty) \times \mathbb{R}`, its translate by $`R_k` is a Floer half-cylinder on
$`(S_0, \infty) \times \mathbb{R}`, so its positive end is thin by the half-cylinder end case. -/

/-- *The neck of cylinders broken off the negative end of domain-dependent data is thin.* Let
{lean}`H`, {lean}`J` and {lean}`K` be as in
{forward}`exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`, and let {lean}`x`
be a one-periodic orbit in {lean}`K`. Let {lean}`u` and {lean}`v` be $`C^1` maps whose loops have
actions tending to $`A_H(x)` as $`s \to \infty`, respectively $`s \to -\infty`, with
$`u(s, 0) \to x(0)` as $`s \to \infty`. Let $`w_k` be $`C^3` cylinders with loops of period one, and
$`R_k \to \infty`, such that $`w_k` solves the Floer equation of $`H_t dt` and $`J_t` on
$`(-\infty, R_k - S_0) \times \mathbb{R}`, with loops there in {lean}`K`, and the translates
$`w_k(s - R_k, t)` and $`w_k(s + R_k, t)` converge to {lean}`u` and {lean}`v` in $`C^1`, locally
uniformly.

Then for every $`\delta > 0` and every large $`T`, for all large $`k`, $`w_k` is {lean}`δ`-close to
{lean}`x` and has energy at most {lean}`δ` on the neck $`[-(R_k - T), R_k - T] \times [0, 1]`. -/
theorem eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Iio
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {x : ℝ → V} (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxK : ∀ t, x t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (x 0)))
    (hAu : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (hAv : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H x)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop) {S₀ : ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k)) (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ s ∈ Iio (R k - S₀), ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ Iio (R k - S₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  have hw1 (k : ι) : ContDiff ℝ 1 (w k) := (hw k).of_le (by norm_num)
  have hsub (k : ι) (z : ℝ × ℝ) : z - (R k, 0) = z + (-R k, 0) := by
    rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  -- The neck between the levels `u` and `v`, reached at the offsets `-R_k` and `R_k`, on
  -- `(-R_k + S₀, R_k - S₀) ⊆ (-∞, R_k - S₀)`. The loops of `w_k` converge to those of `u` and `v`
  -- there at `t = 0` and in action.
  simpa only [neg_add_eq_sub, neg_sub] using
    eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Ioo hH hHper hW
      hJ hJper hK hKW hJt hL hnd hxper hx hxK hux hAu hAv (a₀ := S₀) (b := fun k ↦ -R k) (c := R)
      (by simpa only [sub_neg_eq_add] using hR.atTop_add_atTop hR) (fun k ↦ (hw k).contDiffOn)
      (fun k s _ ↦ hwper k s) (fun k s hs ↦ hwK k s hs.2) (fun k z hz ↦ hwF k z ⟨hz.1.2, hz.2⟩)
      (.of_forall fun s ↦ by
        simpa only [hsub, Prod.mk_add_mk, add_zero] using
          (hwu.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (s, 0)))
      (.of_forall fun s ↦ ω.tendsto_hamiltonianAction_comp_add hH.continuous (s := s)
        (.of_forall fun k ↦ (hw1 k).contDiffOn) hu (c := fun k ↦ -R k)
        (by simpa only [hsub] using hwu) (by simpa only [hsub] using hdwu))
      (.of_forall fun s ↦ ω.tendsto_hamiltonianAction_comp_add hH.continuous (s := s)
        (.of_forall fun k ↦ (hw1 k).contDiffOn) hv hwv hdwv) δ hδ

/-- *The negative end of cylinders broken off the negative end of domain-dependent data is thin.*
Let {lean}`H`, {lean}`J` and {lean}`K` be as in
{forward}`exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`. Let $`x_-` be a
one-periodic orbit in {lean}`K`, and {lean}`u` a $`C^1` map whose loops have actions tending to
$`A_H(x_-)` as $`s \to -\infty`, with $`u(s, 0) \to x_-(0)`. Let $`w_k` be $`C^3` cylinders with
loops of period one, and $`R_k \to \infty`, such that $`w_k` solves the Floer equation of $`H_t dt`
and $`J_t` on $`(-\infty, R_k - S_0) \times \mathbb{R}`, with loops there in {lean}`K`, the loops of
$`w_k` have actions tending to $`A_H(x_-)` as $`s \to -\infty` for all large $`k`, and the
translates $`w_k(s - R_k, t)` converge to {lean}`u` in $`C^1`, locally uniformly.

Then for every $`\delta > 0` and every large $`T`, for all large $`k` and every $`a`, $`w_k` is
{lean}`δ`-close to $`x_-` and has energy at most {lean}`δ` on the window
$`[a, -(R_k + T)] \times [0, 1]`. -/
theorem eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd_of_Iio
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {xm : ℝ → V} (hxmper : Periodic xm 1)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxmK : ∀ t, xm t ∈ K)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hum : Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)))
    (hAum : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H xm)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop) {S₀ : ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k)) (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ s ∈ Iio (R k - S₀), ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ Iio (R k - S₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwm : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H xm)))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ a,
      (∀ z ∈ Icc a (-(R k + T)) ×ˢ Icc 0 1, ‖w k z - xm z.2‖ ≤ δ) ∧
      ∫ z in Icc a (-(R k + T)) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  obtain ⟨δ₁, hδ₁, ρ, hρ, η, hη, hwin⟩ :=
    exists_pos_forall_norm_sub_le_and_integral_floerEnergyDensity_le hH hHper hW hJ hJper hK hKW
      hJt hL hnd hxmper hxm hxmK hδ
  set A := ω.hamiltonianAction H xm
  have hw1 (k : ι) : ContDiff ℝ 1 (w k) := (hw k).of_le (by norm_num)
  have hsub (k : ι) (z : ℝ × ℝ) : z - (R k, 0) = z + (-R k, 0) := by
    rw [sub_eq_add_neg, Prod.neg_mk, neg_zero]
  have hT₁ : Tendsto (fun T : ℝ ↦ -(T - ρ)) atTop atBot :=
    tendsto_atTop_atBot.2 fun b ↦ ⟨ρ - b, fun T hT ↦ by linarith⟩
  have hT₂ : Tendsto (fun T : ℝ ↦ -T) atTop atBot := tendsto_neg_atTop_atBot
  -- For large `T`: the action of `u(-(T - ρ), ·)` is below `A_H(x₋) + δ₁ / 2` and `u(-T, 0)` is
  -- within `η / 2` of `x₋(0)`.
  filter_upwards [hT₁.eventually (hAum.eventually (Iio_mem_nhds (show A < A + δ₁ / 2 by linarith))),
    hT₂.eventually (hum.eventually (Metric.ball_mem_nhds _ (half_pos hη))),
    eventually_ge_atTop ρ] with T hTu hTx hTρ
  replace hTx : dist (u (-T, 0)) (xm 0) < η / 2 := Metric.mem_ball.1 hTx
  -- The action of the loop of `w_k` at `-(R_k + T - ρ)` converges to that of `u(-(T - ρ), ·)`, and
  -- its loop at `-(R_k + T)` to that of `u` at `-T`.
  have hAwu := ω.tendsto_hamiltonianAction_comp_add hH.continuous (s := -(T - ρ))
    (.of_forall fun k ↦ (hw1 k).contDiffOn) hu (c := fun k ↦ -R k)
    (by simpa only [hsub] using hwu) (by simpa only [hsub] using hdwu)
  have hwx : Tendsto (fun k ↦ w k ((-T, 0) - (R k, 0))) l (𝓝 (u (-T, 0))) :=
    (hwu.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ _)
  filter_upwards [hAwu.eventually (Iio_mem_nhds (show
      ω.hamiltonianAction H (fun t ↦ u (-(T - ρ), t)) < A + δ₁ by linarith)),
      hwx.eventually (Metric.ball_mem_nhds _ (half_pos hη)), hAwm,
      hR.eventually_gt_atTop (max S₀ 0)] with k hAk hxk hAwk hRk a
  replace hxk : dist (w k (-(R k + T), 0)) (u (-T, 0)) < η / 2 := by
    simpa only [Prod.mk_sub_mk, sub_zero, show -T - R k = -(R k + T) by ring] using
      Metric.mem_ball.1 hxk
  rw [show -(T - ρ) + -R k = -(R k + T) + ρ by ring] at hAk
  have hS₀ : -(R k + T) + ρ < R k - S₀ := by
    linarith [le_max_left S₀ 0, le_max_right S₀ 0]
  -- The actions of the loops of `w_k` up to `-(R_k + T) + ρ` are at least `A_H(x₋)`, being
  -- monotone there with limit `A_H(x₋)` at `-∞`.
  have hmono := ω.monotoneOn_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (w k z))
    isOpen_Iio (hH.of_le (by norm_num)) ((hw k).of_le (by norm_num)).contDiffOn
    (fun s _ ↦ hwper k s) (fun z hz ↦ hJt _ _ (hwK k _ hz.1 _)) (hwF k)
  set a' := min a (-(R k + T) - ρ) - ρ
  have ha' : a' < R k - S₀ := by linarith [min_le_right a (-(R k + T) - ρ)]
  have hlow : A ≤ ω.hamiltonianAction H (fun t ↦ w k (a', t)) :=
    le_of_tendsto hAwk ((eventually_le_atBot a').mono fun s hs ↦
      hmono (mem_Iio.2 (hs.trans_lt ha')) (mem_Iio.2 ha') hs)
  -- The window `(a', -(R_k + T) + ρ)`, at whose right inner edge `w_k` is within `η` of `x₋(0)`.
  refine hwin isOpen_Iio ordConnected_Iio (hw k).contDiffOn (fun s _ ↦ hwper k s) (hwK k)
    (hwF k) (a := a') (b := -(R k + T) + ρ)
    (fun s hs ↦ mem_Iio.2 (hs.2.trans_lt hS₀))
    (by linarith [min_le_right a (-(R k + T) - ρ)]) (by linarith) (-(R k + T))
    ⟨by linarith [min_le_right a (-(R k + T) - ρ)], by linarith⟩
    ((dist_triangle _ (u (-T, 0)) _).trans_lt (by linarith))
    (by linarith [min_le_left a (-(R k + T) - ρ)]) (by linarith)

/-- Closeness to an orbit {lean}`y` and an energy bound on a window $`[a, b] \times [0, 1]` for the
translate $`(s, t) \mapsto w(s + c, t)` are the same bounds for {lean}`w` on the window
$`[a + c, b + c] \times [0, 1]`. -/
private theorem forall_norm_sub_le_and_integral_floerEnergyDensity_le_of_comp_add_right
    {w : ℝ × ℝ → V} {y : ℝ → V} {ε a b c : ℝ}
    (h : (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖w (z + (c, 0)) - y z.2‖ ≤ ε) ∧
      ∫ z in Icc a b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (fun z ↦ w (z + (c, 0))) z ≤ ε) :
    (∀ z ∈ Icc (a + c) (b + c) ×ˢ Icc 0 1, ‖w z - y z.2‖ ≤ ε) ∧
      ∫ z in Icc (a + c) (b + c) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) w z ≤ ε := by
  obtain ⟨hclose, hE⟩ := h
  have hpre : (fun z : ℝ × ℝ ↦ z + (c, 0)) ⁻¹' (Icc (a + c) (b + c) ×ˢ Icc 0 1) =
      Icc a b ×ˢ Icc 0 1 := by
    ext ⟨s, t⟩
    simp only [mem_preimage, Prod.mk_add_mk, add_zero, mem_prod, mem_Icc, add_le_add_iff_right]
  refine ⟨fun ⟨s, t⟩ hz ↦ ?_, ?_⟩
  · simpa using hclose (s - c, t) (by rw [← hpre]; simpa using hz)
  · have htr := ω.constSmooth.setIntegral_floerEnergyDensity_cylindrical_comp_add_right H w c
      (Icc (a + c) (b + c) ×ˢ Icc 0 1)
    rw [hpre] at htr
    simp only [floerEnergyDensity_constSmooth] at htr
    exact htr ▸ hE

/-- *The positive end of cylinders broken off the negative end of domain-dependent data is thin.*
Let {lean}`H`, {lean}`J` and {lean}`K` be as in
{forward}`exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`. Let $`x_+` be a
one-periodic orbit in {lean}`K`, and {lean}`v` a $`C^1` map whose loops have actions tending to
$`A_H(x_+)` as $`s \to \infty`, with $`v(s, 0) \to x_+(0)`. Let $`w_k` be $`C^3` cylinders with
loops of period one such that $`w_k` solves the Floer equation of $`H_t dt` and $`J_t` on
$`(R_k + S_0, \infty) \times \mathbb{R}`, with loops there in {lean}`K`, the loops of $`w_k` have
actions tending to $`A_H(x_+)` as $`s \to \infty` for all large $`k`, and the translates
$`w_k(s + R_k, t)` converge to {lean}`v` in $`C^1`, locally uniformly.

Then for every $`\delta > 0` and every large $`T`, for all large $`k` and every $`b`, $`w_k` is
{lean}`δ`-close to $`x_+` and has energy at most {lean}`δ` on the window
$`[R_k + T, b] \times [0, 1]`. -/
theorem eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd_of_Ioi
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {xp : ℝ → V} (hxpper : Periodic xp 1)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxpK : ∀ t, xp t ∈ K)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    (hvp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvp : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} {S₀ : ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k)) (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ s ∈ Ioi (R k + S₀), ∀ t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ Ioi (R k + S₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  have hw1 (k : ι) : ContDiff ℝ 1 (w k) := (hw k).of_le (by norm_num)
  -- The translates `w_k(s + R_k, t)` are Floer half-cylinders on `(S₀, ∞) × ℝ` whose loops
  -- converge to those of `v` at the offsets `0`.
  filter_upwards [eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_end
    hH hHper hW hJ hJper hK hKW hJt hL hnd hxpper hxp hxpK hvp hAvp
    (w := fun k z ↦ w k (z + (R k, 0))) (a₀ := S₀) (c := fun _ ↦ 0) (.of_forall fun _ ↦ le_rfl)
    (fun k ↦ ((hw k).comp (contDiff_id.add contDiff_const)).contDiffOn)
    (fun k s _ ↦ by simpa only [Prod.mk_add_mk, add_zero] using hwper k (s + R k))
    (fun k s hs t ↦ by
      simpa only [Prod.mk_add_mk, add_zero] using
        hwK k (s + R k) (mem_Ioi.2 (by linarith [mem_Ioi.1 hs])) t)
    (fun k z hz ↦ isComplexLinearMap_perturbedFDeriv_comp_add_right (R k) z
      (hwF k _ ⟨mem_Ioi.2 (by simp only [Prod.fst_add]; linarith [mem_Ioi.1 hz.1]),
        by simpa only [Prod.snd_add, add_zero] using hz.2⟩))
    (hAwp.mono fun k hk ↦ by
      simpa only [Prod.mk_add_mk, add_zero, comp_def, id] using
        hk.comp (tendsto_atTop_add_const_right _ (R k) tendsto_id))
    (.of_forall fun s ↦ by
      simpa only [add_zero] using
        (hwv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (s, 0)))
    (.of_forall fun s ↦ by
      simpa only [Prod.mk_add_mk, add_zero] using
        ω.tendsto_hamiltonianAction_comp_add hH.continuous (s := s)
          (.of_forall fun k ↦ (hw1 k).contDiffOn) hv hwv hdwv)
    δ hδ] with T hT
  filter_upwards [hT] with k hk b
  have hk' := hk (b - R k)
  simp only [zero_add] at hk'
  -- Translate the window `[T, b - R_k]` back to `[R_k + T, b]`.
  have h := forall_norm_sub_le_and_integral_floerEnergyDensity_le_of_comp_add_right hk'
  rwa [add_comm T, sub_add_cancel] at h

/-! ### Cylinders

A Floer cylinder solves the Floer equation on $`(-\infty, R_k - S_0) \times \mathbb{R}` and on
$`(R_k + S_0, \infty) \times \mathbb{R}` for every $`S_0`, so its neck and its ends are thin by the
previous section. -/

/-- *The neck of Floer cylinders converging to a broken trajectory is thin.* Let {lean}`H` be a
$`C^3` Hamiltonian of period one in time and $`J_t(y)` a family of almost complex structures of
period one, $`C^2` on an open set $`W \supseteq \mathbb{R} \times K` and tamed by {lean}`ω` on a
compact set {lean}`K`, such that the suspension of the Hamiltonian vector field is globally
Lipschitz and every one-periodic orbit in {lean}`K` is nondegenerate. Let {lean}`x` be a
one-periodic orbit in {lean}`K`, and {lean}`u`, {lean}`v` $`C^1` maps whose loops have actions
tending to $`A_H(x)` as $`s \to \infty`, respectively $`s \to -\infty`, with $`u(s, 0) \to x(0)` as
$`s \to \infty`. Let $`w_k` be $`C^3` solutions of the Floer equation
$`\partial_s w + J_t(w) (\partial_t w - X_{H_t}(w)) = 0` with loops of period one in {lean}`K`, and
$`R_k \to \infty`, such that the translates $`w_k(s - R_k, t)` and $`w_k(s + R_k, t)` converge to
{lean}`u` and {lean}`v` in $`C^1`, locally uniformly.

Then for every $`\delta > 0` there is $`T` such that, for all large $`k`, $`w_k` is {lean}`δ`-close
to {lean}`x` and has energy at most {lean}`δ` on the neck $`[-(R_k - T), R_k - T] \times [0, 1]`. -/
theorem exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {x : ℝ → V} (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxK : ∀ t, x t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ u (s, 0)) atTop (𝓝 (x 0)))
    (hAu : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x)))
    (hAv : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H x)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∀ δ > 0, ∃ T, ∀ᶠ k in l,
      (∀ z ∈ Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc (-(R k - T)) (R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  exact (eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Iio hH hHper
    hW hJ hJper hK hKW hJt hL hnd hxper hx hxK hu hv hux hAu hAv hR (S₀ := 0) hw hwper
    (fun k s _ t ↦ hwK k s t) (fun k z hz ↦ hwF k z ⟨mem_univ _, hz.2⟩) hwu hdwu hwv hdwv δ
    hδ).exists

/-- *The negative end of Floer cylinders converging to a broken trajectory is thin.* Let {lean}`H`,
{lean}`J` and {lean}`K` be as in
{name}`exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`. Let $`x_-` be a
one-periodic orbit in {lean}`K`, and {lean}`u` a $`C^1` map whose loops have actions tending to
$`A_H(x_-)` as $`s \to -\infty`, with $`u(s, 0) \to x_-(0)`. Let $`w_k` be $`C^3` solutions of the
Floer equation with loops of period one in {lean}`K`, whose loops have actions tending to
$`A_H(x_-)` as $`s \to -\infty` for all large $`k`, and $`R_k \to \infty` such that the translates
$`w_k(s - R_k, t)` converge to {lean}`u` in $`C^1`, locally uniformly.

Then for every $`\delta > 0` there is $`T` such that, for all large $`k` and every $`a`, $`w_k` is
{lean}`δ`-close to $`x_-` and has energy at most {lean}`δ` on the window
$`[a, -(R_k + T)] \times [0, 1]`. -/
theorem exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {xm : ℝ → V} (hxmper : Periodic xm 1)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t) (hxmK : ∀ t, xm t ∈ K)
    {u : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hum : Tendsto (fun s ↦ u (s, 0)) atBot (𝓝 (xm 0)))
    (hAum : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H xm)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwm : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H xm)))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l) :
    ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ a,
      (∀ z ∈ Icc a (-(R k + T)) ×ˢ Icc 0 1, ‖w k z - xm z.2‖ ≤ δ) ∧
      ∫ z in Icc a (-(R k + T)) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  exact (eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd_of_Iio
    hH hHper hW hJ hJper hK hKW hJt hL hnd hxmper hxm hxmK hu hum hAum hR (S₀ := 0) hw hwper
    (fun k s _ t ↦ hwK k s t) (fun k z hz ↦ hwF k z ⟨mem_univ _, hz.2⟩) hAwm hwu hdwu δ
    hδ).exists

/-- *The positive end of Floer cylinders converging to a broken trajectory is thin.* Let {lean}`H`,
{lean}`J` and {lean}`K` be as in
{name}`exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`. Let $`x_+` be a
one-periodic orbit in {lean}`K`, and {lean}`v` a $`C^1` map whose loops have actions tending to
$`A_H(x_+)` as $`s \to \infty`, with $`v(s, 0) \to x_+(0)`. Let $`w_k` be $`C^3` solutions of the
Floer equation with loops of period one in {lean}`K`, whose loops have actions tending to
$`A_H(x_+)` as $`s \to \infty` for all large $`k`, and such that the translates $`w_k(s + R_k, t)`
converge to {lean}`v` in $`C^1`, locally uniformly.

Then for every $`\delta > 0` there is $`T` such that, for all large $`k` and every $`b`, $`w_k` is
{lean}`δ`-close to $`x_+` and has energy at most {lean}`δ` on the window
$`[R_k + T, b] \times [0, 1]`. -/
theorem exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {xp : ℝ → V} (hxpper : Periodic xp 1)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxpK : ∀ t, xp t ∈ K)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    (hvp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvp : Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∀ δ > 0, ∃ T, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ := by
  intro δ hδ
  exact (eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd_of_Ioi
    hH hHper hW hJ hJper hK hKW hJt hL hnd hxpper hxp hxpK hv hvp hAvp (S₀ := 0) hw hwper
    (fun k s _ t ↦ hwK k s t) (fun k z hz ↦ hwF k z ⟨mem_univ _, hz.2⟩) hAwp hwv hdwv δ
    hδ).exists

/-- *The a priori estimate for Floer cylinders converging to a broken trajectory.* Let {lean}`H` and
{lean}`J` be as in {name}`exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck`,
with every one-periodic orbit in the compact set {lean}`K` nondegenerate, and let {lean}`x`, $`x_-`,
$`x_+` be one-periodic orbits in {lean}`K`. Let {lean}`u` and {lean}`v` be $`C^2` maps of period one
in $`t` forming a trajectory broken once at {lean}`x`, converging exponentially in $`C^1` to the
stationary cylinders over their asymptotic orbits as in
{name}`eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck`. Let $`w_k` be $`C^3` solutions
of the Floer equation with loops of period one in {lean}`K`, whose loops have actions tending to
$`A_H(x_-)` as $`s \to -\infty` and to $`A_H(x_+)` as $`s \to \infty` for all large $`k`, and
$`R_k \to \infty`, such that the translates $`w_k(s - R_k, t)` and $`w_k(s + R_k, t)` converge to
{lean}`u` and {lean}`v` in $`C^1`, locally uniformly.

Then for $`1 \le p < \infty` and every $`r > 0`, for all large $`k` there is an element $`\xi` of
$`W^{1,p}(\mathbb{R} \times S^1, V)` of norm at most {lean}`r` whose jet is, almost everywhere on
the strip, the jet of $`w_k - w_{R_k}`, where $`w_{R_k}`, given by {name}`TauCeti.Floer.preglue` at
$`x`, $`u`, $`v` and $`R_k`, is the pre-glued map. Unlike
{name}`eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck`, no smallness of the energy or
of the distance to the orbits along the necks and ends of $`w_k` is assumed: it follows from the
convergence and the actions at the ends. -/
theorem eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_tendsto_hamiltonianAction
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    {L : ℝ≥0} (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (H t) (xm t)) t)
    (hxmper : Periodic xm 1) (hxmK : ∀ t, xm t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hup : ∀ s, Periodic (fun t ↦ u (s, t)) 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C₀ * Real.exp (-(κ₀ * s)))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xm t))‖ ≤
          C₀ * Real.exp (κ₀ * s))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C₀ * Real.exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
          C₀ * Real.exp (-(κ₀ * s)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiff ℝ 3 (w k))
    (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1) (hwK : ∀ k s t, w k (s, t) ∈ K)
    (hwF : ∀ k, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (J z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwm : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H xm)))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H xp)))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in l, ∃ ξ : CylinderSobolev.W1p V p,
      (ξ : Lp (V × V × V) p StripSobolev.stripMeasure) =ᵐ[StripSobolev.stripMeasure]
        StripSobolev.jet (w k - Floer.preglue x u v (R k)) ∧ ‖ξ‖ ≤ r := by
  have hHc : Continuous (uncurry H) := hH.continuous
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hv1 : ContDiff ℝ 1 v := hv.of_le one_le_two
  -- The exponential convergence of `u` and `v` gives the convergence of their loops at `t = 0`
  -- and of their actions.
  obtain ⟨hux₀, hAux⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHc hu1 hx (Real.tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hux
  obtain ⟨hum₀, hAum⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHc hu1 hxm (Real.tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hum
  obtain ⟨-, hAvx⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHc hv1 hx (Real.tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hvx
  obtain ⟨hvxp₀, hAvxp⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le hHc hv1 hxp
      (Real.tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hvxp
  -- The return maps at the three orbits fix no nonzero vector.
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by norm_num)
  refine eventually_exists_ae_eq_jet_sub_preglue_and_norm_le_of_neck hH hHper hW hJ hJper hK hKW
    hJt hx hxper (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hx (hnd x hxper hx hxK))
    hxm (by simpa using hxmper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hxm (hnd xm hxmper hxm hxmK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hL hH2 hxp (hnd xp hxpper hxp hxpK))
    hu hv hup hvp hκ₀ hux hum hvx hvxp hR hw hwper hwK hwF hwu hdwu hwv hdwv ?_ ?_ ?_ p hpt hr
  -- The necks and ends are thin.
  · exact exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck hH hHper hW hJ
      hJper hK hKW hJt hL hnd hxper hx hxK hu1 hv1 hux₀ hAux hAvx hR hw hwper hwK hwF hwu hdwu
      hwv hdwv
  · exact exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd hH hHper hW hJ
      hJper hK hKW hJt hL hnd hxmper hxm hxmK hu1 hum₀ hAum hR hw hwper hwK hwF hAwm hwu hdwu
  · exact exists_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd hH hHper hW hJ
      hJper hK hKW hJt hL hnd hxpper hxp hxpK hv1 hvxp₀ hAvxp hw hwper hwK hwF hAwp hwv hdwv

end TauCeti.SymplecticForm
