/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
public import TauCeti.Geometry.Symplectic.Floer.StripAction.Isotropic
import TauCeti.Analysis.ODE.BoundaryValue
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential decay of Floer half-strips at a nondegenerate chord

Let $`(V, \omega)` be a finite-dimensional symplectic vector space, $`L_0` and $`L_1` isotropic
subspaces, for instance Lagrangian ones, and $`H : \mathbb{R} \to V \to \mathbb{R}` a $`C^2`
Hamiltonian. A _chord_ from $`L_0` to $`L_1` is a solution $`x` of $`x' = X_{H_t}(x)` with
$`x 0 \in L_0` and $`x 1 \in L_1`. It is _nondegenerate_ when the propagator
$`\Psi` = {name}`TauCeti.dysonSeriesLeft` $`S` of the linearized equation $`\zeta' = S_t \zeta`,
$`S_t = dX_{H_t}(x(t))`, satisfies $`\Psi(1) L_0 \cap L_1 = 0`: the linearized flow moves $`L_0` off
$`L_1`. For Lagrangian subspaces this is the transversality of the time-one image of $`L_0` to
$`L_1`, the condition under which $`x` is a generator of the Floer complex of the pair, and it makes
$`x` an isolated critical point of the action of paths from $`L_0` to $`L_1`.

This file proves the strip counterparts of the exponential decay results of
{module}`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay` for cylinders. The two estimates near
the chord are the cases of
{name}`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_forall_norm_le` and
{name}`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_forall_norm_le` for the
boundary condition $`\xi 0 \in L_0`, $`\xi 1 \in L_1`, whose linearized a priori estimate is
{name}`TauCeti.exists_forall_norm_le_mul_integral_norm_of_disjoint`.

*Paths near a nondegenerate chord.* There are $`\delta > 0` and $`C \ge 0` such that every $`C^1`
path $`\gamma` from $`L_0` to $`L_1` which is $`\delta`-close to $`x` satisfies
$`\|\gamma - x\| \le C \int_0^1 \|\gamma' - X_{H_t}(\gamma)\|`
({forward}`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_disjoint`) and
$`|A_H(\gamma) - A_H(x)| \le C \int_0^1 \|\gamma' - X_{H_t}(\gamma)\|^2`
({forward}`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_disjoint`). In the second
estimate the action
$`A_H(\gamma) = \frac{1}{2} \int_0^1 \omega(\gamma, \gamma') + \int_0^1 H_t(\gamma)` of
{name}`TauCeti.SymplecticForm.hamiltonianAction` has no term linear in $`\gamma - x`, because the
endpoint terms $`\omega(x, \gamma - x)` vanish at $`t = 0` and $`t = 1` on the isotropic $`L_0` and
$`L_1`.

*Exponential decay of the energy.* Let $`u` be a $`C^2` solution of the Floer equation
$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on the half-strip $`(a, \infty) \times [0, 1]`,
with $`u(s, 0) \in L_0`, $`u(s, 1) \in L_1`, uniformly tame $`J` and finite energy, whose paths
$`u(s, \cdot)` converge uniformly on $`[0, 1]` to the nondegenerate chord $`x`. Then the actions
$`A(s)` of the paths $`u(s, \cdot)` converge exponentially fast to $`A_H(x)`
({forward}`TauCeti.SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_disjoint`),
and the energy of $`u` over $`[s, \infty) \times [0, 1]`, which is $`A_H(x) - A(s)`, decays
exponentially in $`s`
({forward (full := TauCeti.SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint)}`SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint`).
These are the cases of
{name (full := TauCeti.SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le)}`SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le`
and
{name (full := TauCeti.SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_forall_norm_le)}`exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_forall_norm_le`
for this boundary condition: the primitive $`\omega(\gamma, \gamma')` vanishes along the horizontal
sides in the isotropic $`L_0` and $`L_1`
({name}`TauCeti.SymplecticForm.integral_symplecticForm_deriv_eq_of_isIsotropic`), so they contribute
equally to the area.

*Exponential convergence.* If moreover $`\partial_s u` is bounded, the paths converge to $`x`
exponentially fast: eventually $`\|u(s, t) - x(t)\| \le C \exp (-\kappa s)` for $`t \in [0, 1]`
({forward}`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_le_exp_of_disjoint`), by the case
of {name}`TauCeti.SymplecticForm.exists_eventually_norm_sub_le_exp_of_forall_norm_le` for this
boundary condition. The slice estimates are likewise the cases of the corresponding statements of
{module}`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay`:
{name}`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_forall_norm_le`,
{name}`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le`
and
{name}`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le`.

Finite-energy Floer strips between Lagrangians in a symplectic manifold are read in this linear
model near their ends; the exponential convergence of their ends to the generating chords is what
places the moduli spaces of strips counted by the Floer differential in weighted Sobolev spaces.

## Main results

In the namespace {name}`TauCeti.SymplecticForm`:

* {forward (full := TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_disjoint)}`exists_forall_norm_sub_le_mul_integral_of_disjoint`:
  a path from $`L_0` to $`L_1` near a nondegenerate chord is uniformly within a constant times the
  $`L^1` norm of its defect.
* {forward (full := TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_disjoint)}`exists_abs_hamiltonianAction_sub_le_of_disjoint`:
  the action difference near a nondegenerate chord is bounded by the squared $`L^2` norm of the
  defect.
* {forward (full := TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_disjoint)}`exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_disjoint`:
  the action defect of a path of a Floer strip near a nondegenerate chord is bounded by the energy
  of its slice.
* {forward (full := TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint)}`exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint`:
  such a path is uniformly within a constant times the square root of the energy of its slice.
* {forward (full := TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint)}`exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint`:
  such a path is close to the chord in terms of the energy of a window $`[s, s + h]` and a bound on
  $`\partial_s u`.
* {forward (full := TauCeti.SymplecticForm.exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_disjoint)}`exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_disjoint`:
  the actions of the paths of a finite-energy Floer half-strip asymptotic to a nondegenerate chord
  converge exponentially fast to the action of the chord.
* {forward (full := TauCeti.SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint)}`exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint`:
  the energy of a finite-energy Floer half-strip asymptotic to a nondegenerate chord decays
  exponentially.
* {forward (full := TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_le_exp_of_disjoint)}`exists_pos_eventually_norm_sub_le_exp_of_disjoint`:
  a finite-energy Floer half-strip with bounded $`\partial_s u` converges exponentially to its
  nondegenerate asymptotic chord.

## References

* A. Floer, _Morse theory for Lagrangian intersections_, J. Differential Geom. *28* (1988),
  513–547 (the exponential convergence of finite-energy strips at transverse intersections).
* J. Robbin and D. Salamon, _Asymptotic behaviour of holomorphic strips_, Ann. Inst. H. Poincaré
  Anal. Non Linéaire *18* (2001), 573–612.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the action estimate behind exponential decay, for cylinders).
-/

public section

open Set Filter Topology MeasureTheory Function intervalIntegral Metric
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {x : ℝ → V} {L₀ L₁ : Submodule ℝ V}

/-- At an orbit {lean}`x` of $`X_{H_t}` with $`\Psi(1) L_0 \cap L_1 = 0`, the linearized equation
$`\xi' = S_t \xi + f`, $`S_t = dX_{H_t}(x(t))`, satisfies $`\|\xi(t)\| \le C_0 \int_0^1 \|f\|` on
$`[0, 1]` for its solutions from {lean}`L₀` to {lean}`L₁`. -/
private theorem exists_forall_norm_le_mul_integral_norm_of_disjoint_map
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁) :
    ∃ C₀, 0 ≤ C₀ ∧ ∀ ⦃w f : ℝ → V⦄, Continuous f →
      (∀ t, HasDerivAt w (fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) (w t) + f t) t) →
      w 0 ∈ L₀ ∧ w 1 ∈ L₁ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ C₀ * ∫ s in (0 : ℝ)..1, ‖f s‖ := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint
    (ω.continuous_fderiv_hamiltonianVectorField_comp hH hxc) zero_le_one hnd
  exact ⟨C₀, hC₀, fun w f hf hw h ↦ hA hf hw h.1 h.2⟩

/-- *Paths near a nondegenerate chord.* Let {lean}`H` be a $`C^2` Hamiltonian and let {lean}`x` be a
chord of its Hamiltonian vector field from {lean}`L₀` to {lean}`L₁`, nondegenerate in the sense that
the propagator $`\Psi` of the linearized equation $`\zeta' = dX_{H_t}(x(t)) \zeta` satisfies
$`\Psi(1) L_0 \cap L_1 = 0`. Then there are $`\delta > 0` and $`C \ge 0` such that every path
$`\gamma` with continuous derivative $`\gamma'`, $`\gamma 0 \in L_0`, $`\gamma 1 \in L_1` and
$`\|\gamma t - x t\| \le \delta` on $`[0, 1]` satisfies
$`\|\gamma(t) - x(t)\| \le C \int_0^1 \|\gamma' - X_{H_s}(\gamma)\| \, ds` on $`[0, 1]`. In
particular {lean}`x` is the only chord from {lean}`L₀` to {lean}`L₁` in this neighbourhood. -/
theorem exists_forall_norm_sub_le_mul_integral_of_disjoint (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁) :
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ {γ γ' : ℝ → V}, Continuous γ' → (∀ t, HasDerivAt γ (γ' t) t) →
      γ 0 ∈ L₀ → γ 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x t‖ ≤ δ) → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖γ t - x t‖ ≤ C * ∫ s in (0 : ℝ)..1, ‖γ' s - ω.hamiltonianVectorField (H s) (γ s)‖ := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_forall_norm_sub_le_mul_integral_of_forall_norm_le hH hx hC₀ hA
  exact ⟨δ, hδ, C, hC, fun hγ' hγ hγ0 hγ1 ↦ h hγ' hγ ⟨sub_mem hγ0 hx0, sub_mem hγ1 hx1⟩⟩

/-- *The action near a nondegenerate chord.* Let {lean}`L₀` and {lean}`L₁` be isotropic, let
{lean}`H` be a $`C^2` Hamiltonian and let {lean}`x` be a chord of its Hamiltonian vector field from
{lean}`L₀` to {lean}`L₁` with $`\Psi(1) L_0 \cap L_1 = 0` for the propagator $`\Psi` of the
linearized equation $`\zeta' = dX_{H_t}(x(t)) \zeta`. Then there are $`\delta > 0` and $`C \ge 0`
such that every path $`\gamma` with continuous derivative $`\gamma'`, $`\gamma 0 \in L_0`,
$`\gamma 1 \in L_1` and $`\|\gamma t - x t\| \le \delta` on $`[0, 1]` satisfies
$`|A_H(\gamma) - A_H(x)| \le C \int_0^1 \|\gamma' - X_{H_t}(\gamma)\|^2 \, dt`. -/
theorem exists_abs_hamiltonianAction_sub_le_of_disjoint (hL₀ : ω.IsIsotropic L₀)
    (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁) :
    ∃ δ > 0, ∃ C, 0 ≤ C ∧ ∀ {γ γ' : ℝ → V}, Continuous γ' → (∀ t, HasDerivAt γ (γ' t) t) →
      γ 0 ∈ L₀ → γ 1 ∈ L₁ → (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - x t‖ ≤ δ) →
      |ω.hamiltonianAction H γ - ω.hamiltonianAction H x| ≤
        C * ∫ t in (0 : ℝ)..1, ‖γ' t - ω.hamiltonianVectorField (H t) (γ t)‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  -- The endpoint terms `ω(x, ξ)` vanish on the isotropic `L₀` and `L₁`.
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_abs_hamiltonianAction_sub_le_of_forall_norm_le hH hx hC₀ hA
    fun w hw ↦ by rw [isIsotropic_iff.1 hL₁ _ hx1 _ hw.2, isIsotropic_iff.1 hL₀ _ hx0 _ hw.1]
  exact ⟨δ, hδ, C, hC, fun hγ' hγ hγ0 hγ1 ↦ h hγ' hγ ⟨sub_mem hγ0 hx0, sub_mem hγ1 hx1⟩⟩

variable {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V} {a c M : ℝ}

/-- *The action defect of a Floer slice near a nondegenerate chord.* Let {lean}`L₀` and {lean}`L₁`
be isotropic, {lean}`H` a $`C^2` Hamiltonian, {lean}`x` a nondegenerate chord from {lean}`L₀` to
{lean}`L₁` as in {name}`TauCeti.SymplecticForm.exists_abs_hamiltonianAction_sub_le_of_disjoint`, and
$`c > 0` and {lean}`M` tameness constants. Then there are $`\delta > 0` and $`K > 0` with the
following property. Let $`u` be $`C^1` on an open set containing the line
$`\{s\} \times \mathbb{R}`, with $`u(s, 0) \in L_0` and $`u(s, 1) \in L_1`, solving the Floer
equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` along the slice at $`s` for almost
complex structures satisfying $`c \|v\|^2 \le \omega(v, J(z) v)` and $`\|J z v\| \le M \|v\|` there.
If the path $`u(s, \cdot)` is $`\delta`-close to {lean}`x` on $`[0, 1]`, its action is within $`K`
times the energy of its slice: $`|A_H(u(s, \cdot)) - A_H(x)| \le K \int_0^1 e(s, t) \, dt`. The
constants depend only on {lean}`ω`, {lean}`H`, {lean}`x`, {lean}`L₀`, {lean}`L₁`, {lean}`c` and
{lean}`M`, not on $`u`, $`J` or $`s`. -/
theorem exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_disjoint
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 < K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U → (∀ t, (s, t) ∈ U) →
      u (s, 0) ∈ L₀ → u (s, 1) ∈ L₁ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (s, t) v)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖J (s, t) v‖ ≤ M * ‖v‖) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (s, t))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ) →
      |ω.hamiltonianAction H (fun t ↦ u (s, t)) - ω.hamiltonianAction H x| ≤
        K * ∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  -- The endpoint terms `ω(x, ξ)` vanish on the isotropic `L₀` and `L₁`.
  obtain ⟨δ, hδ, K, hK, h⟩ :=
    exists_abs_hamiltonianAction_sub_le_mul_setIntegral_floerEnergyDensity_of_forall_norm_le hH hx
      hC₀ hA (fun w hw ↦ by
        rw [isIsotropic_iff.1 hL₁ _ hx1 _ hw.2, isIsotropic_iff.1 hL₀ _ hx0 _ hw.1]) c M hc
  exact ⟨δ, hδ, K, hK, fun hU hu hsU hu0 hu1 ↦ h hU hu hsU ⟨sub_mem hu0 hx0, sub_mem hu1 hx1⟩⟩

/-- *A Floer slice near a nondegenerate chord.* Let {lean}`H` be a $`C^2` Hamiltonian, {lean}`x` a
nondegenerate chord from {lean}`L₀` to {lean}`L₁` as in
{name}`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_disjoint`, and $`c > 0` and
{lean}`M` tameness constants. There are $`\delta > 0` and $`K \ge 0`, depending only on {lean}`ω`,
{lean}`H`, {lean}`x`, {lean}`L₀`, {lean}`L₁`, {lean}`c` and {lean}`M`, such that every path
$`u(s, \cdot)` from {lean}`L₀` to {lean}`L₁` of a Floer solution which is $`\delta`-close to
{lean}`x` on $`[0, 1]` is uniformly within $`K` times the square root of the energy of its slice:
$`\|u(s, t) - x(t)\| \le K \sqrt{\int_0^1 e(s, t) \, dt}` for $`t \in [0, 1]`. -/
theorem exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 ≤ K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U → (∀ t, (s, t) ∈ U) →
      u (s, 0) ∈ L₀ → u (s, 1) ∈ L₁ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (s, t) v)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ‖J (s, t) v‖ ≤ M * ‖v‖) →
      (∀ t ∈ Icc (0 : ℝ) 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (s, t))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ δ) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ K *
        √(∫ t in Icc (0 : ℝ) 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t)) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  obtain ⟨δ, hδ, K, hK, h⟩ :=
    exists_forall_norm_sub_le_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le hH hx hC₀
      hA c M hc
  exact ⟨δ, hδ, K, hK, fun hU hu hsU hu0 hu1 ↦ h hU hu hsU ⟨sub_mem hu0 hx0, sub_mem hu1 hx1⟩⟩

/-- *A path near a nondegenerate chord from the energy of a window.* Let {lean}`H` be a $`C^2`
Hamiltonian, {lean}`x` a nondegenerate chord from {lean}`L₀` to {lean}`L₁` as in
{name}`TauCeti.SymplecticForm.exists_forall_norm_sub_le_mul_integral_of_disjoint`, and $`c > 0` and
{lean}`M` tameness constants. There are $`\delta > 0` and $`K \ge 0`, depending only on {lean}`ω`,
{lean}`H`, {lean}`x`, {lean}`L₀`, {lean}`L₁`, {lean}`c` and {lean}`M`, with the following property.
Let $`u` be $`C^1` on an open set containing $`[s, s + h] \times \mathbb{R}`, $`h > 0`, with
$`u(r, 0) \in L_0` and $`u(r, 1) \in L_1` for $`r \in [s, s + h]`, solving the Floer equation
$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on $`[s, s + h] \times [0, 1]` for almost
complex structures satisfying $`c \|v\|^2 \le \omega(v, J(z) v)` and $`\|J z v\| \le M \|v\|` there,
$`\delta`-close to {lean}`x` there, and with $`\|\partial_s u\| \le L` there. Then for
$`t \in [0, 1]`, $`\|u(s, t) - x(t)\| \le L h + K \sqrt{W / h}`, where $`W` is the energy of $`u`
over $`[s, s + h] \times [0, 1]`. -/
theorem exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_disjoint
    (hH : ContDiff ℝ 2 (uncurry H))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx0 : x 0 ∈ L₀)
    (hx1 : x 1 ∈ L₁)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (c M : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ K, 0 ≤ K ∧ ∀ {u : ℝ × ℝ → V} {J : ℝ × ℝ → AlmostComplexStructure V}
      {U : Set (ℝ × ℝ)} {s h L : ℝ}, IsOpen U → ContDiffOn ℝ 1 u U →
      Icc s (s + h) ×ˢ univ ⊆ U → 0 < h → (∀ r ∈ Icc s (s + h), u (r, 0) ∈ L₀) →
      (∀ r ∈ Icc s (s + h), u (r, 1) ∈ L₁) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ‖u z - x z.2‖ ≤ δ) →
      (∀ z ∈ Icc s (s + h) ×ˢ Icc 0 1, ‖fderiv ℝ u z (1, 0)‖ ≤ L) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ L * h + K * √((∫ z in Icc s (s + h) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) / h) := by
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  obtain ⟨δ, hδ, K, hK, hwin⟩ :=
    exists_forall_norm_sub_le_mul_add_mul_sqrt_setIntegral_floerEnergyDensity_of_forall_norm_le hH
      hx hC₀ hA c M hc
  exact ⟨δ, hδ, K, hK, fun hU hu hR hh hu0 hu1 ↦ hwin hU hu hR hh fun r hr ↦
    ⟨sub_mem (hu0 r hr) hx0, sub_mem (hu1 r hr) hx1⟩⟩

/-- The uniform limit on $`[0, 1]` of paths from {lean}`L₀` to {lean}`L₁` runs from {lean}`L₀` to
{lean}`L₁`. -/
private theorem mem_and_mem_of_tendstoUniformlyOn
    (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀) (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) : x 0 ∈ L₀ ∧ x 1 ∈ L₁ :=
  ⟨L₀.isClosed_of_finiteDimensional.mem_of_tendsto (hux.tendsto_at (left_mem_Icc.2 zero_le_one))
      ((eventually_gt_atTop a).mono hu0),
    L₁.isClosed_of_finiteDimensional.mem_of_tendsto (hux.tendsto_at (right_mem_Icc.2 zero_le_one))
      ((eventually_gt_atTop a).mono hu1)⟩

/-- *Exponential convergence of the action at a nondegenerate chord.* Let {lean}`L₀` and {lean}`L₁`
be isotropic, {lean}`H` a $`C^2` Hamiltonian, and {lean}`u` a $`C^2` solution of the Floer equation
$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on the half-strip $`s > a`, with
$`u(s, 0) \in L_0` and $`u(s, 1) \in L_1`, almost complex structures satisfying
$`c \|v\|^2 \le \omega(v, J(z) v)` and $`\|J z v\| \le M \|v\|` with $`c > 0`, and finite energy.
Suppose that the paths $`u(s, \cdot)` converge uniformly on $`[0, 1]` as $`s \to \infty` to a chord
{lean}`x` of $`X_{H_t}` which is nondegenerate: the propagator $`\Psi` of
$`\zeta' = dX_{H_t}(x(t)) \zeta` satisfies $`\Psi(1) L_0 \cap L_1 = 0`. Then the actions of the
paths converge exponentially fast to the action of {lean}`x`: eventually
$`|A_H(x) - A_H(u(s, \cdot))| \le C \exp (-\kappa s)`, for some $`\kappa > 0`. -/
theorem exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_disjoint
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀)
    (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop,
      |ω.hamiltonianAction H x - ω.hamiltonianAction H (fun t ↦ u (s, t))| ≤
        C * Real.exp (-(κ * s)) := by
  obtain ⟨hx0, hx1⟩ := mem_and_mem_of_tendstoUniformlyOn hu0 hu1 hux
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  -- The endpoint terms `ω(x, ξ)` and the primitive along the horizontal sides vanish on the
  -- isotropic `L₀` and `L₁`.
  exact exists_pos_eventually_abs_hamiltonianAction_sub_le_exp_of_forall_norm_le hH hx hC₀ hA
    (fun w hw ↦ by rw [isIsotropic_iff.1 hL₁ _ hx1 _ hw.2, isIsotropic_iff.1 hL₀ _ hx0 _ hw.1]) hu
    (fun s hs ↦ ⟨sub_mem (hu0 s hs) hx0, sub_mem (hu1 s hs) hx1⟩)
    (fun _ _ hs₁ h ↦ integral_symplecticForm_deriv_eq_of_isIsotropic hL₀ hL₁ h
      (fun s hs ↦ hu0 s (hs₁.trans_le hs.1)) fun s hs ↦ hu1 s (hs₁.trans_le hs.1))
    hc hJc hJM hfloer hE hux

/-- *Exponential decay of the energy at a nondegenerate chord.* Let {lean}`L₀` and {lean}`L₁` be
isotropic, {lean}`H` a $`C^2` Hamiltonian, and {lean}`u` a $`C^2` solution of the Floer equation
$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on the half-strip $`s > a`, with
$`u(s, 0) \in L_0` and $`u(s, 1) \in L_1`, almost complex structures satisfying
$`c \|v\|^2 \le \omega(v, J(z) v)` and $`\|J z v\| \le M \|v\|` with $`c > 0`, and finite energy.
Suppose that the paths $`u(s, \cdot)` converge uniformly on $`[0, 1]` as $`s \to \infty` to a chord
{lean}`x` of $`X_{H_t}` which is nondegenerate: the propagator $`\Psi` of
$`\zeta' = dX_{H_t}(x(t)) \zeta` satisfies $`\Psi(1) L_0 \cap L_1 = 0`. Then the energy of {lean}`u`
over $`[s, \infty) \times [0, 1]` is eventually at most $`C \exp (-\kappa s)`, for some
$`\kappa > 0`. -/
theorem exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀)
    (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∫⁻ z in Ici s ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        ENNReal.ofReal (C * Real.exp (-(κ * s))) := by
  obtain ⟨hx0, hx1⟩ := mem_and_mem_of_tendstoUniformlyOn hu0 hu1 hux
  obtain ⟨C₀, hC₀, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  exact exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_forall_norm_le hH hx
    hC₀ hA
    (fun w hw ↦ by rw [isIsotropic_iff.1 hL₁ _ hx1 _ hw.2, isIsotropic_iff.1 hL₀ _ hx0 _ hw.1]) hu
    (fun s hs ↦ ⟨sub_mem (hu0 s hs) hx0, sub_mem (hu1 s hs) hx1⟩)
    (fun _ _ hs₁ h ↦ integral_symplecticForm_deriv_eq_of_isIsotropic hL₀ hL₁ h
      (fun s hs ↦ hu0 s (hs₁.trans_le hs.1)) fun s hs ↦ hu1 s (hs₁.trans_le hs.1))
    hc hJc hJM hfloer hE hux

/-- *Exponential convergence at a nondegenerate chord.* Under the hypotheses of
{name}`SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint`,
suppose moreover that $`\partial_s u` is bounded by {lean}`L` on the half-strip. Then the paths
$`u(s, \cdot)` converge to the nondegenerate chord {lean}`x` exponentially fast: for some
$`\kappa > 0` and $`C`, eventually $`\|u(s, t) - x(t)\| \le C \exp (-\kappa s)` for every
$`t \in [0, 1]`. -/
theorem exists_pos_eventually_norm_sub_le_exp_of_disjoint {L : ℝ}
    (hL₀ : ω.IsIsotropic L₀) (hL₁ : ω.IsIsotropic L₁) (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (Ioi a ×ˢ univ)) (hu0 : ∀ s, a < s → u (s, 0) ∈ L₀)
    (hu1 : ∀ s, a < s → u (s, 1) ∈ L₁)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J z v‖ ≤ M * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hL : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ‖fderiv ℝ u z (1, 0)‖ ≤ L)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : Disjoint (L₀.map (↑(dysonSeriesLeft
      (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1) : V →ₗ[ℝ] V)) L₁)
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1)) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)) := by
  obtain ⟨hx0, hx1⟩ := mem_and_mem_of_tendstoUniformlyOn hu0 hu1 hux
  obtain ⟨κ₀, hκ₀, C₀, hdecay⟩ :=
    exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp_of_disjoint hL₀ hL₁ hH hu hu0
      hu1 hc hJc hJM hfloer hE hx hnd hux
  obtain ⟨C₁, hC₁, hA⟩ := exists_forall_norm_le_mul_integral_norm_of_disjoint_map hH hx hnd
  obtain ⟨C, hC⟩ := exists_eventually_norm_sub_le_exp_of_forall_norm_le hH hx hC₁ hA
    (hu.of_le (by norm_num)) (fun s hs ↦ ⟨sub_mem (hu0 s hs) hx0, sub_mem (hu1 s hs) hx1⟩) hc hJc
    hJM hfloer hL hux hdecay
  exact ⟨κ₀ / 3, by positivity, C, hC⟩

end TauCeti.SymplecticForm
