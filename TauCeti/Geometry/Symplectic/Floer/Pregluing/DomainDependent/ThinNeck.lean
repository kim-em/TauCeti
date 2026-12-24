/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# Thin necks of cylinders with domain-dependent data converging to a broken configuration

Many of the cylinders that break in the one-dimensional moduli spaces of Floer theory carry
domain-dependent data, which are cylindrical only near the ends of the cylinder: a continuation
cylinder from $`H_-` to $`H_+`, or the pair of pants capped at one input by a PSS plane, read on the
cylinder
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder")}`TauCeti.Floer.cappedCylinderComponent`),
which is $`H_{\infty}(t) dt` for $`s \le -3` and $`H_0(t) dt` for $`s \ge 2`. At the boundary of
such a moduli space a Floer cylinder $`u` of the datum $`H_-(t) dt` breaks off the negative end of a
solution $`v` of the domain-dependent data, at an orbit $`x` of $`H_-`, and the solutions near the
broken configuration are those near the pre-glued maps $`w_R = \operatorname{preglue}(x, u, v, R)`
({name}`TauCeti.Floer.preglue`), which carry the data translated by $`-R`. The surjectivity of this
gluing ({name}`TauCeti.SymplecticForm`.
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Pregluing.Surjectivity")}`TauCeti.SymplecticForm.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub`)
asks for uniform exponential bounds on the neck and the ends of the solutions $`w_k` converging to
$`(u, v)`. This file derives them from the convergence and the actions at the ends, as
{module}`TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck` and
{module}`TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori` do for Floer cylinders.

Let $`w_k` be $`C^3` cylinders of period one in $`t`, and $`R_k \to \infty`, such that $`w_k` solves
the Floer equation of $`H_-(t) dt` with structures $`J_-(t)` on
$`(-\infty, R_k - S_0) \times \mathbb{R}` and that of $`H_+(t) dt` with structures $`J_+(t)` on
$`(R_k + S_0, \infty) \times \mathbb{R}`, with loops there in a compact set $`K` on which both
families are tame and every one-periodic orbit of $`H_-` and of $`H_+` is nondegenerate. Suppose
that the translates $`w_k(s - R_k, t)` and $`w_k(s + R_k, t)` converge in $`C^1`, locally uniformly,
to $`u` and to $`v`, where $`u` runs from an orbit $`x_-` of $`H_-` to $`x` and $`v` from $`x` to an
orbit $`x_+` of $`H_+`, and that the loops of $`w_k` have actions tending to $`A_{H_-}(x_-)` as
$`s \to -\infty` and to $`A_{H_+}(x_+)` as $`s \to \infty`.

There are then $`C`, $`\kappa > 0` and $`\rho \ge 0` such that for all large $`k` the distance in
$`C^1` of $`w_k` to the stationary cylinder over $`x` is at most $`C e^{-\kappa (R_k - |s|)}` on the
neck $`|s| \le R_k - \rho`, to that over $`x_-` at most $`C e^{\kappa (s + R_k)}` for
$`s \le -R_k - \rho`, and to that over $`x_+` at most $`C e^{-\kappa (s - R_k)}` for
$`s \ge R_k + \rho`, provided $`u` and $`v` converge exponentially in $`C^1` to their asymptotic
orbits ({name}`TauCeti.SymplecticForm`.
{forward (full := TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`).
Since $`\operatorname{deriv}(y, t) = X_{H_t}(y(t))` along an orbit $`y`, these are the neck and end
hypotheses hwx, hwm and hwp of the surjectivity of gluing for domain-dependent data.

* *Thin neck and negative end.* Both lie where $`w_k` solves the Floer equation of $`H_-`, and are
  thin there: for every $`\delta > 0` and every large $`T`, for all large $`k`, $`w_k` is
  $`\delta`-close to $`x` with energy at most $`\delta` on the neck
  $`[-(R_k - T), R_k - T] \times [0, 1]`, and $`\delta`-close to $`x_-` with energy at most
  $`\delta` on every window $`[a, -(R_k + T)] \times [0, 1]` (in
  {module}`TauCeti.Geometry.Symplectic.Floer.Pregluing.ThinNeck`, {name}`TauCeti.SymplecticForm`.
  {name (full := TauCeti.SymplecticForm.eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Iio)}`eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Iio`
  and {name}`TauCeti.SymplecticForm`.
  {name (full := TauCeti.SymplecticForm.eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd_of_Iio)}`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd_of_Iio`).
* *Thin positive end.* It lies where $`w_k` solves the Floer equation of $`H_+`; translated by
  $`R_k`, $`w_k` is a Floer half-cylinder of $`H_+` on $`(S_0, \infty) \times \mathbb{R}` whose
  loops converge to those of $`v`, so the end beyond $`v` is thin ({name}`TauCeti.SymplecticForm`.
  {name (full := TauCeti.SymplecticForm.eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd_of_Ioi)}`eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd_of_Ioi`).
* *Decay.* The bounds then come from the exponential decay of Floer necks of small energy on windows
  inside the two cylindrical regions, which holds for cylinders solving one Floer equation near the
  neck and the negative end and another near the positive end ({name}`TauCeti.SymplecticForm`.
  {name (full := TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen`).

Floer cylinders are the case $`H_- = H_+`, $`J_- = J_+`. The target is a symplectic vector space.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  capped pair of pants and the unit of the pair-of-pants product.
-/

public section

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

/-- *Cylinders converging to a Floer cylinder broken off the negative end of domain-dependent data
decay uniformly.* Let $`H_-`, $`H_+` be $`C^3` Hamiltonians of period one in time and $`J_-`, $`J_+`
families of almost complex structures of period one, $`C^2` on open sets
$`W_-, W_+ \supseteq \mathbb{R} \times K` and tamed by {lean}`ω` on a compact set {lean}`K`, such
that the suspensions of the Hamiltonian vector fields are globally Lipschitz and every one-periodic
orbit of $`H_-` or of $`H_+` in {lean}`K` is nondegenerate. Let {lean}`x` and $`x_-` be one-periodic
orbits of $`H_-` and $`x_+` one of $`H_+`, all in {lean}`K`. Let {lean}`u` and {lean}`v` be $`C^1`
maps such that, for some $`\kappa_0 > 0` and {lean}`C₀`, in $`C^1` and for $`t \in [0, 1]`,
{lean}`u` is within $`C_0 e^{-\kappa_0 s}` of the stationary cylinder over {lean}`x` as
$`s \to +\infty` and within $`C_0 e^{\kappa_0 s}` of that over $`x_-` as $`s \to -\infty`, and
{lean}`v` is within $`C_0 e^{\kappa_0 s}` of the stationary cylinder over {lean}`x` as
$`s \to -\infty` and within $`C_0 e^{-\kappa_0 s}` of that over $`x_+` as $`s \to +\infty`.

Let $`w_k` be $`C^3` cylinders with loops of period one, and $`R_k \to \infty`, such that $`w_k`
solves the Floer equation of $`H_-(t) dt` and $`J_-(t)` on $`(-\infty, R_k - S_0) \times \mathbb{R}`
and that of $`H_+(t) dt` and $`J_+(t)` on $`(R_k + S_0, \infty) \times \mathbb{R}`, with loops in
{lean}`K` there, such as a solution of domain-dependent data translated by $`-R_k` that are
cylindrical outside $`[-S_0, S_0] \times \mathbb{R}`. Suppose that for all large $`k` the loops of
$`w_k` have actions tending to $`A_{H_-}(x_-)` as $`s \to -\infty` and to $`A_{H_+}(x_+)` as
$`s \to \infty`, and that the translates $`w_k(s - R_k, t)` and $`w_k(s + R_k, t)` converge to
{lean}`u` and {lean}`v` in $`C^1`, locally uniformly.

Then there are $`C`, $`\kappa > 0` and $`\rho \ge 0` such that, for all large $`k` and
$`t \in [0, 1]`, the distance $`\|w_k(s, t) - y(t)\| + \|dw_k(s, t) - dt \otimes X_{H_t}(y(t))\|` to
the stationary cylinder over the orbit $`y` of $`H` is at most $`C e^{-\kappa (R_k - |s|)}` for
$`y = x`, $`H = H_-` and $`|s| \le R_k - \rho`, at most $`C e^{\kappa (s + R_k)}` for $`y = x_-`,
$`H = H_-` and $`s \le -R_k - \rho`, and at most $`C e^{-\kappa (s - R_k)}` for $`y = x_+`,
$`H = H_+` and $`s \ge R_k + \rho`. Since $`\operatorname{deriv}(y, t) = X_{H_t}(y(t))`, these are
the neck and end hypotheses of the surjectivity of gluing for domain-dependent data,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Pregluing.Surjectivity")}`TauCeti.SymplecticForm.exists_pos_forall_eventually_exists_rightInverse_ae_eq_jet_sub_preglue_comp_sub`;
for Floer cylinders, $`H_- = H_+`, they are the conclusion of
{name}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`, with its thinness
hypotheses derived from the convergence. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Hm Hp : ℝ → V → ℝ} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Wm Wp : Set (ℝ × V)}
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) (hWm : IsOpen Wm)
    (hJm : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jm p.1 p.2).toLinearMap.toContinuousLinearMap) Wm)
    (hJmper : Periodic Jm 1) (hKWm : univ ×ˢ K ⊆ Wm) (hJmt : ∀ t, ∀ y ∈ K, ω.Tames (Jm t y))
    {Lm : ℝ≥0} (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) (hWp : IsOpen Wp)
    (hJp : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (Jp p.1 p.2).toLinearMap.toContinuousLinearMap) Wp)
    (hJpper : Periodic Jp 1) (hKWp : univ ×ˢ K ⊆ Wp) (hJpt : ∀ t, ∀ y ∈ K, ω.Tames (Jp t y))
    {Lp : ℝ≥0} (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    (hK : IsCompact K) {x xm xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (Hm t) (x t)) t) (hxper : Periodic x 1)
    (hxK : ∀ t, x t ∈ K)
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxmper : Periodic xm 1) (hxmK : ∀ t, xm t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K)
    {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
          C₀ * Real.exp (-(κ₀ * s)))
    (hum : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - xm t‖ +
      ‖fderiv ℝ u (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
          C₀ * Real.exp (κ₀ * s))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
          C₀ * Real.exp (κ₀ * s))
    (hvxp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - xp t‖ +
      ‖fderiv ℝ v (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
          C₀ * Real.exp (-(κ₀ * s)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop) {S₀ : ℝ}
    (hw : ∀ k, ContDiff ℝ 3 (w k)) (hwper : ∀ k s, Periodic (fun t ↦ w k (s, t)) 1)
    (hwKm : ∀ k, ∀ s ∈ Iio (R k - S₀), ∀ t, w k (s, t) ∈ K)
    (hwKp : ∀ k, ∀ s ∈ Ioi (R k + S₀), ∀ t, w k (s, t) ∈ K)
    (hwFm : ∀ k, ∀ z ∈ Iio (R k - S₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jm z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hm z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hwFp : ∀ k, ∀ z ∈ Ioi (R k + S₀) ×ˢ Icc 0 1, IsComplexLinearMap
      (AlmostComplexStructure.product ℝ) (Jp z.2 (w k z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ Hp z.2) (w k) z : ℝ × ℝ →ₗ[ℝ] V))
    (hAwm : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction Hm (fun t ↦ w k (s, t))) atBot
      (𝓝 (ω.hamiltonianAction Hm xm)))
    (hAwp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction Hp (fun t ↦ w k (s, t))) atTop
      (𝓝 (ω.hamiltonianAction Hp xp)))
    (hwu : TendstoLocallyUniformly (fun k z ↦ w k (z - (R k, 0))) u l)
    (hdwu : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z - (R k, 0))) (fderiv ℝ u) l)
    (hwv : TendstoLocallyUniformly (fun k z ↦ w k (z + (R k, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k) (z + (R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - x t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (x t))‖ ≤
            C * Real.exp (-(κ * (R k - |s|)))) ∧
      (∀ᶠ k in l, ∀ s ≤ -R k - ρ, ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xm t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hm t) (xm t))‖ ≤
            C * Real.exp (κ * (s + R k))) ∧
      (∀ᶠ k in l, ∀ s, R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - xp t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (Hp t) (xp t))‖ ≤
            C * Real.exp (-(κ * (s - R k)))) := by
  -- The exponential convergence of `u` and `v` gives the convergence of their loops at `t = 0`
  -- and of their actions.
  obtain ⟨hux₀, hAux⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHm.continuous hu hx (Real.tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hux
  obtain ⟨hum₀, hAum⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHm.continuous hu hxm (Real.tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hum
  obtain ⟨-, hAvx⟩ := ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le
    hHm.continuous hv hx (Real.tendsto_const_mul_exp_mul_atBot C₀ hκ₀) hvx
  obtain ⟨hvxp₀, hAvxp⟩ :=
    ω.tendsto_and_tendsto_hamiltonianAction_of_norm_sub_add_norm_fderiv_sub_le hHp.continuous hv
      hxp (Real.tendsto_const_mul_exp_neg_mul_atTop C₀ hκ₀) hvxp
  -- The neck and the ends decay uniformly, the neck and the negative end in the region
  -- `s < R_k - S₀` of `H₋` and the positive end in the region `s > R_k + S₀` of `H₊`.
  have hHm2 : ContDiff ℝ 2 (uncurry Hm) := hHm.of_le (by norm_num)
  have hHp2 : ContDiff ℝ 2 (uncurry Hp) := hHp.of_le (by norm_num)
  refine exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck_of_isOpen hHm
    hHmper hWm hJm hJmper hKWm hJmt hHp hHpper hWp hJp hJpper hKWp hJpt hK hx
    (by simpa using hxper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLm hHm2 hx (hndm x hxper hx hxK))
    hxm (by simpa using hxmper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLm hHm2 hxm (hndm xm hxmper hxm hxmK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self hLp hHp2 hxp (hndp xp hxpper hxp hxpK))
    (Um := fun k ↦ Iio (R k - S₀)) (Up := fun k ↦ Ioi (R k + S₀)) (fun _ ↦ isOpen_Iio)
    (fun _ ↦ isOpen_Ioi) hw hwper hwKm hwKp hwFm hwFp (fun δ hδ ↦ ?_) (fun δ hδ ↦ ?_)
    (fun δ hδ ↦ ?_)
  -- The neck, the negative end and the positive end are thin, at heights `T > S₀` (and `T ≥ 0`
  -- on the negative end) for which their windows lie in these regions.
  · obtain ⟨T, hT, hTS⟩ :=
      ((eventually_eventually_norm_sub_le_and_integral_floerEnergyDensity_le_neck_of_Iio hHm
        hHmper hWm hJm hJmper hK hKWm hJmt hLm hndm hxper hx hxK hu hv hux₀ hAux hAvx hR hw
        hwper hwKm hwFm hwu hdwu hwv hdwv δ hδ).and (eventually_gt_atTop S₀)).exists
    exact ⟨T, hT.mono fun k hk ↦ ⟨fun r hr ↦ mem_Iio.2 (by linarith [hr.2]), hk⟩⟩
  · obtain ⟨T, hT, hT₀⟩ :=
      ((eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_negEnd_of_Iio
        hHm hHmper hWm hJm hJmper hK hKWm hJmt hLm hndm hxmper hxm hxmK hu hum₀ hAum hR hw hwper
        hwKm hwFm hAwm hwu hdwu δ hδ).and (eventually_ge_atTop 0)).exists
    refine ⟨T, ?_⟩
    filter_upwards [hT, hR.eventually_gt_atTop (max S₀ 0)] with k hk hRk a
    exact ⟨fun r hr ↦ mem_Iio.2 (by linarith [hr.2, le_max_left S₀ 0, le_max_right S₀ 0]), hk a⟩
  · obtain ⟨T, hT, hTS⟩ :=
      ((eventually_eventually_forall_norm_sub_le_and_integral_floerEnergyDensity_le_posEnd_of_Ioi
        hHp hHpper hWp hJp hJpper hK hKWp hJpt hLp hndp hxpper hxp hxpK hv hvxp₀ hAvxp hw hwper
        hwKp hwFp hAwp hwv hdwv δ hδ).and (eventually_gt_atTop S₀)).exists
    exact ⟨T, hT.mono fun k hk b ↦ ⟨fun r hr ↦ mem_Ioi.2 (by linarith [hr.1]), hk b⟩⟩

end TauCeti.SymplecticForm
