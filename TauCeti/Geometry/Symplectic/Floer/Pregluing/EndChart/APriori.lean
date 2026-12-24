/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform neck and end bounds along a cylindrical end

Let $`w_k` be maps on $`\mathbb{R} \times \mathbb{R}` which, beyond a height $`R_1`, take values in
a compact set $`K` and solve the Floer equation
$`\partial_s w + J_t(w) (\partial_t w - X_{H_t}(w)) = 0` of a cylindrical datum $`H_t dt` with
structures $`J_t` tamed on $`K`, in a symplectic inner product space $`(V, \omega)`. These are the
readings of maps on a punctured surface in a cylindrical end chart, such as the positive end charts
of the pair of pants
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive")}`TauCeti.Floer.positiveEndChart`)
or the end lift of a PSS plane
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Basic")}`TauCeti.Floer.PSSPlane.cylindricalEndLift`),
in which the end is the half-cylinder beyond $`R_1`. The gluing theorem at such an end describes the
solutions near the pre-glued maps, which are the original map up to the height $`R - 1` and a
translate $`v(s - 2R, t)` of a Floer cylinder $`v` beyond $`R + 1`. To apply it to a sequence $`w_k`
converging to a broken configuration, one needs gluing parameters $`R_k` for which the differences
from the pre-glued maps are small, and for that, uniform exponential bounds on the neck and on the
end of $`w_k`.

The hypotheses say that the neck and the end are thin: for every $`\delta > 0` and every large $`T`,
for all large $`k`, $`w_k` is $`\delta`-close to an orbit and has energy at most $`\delta`

* on the neck $`[T, 2 R_k - T] \times [0, 1]`, near an orbit $`x`;
* on every window $`[c_k + T, b] \times [0, 1]` beyond an offset $`c_k \ge 0`, near an orbit $`y`;
  the end of a map that does not break has $`c_k = 0`, and the end beyond the neck has
  $`c_k = 2 R_k`.

Then, with constants $`C`, $`\kappa > 0` and $`\rho \ge 0` independent of $`k`, for all large $`k`
the distance $`\|w_k(s, t) - y(t)\| + \|dw_k(s, t) - dt \otimes X_{H_t}(y(t))\|` to the stationary
cylinder over the orbit $`y` is at most

* $`C e^{-\kappa (s - c_k)}` for $`s \ge c_k + \rho` (in the namespace
  {name}`TauCeti.SymplecticForm`,
  {forward (full := TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`);
* $`C e^{-\kappa (R_k - |s - R_k|)}` for $`y = x` on the neck $`|s - R_k| \le R_k - \rho`, together
  with $`C e^{-\kappa (s - 2 R_k)}` beyond the neck (in the same namespace,
  {forward (full := TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck)}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck`).

Both are the exponential decay of Floer necks of small energy
({name}`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`)
on the windows $`[T, 2 R_k - T]` and $`[c_k + T, 2 s - c_k - T]`, the latter centred at the point
$`s` where the bound is read. They are the half-cylinder counterparts of the neck and end bounds for
Floer cylinders near a broken trajectory,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori")}`TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_neck`,
in which the maps are Floer cylinders on the whole of $`\mathbb{R} \times \mathbb{R}`. Their
readings in end charts are the neck bounds of the pair of pants, in the namespace
{name}`TauCeti.SymplecticForm`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.APriori")}`TauCeti.SymplecticForm.exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`,
of
the output end of the pair of pants recentred at $`c`, in the same namespace,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.APriori")}`TauCeti.SymplecticForm.exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_neck`,
and of the PSS plane, in the namespace
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Basic")}`TauCeti.Floer.PSSPlane`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.APriori")}`TauCeti.Floer.PSSPlane.exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.

The neck bounds of an end that breaks and the bounds on a set of ends that do not break hold with
one choice of the constants
({name (scope := "TauCeti.Analysis.SpecialFunctions.Exp.Bounds")}`TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`).

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on the surjectivity of the gluing map.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function MeasureTheory Real

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

/-- The decay of Floer necks of small energy near an orbit {lean}`y`
({name}`exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`) for maps $`w_k`
which solve the Floer equation of $`(J, H)` beyond the height {lean}`R₁`, on every window $`[a, b]`
beyond {lean}`R₁`. The bound is stated at every rate $`\kappa' \le \kappa` and every distance
$`0 \le d \le \min (s - a) (b - s)`, with a nonnegative constant. -/
private theorem exists_pos_forall_norm_sub_add_le_mul_exp_of_halfCylinder {ι : Type*}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    {w : ι → ℝ × ℝ → V} {R₁ : ℝ} (hw : ∀ k, ContDiffOn ℝ 3 (w k) {ζ : ℝ × ℝ | R₁ < ζ.1})
    (hwper : ∀ k s, R₁ < s → Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → w k ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (w k ζ)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) ζ : ℝ × ℝ →ₗ[ℝ] V)) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C ≥ 0, ∀ k a b, R₁ < a →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖w k z - y z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ κ' ≤ κ, ∀ d, 0 ≤ d → d ≤ min (s - a) (b - s) →
        ∀ t ∈ Icc (0 : ℝ) 1, ‖w k (s, t) - y t‖ +
          ‖fderiv ℝ (w k) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
              C * exp (-(κ' * d)) := by
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hdec⟩ :=
    exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min hH hHper hW hJ hJper
      hK hKW hJt hy hy1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, max C 0, le_max_right _ _,
    fun k a b ha hclose hE s hs κ' hκ' d hd₀ hd t ht ↦ ?_⟩
  refine (hdec (isOpen_lt continuous_const continuous_fst) (hw k)
    (fun ζ hζ ↦ ha.trans_le hζ.1.1) (fun σ hσ ↦ hwper k σ (ha.trans_le hσ.1))
    (fun σ hσ τ ↦ hwK k (σ, τ) (ha.trans_le hσ.1))
    (fun z hz ↦ hwF k z (ha.trans_le hz.1.1)) hclose hE s hs t ht).trans ?_
  exact mul_le_mul (le_max_left _ _)
    (exp_le_exp.2 (neg_le_neg (mul_le_mul hκ' hd hd₀ hκ.le))) (exp_pos _).le (le_max_right _ _)

/-- *Uniform bounds along an end.* Let {lean}`H` be a $`C^3` Hamiltonian of period one in time and
$`J_t(y)` a family of almost complex structures of period one, $`C^2` on an open set
$`W \supseteq \mathbb{R} \times K` and tamed by {lean}`ω` on a compact set {lean}`K`, and let
{lean}`y` be an orbit of {lean}`H` with $`y(1) = y(0)` whose linearized return map has no fixed
vector, as in
{name}`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let $`w_k` be maps, $`C^3` beyond the height {lean}`R₁`, with loops of period one there in
{lean}`K`, which solve the Floer equation of $`(J, H)` beyond {lean}`R₁`. Let $`c_k` be offsets with
$`c_k \ge 0` for all large $`k`, and suppose that for every $`\delta > 0` and every large $`T`, for
all large $`k`, on every window $`[c_k + T, b] \times [0, 1]` the map $`w_k` is $`\delta`-close to
{lean}`y` and has energy at most $`\delta`. Then there are $`C`, $`\kappa > 0` and $`\rho \ge 0`
such that, for all large $`k`, $`s \ge c_k + \rho` and $`t \in [0, 1]`, the distance
$`\|w_k(s, t) - y(t)\| + \|dw_k(s, t) - dt \otimes X_{H_t}(y(t))\|` to the stationary cylinder over
{lean}`y` is at most $`C e^{-\kappa (s - c_k)}`. The offset $`c_k = 0` bounds an end that does not
break, and $`c_k = 2 R_k` the end beyond the neck where a map breaks. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end
    {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (hy1 : y 1 = y 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (y t)) 1 v = v →
      v = 0)
    {w : ι → ℝ × ℝ → V} {c : ι → ℝ} (hc : ∀ᶠ k in l, 0 ≤ c k)
    {R₁ : ℝ} (hw : ∀ k, ContDiffOn ℝ 3 (w k) {ζ : ℝ × ℝ | R₁ < ζ.1})
    (hwper : ∀ k s, R₁ < s → Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → w k ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (w k ζ)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hend : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (c k + T) b ×ˢ Icc 0 1, ‖w k z - y z.2‖ ≤ δ) ∧
      ∫ z in Icc (c k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0, ∀ᶠ k in l, ∀ s, c k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖w k (s, t) - y t‖ +
        ‖fderiv ℝ (w k) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (y t))‖ ≤
            C * exp (-(κ * (s - c k))) := by
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, -, hdec⟩ :=
    exists_pos_forall_norm_sub_add_le_mul_exp_of_halfCylinder hH hHper hW hJ hJper hK hKW hJt hy
      hy1 hnd hw hwper hwK hwF
  obtain ⟨T, hT, hTR⟩ := ((hend δ hδ).and (eventually_gt_atTop (max R₁ 0))).exists
  have hR₁ := le_max_left R₁ 0
  have h₀ := le_max_right R₁ 0
  refine ⟨C * exp (κ * T), κ, hκ, T + ρ, by linarith, ?_⟩
  -- On the window `[c_k + T, 2 s - c_k - T]` centred at `s`, at distance `s - c_k - T` from its
  -- ends.
  filter_upwards [hT, hc] with k hk hck s hs t ht
  have h := hdec k _ _ (by linarith) (hk (2 * s - (c k + T))).1 (hk _).2 s
    ⟨by linarith, by linarith⟩ κ le_rfl (s - c k - T) (by linarith)
    (le_min (by linarith) (by linarith)) t ht
  rwa [exp_neg_mul_sub, ← mul_assoc] at h

/-- *Uniform bounds on a neck along an end and beyond it.* Let {lean}`H`, {lean}`J`, {lean}`K` be as
in {name}`exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end`, and
let {lean}`x` and $`x_+` be orbits of {lean}`H` with $`x(1) = x(0)` and $`x_+(1) = x_+(0)` whose
linearized return maps have no fixed vector. Let $`w_k` be maps, $`C^3` beyond the height
{lean}`R₁`, with loops of period one there in {lean}`K`, which solve the Floer equation of $`(J, H)`
beyond {lean}`R₁`, and let $`R_k \ge 0` be gluing parameters, such that for every $`\delta > 0` and
every large $`T`, for all large $`k`:

* on the neck $`[T, 2 R_k - T] \times [0, 1]`, $`w_k` is $`\delta`-close to {lean}`x` and has energy
  at most $`\delta`;
* on every window $`[2 R_k + T, b] \times [0, 1]` beyond the neck, $`w_k` is $`\delta`-close to
  $`x_+` and has energy at most $`\delta`.

Then there are $`C`, $`\kappa > 0` and $`\rho \ge 0` such that, for all large $`k` and
$`t \in [0, 1]`, the distance $`\|w_k(s, t) - y(t)\| + \|dw_k(s, t) - dt \otimes X_{H_t}(y(t))\|` to
the stationary cylinder over the orbit $`y` is at most $`C e^{-\kappa (R_k - |s - R_k|)}` for
$`y = x` and $`|s - R_k| \le R_k - \rho`, and at most $`C e^{-\kappa (s - 2 R_k)}` for $`y = x_+`
and $`s \ge 2 R_k + \rho`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck
    {ι : Type*} {l : Filter ι}
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : Periodic J 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y)) {x xp : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) 1 v = v →
      v = 0)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H t) (xp t)) t) (hxp1 : xp 1 = xp 0)
    (hndp : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (xp t)) 1 v = v → v = 0)
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    {R₁ : ℝ} (hw : ∀ k, ContDiffOn ℝ 3 (w k) {ζ : ℝ × ℝ | R₁ < ζ.1})
    (hwper : ∀ k s, R₁ < s → Periodic (fun t ↦ w k (s, t)) 1)
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → w k ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 (w k ζ)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1, ‖w k z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1, ‖w k z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2) (w k) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (s, t) - x t‖ +
          ‖fderiv ℝ (w k) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (s, t) - xp t‖ +
          ‖fderiv ℝ (w k) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) := by
  -- The decay of necks of small energy near `x` on windows of the end, and the bound beyond the
  -- neck from the end bound with offset `2 R_k`.
  obtain ⟨δx, hδx, ρx, hρx, κx, hκx, Cx, -, hdx⟩ :=
    exists_pos_forall_norm_sub_add_le_mul_exp_of_halfCylinder hH hHper hW hJ hJper hK hKW hJt hx
      hx1 hnd hw hwper hwK hwF
  obtain ⟨Cp, κp, hκp, ρp, hρp, hfar⟩ :=
    exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_end
      hH hHper hW hJ hJper hK hKW hJt hxp hxp1 hndp (hR.mono fun k hk ↦ by linarith) hw hwper
      hwK hwF hendp
  obtain ⟨Tx, hTx, hTxR⟩ := ((hneck δx hδx).and (eventually_gt_atTop (max R₁ 0))).exists
  have hR₁ := le_max_left R₁ 0
  have h₀ := le_max_right R₁ 0
  set κ := min κx κp
  set C := max (Cx * exp (κ * Tx)) (max Cp 0)
  refine ⟨C, κ, lt_min hκx hκp, max (Tx + ρx) ρp, le_max_of_le_left (by linarith), ?_, ?_⟩
  · -- On the neck, the window `[T, 2 R_k - T]`, at distance `R_k - |s - R_k| - T` from `s`.
    filter_upwards [hTx] with k ⟨hclose, hE⟩ s hs t ht
    have hρ := le_max_left (Tx + ρx) ρp
    have habs₁ := neg_abs_le (s - R k)
    have habs₂ := le_abs_self (s - R k)
    have h := hdx k _ _ (by linarith) hclose hE s ⟨by linarith, by linarith⟩ κ (min_le_left _ _)
      (R k - |s - R k| - Tx) (by linarith) (le_min (by linarith) (by linarith)) t ht
    rw [exp_neg_mul_sub, ← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · -- Beyond the neck, at the smaller rate and the larger constant.
    filter_upwards [hfar] with k hk s hs t ht
    have hρ := le_max_right (Tx + ρx) ρp
    exact (hk s (by linarith) t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      (min_le_right _ _) (by linarith))

end TauCeti.SymplecticForm
