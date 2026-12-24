/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori

set_option doc.verso true

/-!
# Uniform neck and end bounds near a broken PSS plane

Let $`u` be a PSS plane on $`\mathbb{C}`, in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`, and let $`v` be a Floer cylinder breaking off its
end at a nondegenerate orbit $`x`, with far orbit $`x_+`. The end is read in the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))` of the positive plane
({name}`TauCeti.Floer.PSSPlane.cylindricalEndLift`), which serves both planes. The pre-glued planes
$`w_R = \operatorname{preglueEnd}(x, u, v, R)` ({name}`TauCeti.Floer.PSSPlane.preglueEnd`) are $`u`
up to the height $`R - 1` of the end and the translate $`v(s - 2R, t)` beyond $`R + 1`. To apply the
gluing theorem to a sequence of maps $`w_k` on the plane converging to the broken plane $`(u, v)`,
one needs gluing parameters $`R_k` for which the differences $`w_k - w_{R_k}` are small, and for
that, uniform exponential bounds on the neck and on the end of $`w_k`. This file proves these
bounds, for $`C^3` maps on the plane whose readings $`w_k \circ \varphi` solve the Floer equation
$`\partial_s w + J_t(w) (\partial_t w - X_{H_t}(w)) = 0` beyond a height $`R_1`, with values there
in a compact set $`K` on which the structures are tame, in a symplectic inner product space
$`(V, \omega)`. For the positive plane of a Hamiltonian $`H` the datum of the end is $`H(t)\, dt`;
for the negative plane it is $`-H(-t)\, dt` ({name}`TauCeti.Floer.PSSPlane.perturbation_negative`).
A PSS plane whose perturbation is $`H(t)\, dt` on its end solves it there by
{name}`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift`.

The hypotheses say that the neck and the end are thin: for every $`\delta > 0` and every large $`T`,
for all large $`k`, the reading $`w_k \circ \varphi` is $`\delta`-close to an orbit and has energy
at most $`\delta` on the neck $`[T, 2 R_k - T] \times [0, 1]`, near $`x`, and on every window
$`[2 R_k + T, b] \times [0, 1]` beyond the neck, near $`x_+`. Then, with constants $`C`,
$`\kappa > 0` and $`\rho \ge 0` independent of $`k`, for all large $`k` the distance
$`\|w_k(\varphi(s, t)) - y(t)\| + \|d(w_k \circ \varphi)(s, t) - dt \otimes X_{H_t}(y(t))\|` to the
stationary cylinder over the orbit $`y` is at most $`C e^{-\kappa (R_k - |s - R_k|)}` for $`y = x`
on the neck $`|s - R_k| \le R_k - \rho`, and at most $`C e^{-\kappa (s - 2 R_k)}` for $`y = x_+` and
$`s \ge 2 R_k + \rho` (in the namespace {name}`TauCeti.Floer.PSSPlane`,
{forward}`TauCeti.Floer.PSSPlane.exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`).
These are the bounds along a cylindrical end of
{module}`TauCeti.Geometry.Symplectic.Floer.Pregluing.EndChart.APriori`, for the readings in
$`\varphi`, which are $`C^3` and of period one in $`t`. They are the PSS-plane counterparts of the
neck bounds of a broken pair of pants, in the namespace {name}`TauCeti.SymplecticForm`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.APriori")}`TauCeti.SymplecticForm.exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`.

The same bounds hold for planes given by the equation on the plane itself (in the namespace
{name}`TauCeti.SymplecticForm`,
{forward}`TauCeti.Floer.PSSPlane.exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck`).
Let $`\mathfrak{K}` be a perturbation of the positive plane that is the cylindrical datum
$`H(t)\, dt` on the part $`s \ge T_0` of the end, such as the PSS perturbation
{name}`TauCeti.Floer.PSSPlane.perturbation`, and let the planes $`w_k` be $`C^3` and solve the Floer
equation $`(dw - X_{\mathfrak{K}})^{0,1} = 0` only on a part $`\|z\| > r` of the end, with values in
$`K` there, for the cylindrical structures $`J_t(w)` with $`t` the angular coordinate of $`z`.
Beyond a height $`a \ge T_0`, the readings $`w_k \circ \varphi` then solve the Floer equation of
$`(J, H)`
({name}`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift`),
so the bounds are again those along a cylindrical end.

That the neck and the end of a sequence of planes converging to a broken PSS plane are thin is
proved in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.ThinNeck`, by the
energy accounting and the isolation of the orbits along the sequence.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the a priori estimates behind the gluing
  theorem.
-/

public section

open Filter Set Function MeasureTheory Real
open TauCeti.Complex (realChart realChart_apply contDiff_realChart)

namespace TauCeti.Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V}

open SymplecticForm in
/-- *Uniform bounds on the neck and beyond it near a broken PSS plane.* Let {lean}`H` be a $`C^3`
Hamiltonian of period one in time and $`J_t(y)` a family of almost complex structures of period one,
$`C^2` on an open set $`W \supseteq \mathbb{R} \times K` and tamed by {lean}`ω` on a compact set
{lean}`K`, and let {lean}`x` and $`x_+` be orbits of {lean}`H` with $`x(1) = x(0)` and
$`x_+(1) = x_+(0)` whose linearized return maps have no fixed vector, as in
{name}`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let $`w_k` be $`C^3` maps on the plane whose readings $`w_k \circ \varphi` in the end lift
$`\varphi` of the positive plane take values in {lean}`K` and solve the Floer equation of $`(J, H)`
beyond the height {lean}`R₁`, and let $`R_k \ge 0` be gluing parameters, such that for every
$`\delta > 0` and every large $`T`, for all large $`k`:

* on the neck $`[T, 2 R_k - T] \times [0, 1]`, the reading is $`\delta`-close to {lean}`x` and has
  energy at most $`\delta`;
* on every window $`[2 R_k + T, b] \times [0, 1]` beyond the neck, the reading is $`\delta`-close to
  $`x_+` and has energy at most $`\delta`.

Then there are $`C`, $`\kappa > 0` and $`\rho \ge 0` such that, for all large $`k` and
$`t \in [0, 1]`, the distance
$`\|w_k(\varphi(s, t)) - y(t)\| + \|d(w_k \circ \varphi)(s, t) - dt \otimes X_{H_t}(y(t))\|` to the
stationary cylinder over the orbit $`y` is at most $`C e^{-\kappa (R_k - |s - R_k|)}` for $`y = x`
and $`|s - R_k| \le R_k - \rho`, and at most $`C e^{-\kappa (s - 2 R_k)}` for $`y = x_+` and
$`s \ge 2 R_k + \rho`. -/
theorem exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck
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
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k) (hw : ∀ k, ContDiff ℝ 3 (w k))
    {R₁ : ℝ} (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      (w k ∘ realChart positive.cylindricalEndLift) ζ ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ζ.2 ((w k ∘ realChart positive.cylindricalEndLift) ζ))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (w k ∘ realChart positive.cylindricalEndLift) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun z ↦ H z.2) (w k ∘ realChart positive.cylindricalEndLift) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun z ↦ H z.2) (w k ∘ realChart positive.cylindricalEndLift) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) :=
  -- The readings in the end lift are `C³` on the whole cylinder and of period one in `t`.
  exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck
    hH hHper hW hJ hJper hK hKW hJt hx hx1 hnd hxp hxp1 hndp hR
    (fun k ↦ ((hw k).comp (contDiff_realChart positive.contDiff_cylindricalEndLift)).contDiffOn)
    (fun k s _ t ↦ by simp only [comp_apply, realChart_positive_add_one])
    (fun k ζ hζ ↦ hwK k ζ hζ.le) (fun k ζ hζ ↦ hwF k ζ hζ.le) hneck hendp

end TauCeti.Floer.PSSPlane

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {W : Set (ℝ × V)} {K : Set V} {𝔎 : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ r : ℝ}

/-- *Uniform bounds on the neck and the end near a broken PSS plane.* Let {lean}`H` be a $`C^3`
Hamiltonian of period one in time and $`J_t(y)` a family of almost complex structures of period one,
$`C^2` on an open set $`W \supseteq \mathbb{R} \times K` and tamed by {lean}`ω` on a compact set
{lean}`K`, and let {lean}`x` and $`x_+` be orbits of {lean}`H` with $`x(1) = x(0)` and
$`x_+(1) = x_+(0)` whose linearized return maps have no fixed vector, as in
{name}`TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`.
Let {lean}`𝔎` be a perturbation of the positive plane that is $`H(t)\, dt` on the part $`s \ge T_0`
of the end, and let $`w_k` be $`C^3` maps on a part $`\|z\| > r` of the end of the plane, with
values in {lean}`K`, solving the Floer equation $`(dw - X_{\mathfrak{K}})^{0,1} = 0` there for the
structures $`J_t(w)`, where $`t` is the angular coordinate of $`z`. Let $`R_k \ge 0` be gluing
parameters such that for every $`\delta > 0` and every large $`T`, for all large $`k`, the reading
$`w_k \circ \varphi` in the end lift $`\varphi` of the positive plane is $`\delta`-close to
{lean}`x` and has energy at most $`\delta` on the neck $`[T, 2 R_k - T] \times [0, 1]`, and is
$`\delta`-close to $`x_+` and has energy at most $`\delta` on every window
$`[2 R_k + T, b] \times [0, 1]` beyond it.

Then there are $`C`, $`\kappa > 0` and $`\rho \ge 0` such that, for all large $`k` and
$`t \in [0, 1]`, the distance
$`\|w_k(\varphi(s, t)) - y(t)\| + \|d(w_k \circ \varphi)(s, t) - dt \otimes X_{H_t}(y(t))\|` to the
stationary cylinder over the orbit $`y` is at most $`C e^{-\kappa (R_k - |s - R_k|)}` for $`y = x`
and $`|s - R_k| \le R_k - \rho`, and at most $`C e^{-\kappa (s - 2 R_k)}` for $`y = x_+` and
$`s \ge 2 R_k + \rho`. -/
theorem exists_pos_eventually_norm_comp_realChart_sub_add_norm_fderiv_sub_smulRight_le_of_neck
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
    (hKH : ∀ w y, w ≠ 0 → T₀ ≤ positive.endSign * (positive.endCoord w).re →
      𝔎 w y = H (positive.endCoord w).im y • positive.endAngularForm w)
    {w : ι → ℝ × ℝ → V}
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) {z | r < ‖Complex.equivRealProdCLM.symm z‖})
    (hwK : ∀ k z, r < ‖Complex.equivRealProdCLM.symm z‖ → w k z ∈ K)
    (hwF : ∀ k z, r < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (positive.endCoord (Complex.equivRealProdCLM.symm z)).im (w k z))
        (ω.perturbedFDeriv (fun z y ↦ 𝔎 (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ 𝔎 (Complex.equivRealProdCLM.symm z) y Complex.I) (w k) z :
          ℝ × ℝ →ₗ[ℝ] V))
    {R : ι → ℝ} (hR : ∀ᶠ k in l, 0 ≤ R k)
    (hneck : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l,
      (∀ z ∈ Icc T (2 * R k - T) ×ˢ Icc 0 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) z - x z.2‖ ≤ δ) ∧
      ∫ z in Icc T (2 * R k - T) ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (w k ∘ realChart positive.cylindricalEndLift) z ≤ δ)
    (hendp : ∀ δ > 0, ∀ᶠ T in atTop, ∀ᶠ k in l, ∀ b,
      (∀ z ∈ Icc (2 * R k + T) b ×ˢ Icc 0 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) z - xp z.2‖ ≤ δ) ∧
      ∫ z in Icc (2 * R k + T) b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun z ↦ H z.2)
        (w k ∘ realChart positive.cylindricalEndLift) z ≤ δ) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ +
          ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
              C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ realChart positive.cylindricalEndLift) (s, t) - xp t‖ +
          ‖fderiv ℝ (w k ∘ realChart positive.cylindricalEndLift) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (xp t))‖ ≤
              C * exp (-(κ * (s - 2 * R k)))) := by
  -- Beyond a height `a ≥ T₀` the datum is cylindrical and the end lies where the `w_k` are
  -- defined.
  obtain ⟨a, haT, hsub⟩ := exists_le_exp_lt_norm_subset T₀ r
  have hmem {ζ : ℝ × ℝ} (hζ : a < ζ.1) :
      r < ‖Complex.equivRealProdCLM.symm (realChart positive.cylindricalEndLift ζ)‖ :=
    hsub (exp_lt_norm_realChart_positive hζ)
  have hopen : IsOpen {z : ℝ × ℝ | r < ‖Complex.equivRealProdCLM.symm z‖} :=
    isOpen_lt continuous_const (by fun_prop)
  -- There the structure `J` at the angular coordinate of `φ(s, t)` is `J_t`.
  have hJφ (k : ι) (ζ : ℝ × ℝ) :
      J (positive.endCoord (Complex.equivRealProdCLM.symm
          (realChart positive.cylindricalEndLift ζ))).im
        (w k (realChart positive.cylindricalEndLift ζ)) =
      J ζ.2 ((w k ∘ realChart positive.cylindricalEndLift) ζ) := by
    simp only [comp_apply, realChart_apply, ContinuousLinearEquiv.symm_apply_apply,
      apply_im_endCoord_cylindricalEndLift hJper]
    simp
  exact exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_of_halfCylinder_neck hH
    hHper hW hJ hJper hK hKW hJt hx hx1 hnd hxp hxp1 hndp hR (R₁ := a)
    (w := fun k ↦ w k ∘ realChart positive.cylindricalEndLift)
    (fun k ↦ ((hw k).comp (contDiff_realChart positive.contDiff_cylindricalEndLift).contDiffOn
      fun _ hζ ↦ hmem hζ))
    (fun k s _ ↦ periodic_comp_realChart_cylindricalEndLift _ (w k) s)
    (fun k ζ hζ ↦ hwK k _ (hmem hζ))
    (fun k ζ hζ ↦ hJφ k ζ ▸ isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift
      hKH hHper (by simpa using haT.trans hζ.le)
      ((((hw k).differentiableOn (by norm_num)).differentiableAt
        (hopen.mem_nhds (hmem hζ))))
      ((hH.differentiable (by norm_num)).comp
        ((differentiable_const _).prodMk differentiable_id) _)
      (hwF k _ (hmem hζ)))
    hneck hendp

end TauCeti.SymplecticForm
