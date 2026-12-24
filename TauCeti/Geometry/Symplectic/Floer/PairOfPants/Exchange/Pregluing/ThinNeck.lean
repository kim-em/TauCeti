/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.APriori
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.ThinNeck
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import scripts.DocRoles

set_option doc.verso true

/-!
# Thin necks near a pair of pants broken at its recentred output end

Along the input-exchange family of the pair-of-pants product, and on the capped surface
$`\mathbb{C} \setminus \{1\}` of the left unit, a Floer cylinder breaks off at the output end of the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` recentred at $`c`, $`|c| \le 1`, read in the
chart $`\psi_c(\zeta) = \varphi'_{\infty}(\zeta) + (c, 0)`, in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`. Let maps $`w_k`, $`C^3` on $`S`, converge to a
configuration broken there: $`w_k \to u` in $`C^1`, locally uniformly on $`S`, and the translates
$`w_k(\psi_c(s + 2R_k, t))`, for gluing parameters $`R_k \to \infty`, converge to a Floer cylinder
$`v` from $`x` to $`x_+` in $`C^1`, locally uniformly. Suppose that the readings $`w_k \circ \psi_c`
and $`w_k \circ \varphi'_r`, for the ends $`r` of a set $`E` that do not break, solve the Floer
equations of the end data beyond a height $`R_1` with values in a compact set $`K` on which every
one-periodic orbit of the end Hamiltonians is nondegenerate, and that no energy is lost at these
ends: the actions of the loops converge to those of the asymptotic orbits.

This file proves that one choice of constants $`C`, $`\kappa > 0` and $`\rho \ge 0` then gives, for
all large $`k`, the bounds $`C e^{-\kappa (R_k - |s - R_k|)}` on the neck of the recentred output
end, $`C e^{-\kappa (s - 2 R_k)}` beyond it, and $`C e^{-\kappa s}` on the ends of $`E` (in the
namespace {name}`TauCeti.SymplecticForm`,
{forward (full := TauCeti.SymplecticForm.exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto)}`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto`).
These are the conclusions of
{name (full := TauCeti.SymplecticForm.exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_thin)}`exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_thin`,
with its hypotheses on the necks and ends derived from the convergence rather than assumed, as for
the pair of pants in
{name (full := TauCeti.SymplecticForm.exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto)}`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`.
For the input-exchange family $`E` consists of the two input ends; on the capped surface, whose end
at $`0` is filled in, $`E = \{1\}`.

The neck and the end beyond it of the recentred output end are thin by
{name (full := TauCeti.SymplecticForm.eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end)}`eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end`
for the chart $`\psi_c`, which maps the half-plane $`s > 0` into $`S` when $`|c| \le 1`
({name}`TauCeti.Floer.positiveEndChart_inf_add_mem_thricePuncturedSphereReal`), and the ends of $`E`
by
{name (full := TauCeti.SymplecticForm.eventually_eventually_forall_norm_comp_positiveEndChart_sub_le_and_integral_le)}`eventually_eventually_forall_norm_comp_positiveEndChart_sub_le_and_integral_le`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the behaviour of necks under breaking and on the
  surjectivity of the gluing map.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants.
-/

public section

open Filter Set Function Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {W : Set (ℝ × V)} {K : Set V}

/-- *Uniform neck and end bounds near a pair of pants broken at its recentred output end.* Let
$`H_r`, $`J_r`, {lean}`K` be as in
{name}`exists_pos_eventually_norm_comp_positiveEndChart_sub_add_norm_fderiv_sub_smulRight_le_of_tendsto`
for $`r = \infty` and for every end $`r` of a set {lean}`E` of ends of
$`S = \mathbb{C} \setminus \{0, 1\}`, and let $`|c| \le 1`. Read the output end recentred at
{lean}`c` in the chart $`\psi_c(\zeta) = \varphi'_{\infty}(\zeta) + (c, 0)`. Let {lean}`x`, $`x_+`
be one-periodic orbits of $`H_{\infty}` in {lean}`K` and $`y_r` one of $`H_r` in {lean}`K` for every
$`r \in E`. Let {lean}`u` be a $`C^1` map on $`S` whose readings in $`\psi_c` and in the
$`\varphi'_r`, $`r \in E`, converge to {lean}`x` and to the $`y_r` at $`t = 0` and in action, and
{lean}`v` a $`C^1` map whose loops have actions tending to $`A_H(x)` as $`s \to -\infty` and to
$`A_H(x_+)` as $`s \to \infty`, with $`v(s, 0) \to x_+(0)`. Let $`w_k` be maps $`C^3` on $`S` whose
readings in $`\psi_c` and in the $`\varphi'_r`, $`r \in E`, lie in {lean}`K` beyond the height
{lean}`R₁` and solve the Floer equations of the end data there, with actions tending to $`A_H(x_+)`
along the recentred output end and to $`A_H(y_r)` along every $`r \in E`, and $`R_k \to \infty`,
such that $`w_k \to u` in $`C^1` locally uniformly on $`S` and the translates
$`w_k(\psi_c(s + 2R_k, t))` converge to {lean}`v` in $`C^1` locally uniformly.

Then one choice of $`C`, $`\kappa > 0` and $`\rho \ge 0` gives, for all large $`k` and
$`t \in [0, 1]`, the bounds $`C e^{-\kappa (R_k - |s - R_k|)}` to the stationary cylinder over
{lean}`x` on the neck $`|s - R_k| \le R_k - \rho` of the recentred output end,
$`C e^{-\kappa (s - 2 R_k)}` to that over $`x_+` for $`s \ge 2 R_k + \rho` on that end, and
$`C e^{-\kappa s}` to that over $`y_r` for $`s \ge \rho` on every end $`r \in E`.

Nothing is assumed on the ends outside {lean}`E`. For members of the input-exchange family {lean}`E`
consists of the two input ends; for maps on the capped surface $`\mathbb{C} \setminus \{1\}`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Domain")}`TauCeti.Floer.cappedDomain`),
whose end at $`0` is filled in, $`E = \{1\}`. -/
theorem exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_le_of_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {H : Puncture → ℝ → V → ℝ}
    {J : Puncture → ℝ → V → AlmostComplexStructure V} {E : Set Puncture}
    (hH : ∀ r ∈ insert inf E, ContDiff ℝ 3 (uncurry (H r)))
    (hHper : ∀ r ∈ insert inf E, Periodic (H r) 1) (hW : IsOpen W)
    (hJ : ∀ r ∈ insert inf E, ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (J r p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJper : ∀ r ∈ insert inf E, Periodic (J r) 1) (hK : IsCompact K) (hKW : univ ×ˢ K ⊆ W)
    (hJt : ∀ r ∈ insert inf E, ∀ t, ∀ y ∈ K, ω.Tames (J r t y)) {L : Puncture → ℝ≥0}
    (hL : ∀ r ∈ insert inf E, LipschitzWith (L r) (ω.timeDependentHamiltonianSuspension (H r)))
    (hnd : ∀ r (hr : r ∈ insert inf E), ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H r t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow (H r) (hL r hr) 0 1) (y 0))
    {x xp : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H inf t) (x t)) t)
    (hxper : Periodic x 1) (hxK : ∀ t, x t ∈ K)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (H inf t) (xp t)) t)
    (hxpper : Periodic xp 1) (hxpK : ∀ t, xp t ∈ K) {y : Puncture → ℝ → V}
    (hy : ∀ r ∈ E, ∀ t, HasDerivAt (y r) (ω.hamiltonianVectorField (H r t) (y r t)) t)
    (hyper : ∀ r ∈ E, Periodic (y r) 1) (hyK : ∀ r ∈ E, ∀ t, y r t ∈ K)
    {c : ℝ} (hc : |c| ≤ 1)
    {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hux : Tendsto (fun s ↦ u (positiveEndChart inf (s, 0) + (c, 0))) atTop (𝓝 (x 0)))
    (hAux : Tendsto
      (fun s ↦ ω.hamiltonianAction (H inf) (fun t ↦ u (positiveEndChart inf (s, t) + (c, 0))))
      atTop (𝓝 (ω.hamiltonianAction (H inf) x)))
    (huy : ∀ r ∈ E, Tendsto (fun s ↦ (u ∘ positiveEndChart r) (s, 0)) atTop (𝓝 (y r 0)))
    (hAuy : ∀ r ∈ E, Tendsto
      (fun s ↦ ω.hamiltonianAction (H r) (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H r) (y r))))
    (hAvx : Tendsto (fun s ↦ ω.hamiltonianAction (H inf) (fun t ↦ v (s, t))) atBot
      (𝓝 (ω.hamiltonianAction (H inf) x)))
    (hvxp : Tendsto (fun s ↦ v (s, 0)) atTop (𝓝 (xp 0)))
    (hAvxp : Tendsto (fun s ↦ ω.hamiltonianAction (H inf) (fun t ↦ v (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H inf) xp)))
    {w : ι → ℝ × ℝ → V} {R : ι → ℝ} (hR : Tendsto R l atTop)
    (hw : ∀ k, ContDiffOn ℝ 3 (w k) thricePuncturedSphereReal) {R₁ : ℝ}
    (hwK : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → w k (positiveEndChart inf ζ + (c, 0)) ∈ K)
    (hwF : ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J inf ζ.2 (w k (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H inf z.2)
        (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) ζ : ℝ × ℝ →ₗ[ℝ] V))
    (hwKE : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → (w k ∘ positiveEndChart r) ζ ∈ K)
    (hwFE : ∀ r ∈ E, ∀ k, ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J r ζ.2 ((w k ∘ positiveEndChart r) ζ))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun z ↦ H r z.2) (w k ∘ positiveEndChart r) ζ :
          ℝ × ℝ →ₗ[ℝ] V))
    (hAwxp : ∀ᶠ k in l, Tendsto (fun s ↦ ω.hamiltonianAction (H inf)
      (fun t ↦ w k (positiveEndChart inf (s, t) + (c, 0)))) atTop
      (𝓝 (ω.hamiltonianAction (H inf) xp)))
    (hAwy : ∀ r ∈ E, ∀ᶠ k in l, Tendsto
      (fun s ↦ ω.hamiltonianAction (H r) (fun t ↦ (w k ∘ positiveEndChart r) (s, t))) atTop
      (𝓝 (ω.hamiltonianAction (H r) (y r))))
    (hwu : TendstoLocallyUniformlyOn w u l thricePuncturedSphereReal)
    (hdwu : TendstoLocallyUniformlyOn (fun k ↦ fderiv ℝ (w k)) (fderiv ℝ u) l
      thricePuncturedSphereReal)
    (hwv : TendstoLocallyUniformly
      (fun k z ↦ w k (positiveEndChart inf (z + (2 * R k, 0)) + (c, 0))) v l)
    (hdwv : TendstoLocallyUniformly (fun k z ↦
      fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (z + (2 * R k, 0))) (fderiv ℝ v) l) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (positiveEndChart inf (s, t) + (c, 0)) - x t‖ +
          ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H inf t) (x t))‖ ≤
            C * Real.exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖w k (positiveEndChart inf (s, t) + (c, 0)) - xp t‖ +
          ‖fderiv ℝ (fun ζ ↦ w k (positiveEndChart inf ζ + (c, 0))) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H inf t) (xp t))‖ ≤
            C * Real.exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(w k ∘ positiveEndChart r) (s, t) - y r t‖ +
          ‖fderiv ℝ (w k ∘ positiveEndChart r) (s, t) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
              (ω.hamiltonianVectorField (H r t) (y r t))‖ ≤ C * Real.exp (-(κ * s))) := by
  have hq := mem_insert inf E
  have hE {r : Puncture} (hr : r ∈ E) : r ∈ insert inf E := mem_insert_of_mem inf hr
  -- The neck of the recentred output end and that end beyond it are thin: the chart `ψ_c` maps
  -- the half-plane `s > 0` into `S` and is of period one in `t`.
  obtain ⟨hneck, hend⟩ := eventually_eventually_norm_comp_sub_le_and_integral_le_neck_and_end
    (φ := fun ζ ↦ positiveEndChart inf ζ + (c, 0))
    ((contDiff_positiveEndChart inf 3).add contDiff_const)
    (fun _ hz ↦ positiveEndChart_inf_add_mem_thricePuncturedSphereReal hc hz)
    (fun s t ↦ by rw [positiveEndChart_add_one]) (hH inf hq) (hHper inf hq) hW (hJ inf hq)
    (hJper inf hq) hK hKW (hJt inf hq) (hL inf hq) (hnd inf hq) hxper hx hxK hxpper hxp hxpK hu hv
    hux hAux hAvx hvxp hAvxp hR hw hwK hwF hAwxp hwu hdwu hwv hdwv
  -- The ends of `E`, which do not break, are thin; the return maps at the asymptotic orbits fix
  -- no nonzero vector.
  exact
    exists_pos_eventually_norm_positiveEndChart_inf_add_sub_add_norm_fderiv_sub_smulRight_le_of_thin
    hH hHper hW hJ hJper hK hKW hJt hx (by simpa using hxper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL inf hq)
      ((hH inf hq).of_le (by norm_num)) hx (hnd inf hq x hxper hx hxK))
    hxp (by simpa using hxpper 0)
    (fun _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL inf hq)
      ((hH inf hq).of_le (by norm_num)) hxp (hnd inf hq xp hxpper hxp hxpK))
    hy (fun r hr ↦ by simpa using hyper r hr 0)
    (fun r hr _ ↦ ω.eq_zero_of_dysonSeriesLeft_apply_eq_self (hL r (hE hr))
      ((hH r (hE hr)).of_le (by norm_num)) (hy r hr)
      (hnd r (hE hr) (y r) (hyper r hr) (hy r hr) (hyK r hr)))
    hc (hR.eventually_ge_atTop 0) hw hwK hwF hwKE hwFE hneck hend fun r hr ↦
      eventually_eventually_forall_norm_comp_positiveEndChart_sub_le_and_integral_le r
        (hH r (hE hr)) (hHper r (hE hr)) hW (hJ r (hE hr)) (hJper r (hE hr)) hK hKW
        (hJt r (hE hr)) (hL r (hE hr)) (hnd r (hE hr)) (hyper r hr) (hy r hr) (hyK r hr) hu
        (huy r hr) (hAuy r hr) hw (hwKE r hr) (hwFE r hr) (hAwy r hr) hwu hdwu

end TauCeti.SymplecticForm
