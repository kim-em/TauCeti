/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DisplacementIsotopy.Suspension
public import TauCeti.Dynamics.Flow.TimeDependent.FlowBox
import TauCeti.Analysis.Calculus.DisplacementIsotopy.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Steering a time-dependent flow across a slab

Let $`v` be a jointly $`C^1` time-dependent vector field on a Banach space $`E` whose suspension
$`(\tau, y) \mapsto (1, v \tau y)` is globally Lipschitz, with time-dependent flow $`\varphi`, and
let $`\Psi (\tau, z) = (\tau, \varphi(\tau_0, \tau) z)` be its flow box based at $`\tau_0`
({name}`TauCeti.timeDependentFlowBox`). In the coordinates of $`\Psi` the suspension of $`v` is the
constant field $`(1, 0)`. Steering that constant field by the displacement isotopy
$`h_{\tau} z = z + \rho(\tau) \cdot (h z - z)` of a map $`h` close to the identity, as in
{module}`TauCeti.Analysis.Calculus.DisplacementIsotopy.Suspension`, and carrying the result back
through $`\Psi` gives the *steered field*

$`v' = \Psi_* Z`, $`v' \tau y = v \tau y + D\varphi(\tau_0, \tau)(z) (Z_{\tau} z)` with
$`z = \varphi(\tau, \tau_0) y`

({name}`TauCeti.timeDependentFlowBoxPushforward` of the generator
{name}`TauCeti.displacementIsotopyGenerator`). Its suspension still advances the time coordinate at
unit speed. It agrees with $`v` outside the open slab $`\tau_0 < \tau < \tau_1` when $`\rho` is
constant on each side of it
({forward}`TauCeti.timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo`). Its
integral curves include the images $`t \mapsto (t, \varphi(\tau_0, t) (h_t w))` of the tracks of the
isotopy
({forward}`TauCeti.isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator`),
and for a cutoff with $`\rho \tau_0 = 0` and $`\rho \tau_1 = 1` its transit map from the level
$`\tau_0` to the level $`\tau_1` is $`\varphi(\tau_0, \tau_1) \circ h`, where that of $`v` is
$`\varphi(\tau_0, \tau_1)`
({forward}`IsIntegralCurveOn.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator`).

So a prescribed endpoint map $`h` close to the identity, inserted before the flow of $`v` across a
slab of regular levels, is realized by a modification of $`v` supported in that slab. The steered
field is as regular as its ingredients: {name}`TauCeti.contDiff_timeDependentFlowBoxPushforward`
with {name}`TauCeti.contDiff_displacementIsotopyGenerator` makes it $`C^n` for a $`C^{n+1}` field
$`v`, a $`C^n` map $`h` and a $`C^{n+1}` cutoff $`\rho`.

The modification is also small. At a time $`\tau` it is
$`v' \tau - v \tau = G \circ \varphi(\tau, \tau_0)` with
$`G z = D\varphi(\tau_0, \tau)(z) (Z_{\tau} z)`, and the generator $`Z_{\tau}` is bounded by
$`|\rho'(\tau)| \varepsilon` and $`|\rho'(\tau)| c / (1 - c)`-Lipschitz when the displacement
$`h - \operatorname{id}` is bounded by $`\varepsilon` and $`c`-Lipschitz. The derivatives of the
time maps are bounded by $`\exp (K |\tau - \tau_0|)`
({name}`TauCeti.norm_fderiv_timeDependentFlow_le`), and the second derivative of
$`\varphi(\tau_0, \tau)` is bounded on a compact set containing the support of
$`h - \operatorname{id}`. So, uniformly over all such $`h` with support in a fixed compact set and
over the times of a compact set, $`v'` is $`C^1`-close to $`v`: its difference from $`v` is at most
$`C \varepsilon`, and the derivative of that difference is at most $`C (\varepsilon + c / (1 - c))`,
for a constant $`C` depending only on $`v`, $`\rho` and the two compact sets
({forward}`TauCeti.exists_forall_norm_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le`).

The same holds in $`C^n` for a jointly $`C^{n+1}` field $`v`, with derivatives taken jointly in the
time and the point, as the $`C^n` size of a modification of a field on the slab requires. Fix
$`c < 1`, a $`C^{n+1}` cutoff $`\rho` whose derivatives of orders $`0` to $`n + 1` are bounded, and
a bound $`M`. If the derivatives of $`h - \operatorname{id}` of orders $`0` to $`n` are bounded by
$`\varepsilon \le M`, those of $`(\tau, y) \mapsto v' \tau y - v \tau y` of orders $`0` to $`n` are
at most $`C \varepsilon` at the times of a compact set. Here $`C` depends only on $`v`, $`\rho`,
$`n`, $`c`, $`M` and the two compact sets
({forward (full := TauCeti.exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le)}`exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le`).
This combines the joint bound $`\|D^j Z\| \le K \varepsilon` for $`j \le n` on
$`\mathbb{R} \times E`
({name}`TauCeti.exists_norm_iteratedFDeriv_displacementIsotopyGenerator_uncurry_le`) with the joint
$`C^n` continuity of the pushforward at the zero field: for any jointly $`C^n` field $`w` whose
slices are supported in $`B`, the derivatives of $`(\tau, y) \mapsto (\Psi_* w) \tau y - v \tau y`
up to order $`n` are at most a constant times those of $`(\tau, z) \mapsto w \tau z`
({name}`TauCeti.exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le`).

## Main results

* {forward}`TauCeti.timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo`: the
  steered field is $`v` outside the open slab.
* {forward}`TauCeti.isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator`:
  the curves $`t \mapsto (t, \varphi(\tau_0, t) (h_t w))` are integral curves of the steered field.
* {forward}`IsIntegralCurveOn.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator`:
  the transit map of the steered field across the slab is $`\varphi(\tau_0, \tau_1) \circ h`.
* {forward}`TauCeti.exists_forall_norm_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le`:
  the steered field is a $`C^1`-small change of $`v` when the displacement $`h - \operatorname{id}`
  is small, with Lipschitz constant small, and supported in a fixed compact set.
* {forward (full := TauCeti.exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le)}`exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le`:
  the steered field is a $`C^n`-small change of $`v`, jointly in the time and the point, linearly in
  the $`C^n` size of the displacement.

## References

* S. Smale, _On gradient dynamical systems_, Ann. of Math. *74* (1961), 199–206 (modifying a
  gradient-like field in a slab of regular levels to achieve transversality).
* M. Audin and M. Damian, _Théorie de Morse et homologie de Floer_, EDP Sciences, 2010,
  Lemme 2.2.8 (perturbing a pseudo-gradient field in a slab of regular levels).
-/

public section

open Set Function TauCeti
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ≥0}
  {v : ℝ → E → E} {hv : LipschitzWith K (timeDependentSuspension v)} {τ₀ : ℝ}
  {h : E → E} {ρ : ℝ → ℝ} {c : ℝ≥0}

/-- *The steered field is {lean}`v` outside the slab*: if {lean}`ρ` is constant up to {lean}`τ₀` and
from {lean}`τ₁` on, the pushforward of the generator of the displacement isotopy by the flow box of
{lean}`v` is {lean}`v` at every time outside the open slab $`(\tau_0, \tau_1)`. -/
theorem TauCeti.timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo
    (hu : LipschitzWith c fun z ↦ h z - z) (hc : c < 1) (hρ : ∀ τ, |ρ τ| ≤ 1) {τ₁ τ : ℝ}
    (hρ₀ : ∀ τ ≤ τ₀, ρ τ = ρ τ₀) (hρ₁ : ∀ τ, τ₁ ≤ τ → ρ τ = ρ τ₁) (hτ : τ ∉ Ioo τ₀ τ₁) :
    timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ) τ = v τ :=
  timeDependentFlowBoxPushforward_of_eq_zero hv τ₀ <|
    displacementIsotopyGenerator_of_notMem_Ioo hu hc hρ hρ₀ hρ₁ hτ

/-- *The tracks of the steered field*: for a jointly $`C^1` field {lean}`v` and a differentiable
{lean}`ρ`, the curve $`t \mapsto (t, \varphi(\tau_0, t) (h_t w))` is an integral curve of the
suspension of the steered field. -/
theorem TauCeti.isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) (hu : LipschitzWith c fun z ↦ h z - z)
    (hc : c < 1) (hρ : ∀ τ, |ρ τ| ≤ 1) (hρd : Differentiable ℝ ρ) (w : E) :
    IsIntegralCurve (fun t ↦ (t, timeDependentFlow v hv τ₀ t (displacementIsotopy h ρ t w)))
      (fun _ ↦ timeDependentSuspension
        (timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ))) := by
  rw [← isIntegralCurveOn_univ]
  have hΨ := (isIntegralCurveOn_univ.2
    (isIntegralCurve_timeDependentSuspension_displacementIsotopyGenerator hu hc hρ hρd w)
    ).timeDependentFlowBox_comp (hv := hv) (τ₀ := τ₀) hvs
  simpa [Function.comp_def] using hΨ

/-- *The transit map of the steered field across the slab is $`\varphi(\tau_0, \tau_1) \circ h`*:
for a jointly $`C^1` field {lean}`v` and a $`C^1` cutoff {lean}`ρ` with {lean}`ρ τ₀ = 0` and
{lean}`ρ τ₁ = 1`, $`\tau_0 \le \tau_1`, an integral curve of the suspension of the steered field
that is at $`(\tau_0, y)` at time {lean}`a` is at $`(\tau_1, \varphi(\tau_0, \tau_1) (h y))` at time
$`a + (\tau_1 - \tau_0)`. -/
theorem IsIntegralCurveOn.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {hu : LipschitzWith c fun z ↦ h z - z}
    {hc : c < 1} {hρ : ∀ τ, |ρ τ| ≤ 1} (hρc : ContDiff ℝ 1 ρ) {τ₁ : ℝ} (hρ₀ : ρ τ₀ = 0)
    (hρ₁ : ρ τ₁ = 1) (hτ : τ₀ ≤ τ₁) {η : ℝ → ℝ × E} {a : ℝ} {y : E}
    (hη : IsIntegralCurveOn η (fun _ ↦ timeDependentSuspension
      (timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ)))
      (Icc a (a + (τ₁ - τ₀))))
    (ha : η a = (τ₀, y)) :
    η (a + (τ₁ - τ₀)) = (τ₁, timeDependentFlow v hv τ₀ τ₁ (h y)) := by
  -- In flow-box coordinates the curve is an integral curve of the steered constant field.
  have hγ := hη.timeDependentFlowBox_symm_comp hvs
  have hγa : ((timeDependentFlowBox hv τ₀).symm ∘ η) a = (τ₀, y) := by simp [ha]
  have hend := hγ.apply_add_sub_eq_of_displacementIsotopyGenerator hρc hρ₀ hρ₁ hτ hγa
  rw [comp_apply, Homeomorph.symm_apply_eq] at hend
  simpa using hend

namespace TauCeti

/-- *The steered field is a $`C^1`-small change of the field.* Let {lean}`v` be jointly $`C^2`, let
{lean}`T` be a compact set of times, {lean}`B` a compact subset of {lean}`E` and {lean}`ρ` a $`C^1`
function with $`|\rho| \le 1`. There is a constant $`C` such that, for every differentiable map $`h`
whose displacement $`h - \operatorname{id}` is $`c`-Lipschitz with $`c < 1`, bounded by
$`\varepsilon` and supported in {lean}`B`, the steered field $`v'` differs from {lean}`v` at every
time $`\tau \in T` by at most $`C \varepsilon`, and the derivative of $`v' \tau - v \tau` has norm
at most $`C (\varepsilon + c / (1 - c))`. -/
theorem exists_forall_norm_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le
    (hvs : ContDiff ℝ 2 fun p : ℝ × E ↦ v p.1 p.2) {T : Set ℝ} (hT : IsCompact T) {B : Set E}
    (hB : IsCompact B) (hρ : ∀ τ, |ρ τ| ≤ 1) (hρc : ContDiff ℝ 1 ρ) :
    ∃ C, 0 ≤ C ∧ ∀ {h : E → E} {c : ℝ≥0} (hu : LipschitzWith c fun z ↦ h z - z) (hc : c < 1)
      {ε : ℝ}, Differentiable ℝ h → (support fun z ↦ h z - z) ⊆ B → (∀ z, ‖h z - z‖ ≤ ε) →
      ∀ τ ∈ T, ∀ y,
        ‖timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ) τ y -
            v τ y‖ ≤ C * ε ∧
        ‖fderiv ℝ (fun y ↦ timeDependentFlowBoxPushforward hv τ₀
            (displacementIsotopyGenerator hu hc hρ) τ y - v τ y) y‖ ≤ C * (ε + c / (1 - c)) := by
  -- Bounds, uniform on the compact sets, for `D²φ`, for `ρ'` and for `exp (K |τ - τ₀|)`.
  obtain ⟨M₂, hM₂⟩ := exists_forall_norm_fderiv_fderiv_timeDependentFlow_le hv hvs τ₀ hT hB
  obtain ⟨Mρ, hMρ⟩ := hT.exists_bound_of_continuousOn (hρc.continuous_deriv le_rfl).continuousOn
  obtain ⟨Mφ, hMφ⟩ := hT.exists_bound_of_continuousOn
    (f := fun τ ↦ Real.exp (K * |τ - τ₀|)) (by fun_prop)
  refine ⟨|Mρ| * (|Mφ| + |M₂|) * (|Mφ| + 1), by positivity, ?_⟩
  intro h c hu hc ε hh hsupp hε τ hτ y
  set Z := displacementIsotopyGenerator hu hc hρ
  set z := timeDependentFlow v hv τ τ₀ y
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε y)
  have hac : 0 ≤ (c : ℝ) / (1 - c) := div_nonneg c.coe_nonneg (sub_pos.2 (by exact_mod_cast hc)).le
  have hρτ : |deriv ρ τ| ≤ |Mρ| := (hMρ τ hτ).trans (le_abs_self _)
  have hexp : Real.exp (K * |τ - τ₀|) ≤ |Mφ| :=
    (le_abs_self _).trans ((hMφ τ hτ).trans (le_abs_self _))
  -- The generator is bounded by `|ρ'| ε` and `|ρ'| c / (1 - c)`-Lipschitz, and vanishes off `B`.
  have hZ : ‖Z τ z‖ ≤ |Mρ| * ε := (norm_displacementIsotopyGenerator_le hu hc hρ hε τ z).trans
    (mul_le_mul_of_nonneg_right hρτ hε0)
  have hDZ : ‖fderiv ℝ (Z τ) z‖ ≤ |Mρ| * (c / (1 - c)) := by
    refine (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_displacementIsotopyGenerator hu hc hρ τ)
      (x₀ := z)).trans ?_
    push_cast [NNReal.coe_sub hc.le, Real.norm_eq_abs]
    rw [mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hρτ hac
  have hDAZ : ‖fderiv ℝ (fderiv ℝ (timeDependentFlow v hv τ₀ τ)) z‖ * ‖Z τ z‖ ≤
      |M₂| * (|Mρ| * ε) := by
    by_cases hz : z ∈ B
    · exact mul_le_mul ((hM₂ τ hτ z hz).trans (le_abs_self _)) hZ (norm_nonneg _)
        (abs_nonneg _)
    · have hZ0 : Z τ z = 0 := notMem_support.1 fun hz' ↦
        hz (hsupp (support_displacementIsotopyGenerator_subset hu hc hρ τ hz'))
      rw [hZ0, norm_zero, mul_zero]
      positivity
  constructor
  · refine (norm_timeDependentFlowBoxPushforward_sub_le Z τ y).trans
      ((mul_le_mul hexp hZ (norm_nonneg _) (abs_nonneg _)).trans ?_)
    nlinarith [abs_nonneg Mρ, abs_nonneg Mφ, abs_nonneg M₂, mul_nonneg (abs_nonneg Mρ) hε0,
      mul_nonneg (mul_nonneg (abs_nonneg Mρ) (abs_nonneg Mφ)) hε0]
  · refine (norm_fderiv_timeDependentFlowBoxPushforward_sub_le hvs (fun z ↦
      (hasFDerivAt_displacementIsotopyGenerator hu hc hρ τ (hh _)).differentiableAt) y).trans
      ((mul_le_mul hexp (add_le_add (mul_le_mul hexp hDZ (norm_nonneg _) (abs_nonneg _)) hDAZ)
        (by positivity) (abs_nonneg _)).trans ?_)
    have hkey : |Mφ| * (c / (1 - c)) + |M₂| * ε ≤ (|Mφ| + |M₂|) * (ε + c / (1 - c)) := by
      nlinarith [mul_nonneg (abs_nonneg Mφ) hε0, mul_nonneg (abs_nonneg M₂) hac]
    calc |Mφ| * (|Mφ| * (|Mρ| * (c / (1 - c))) + |M₂| * (|Mρ| * ε))
        = |Mρ| * (|Mφ| * (c / (1 - c)) + |M₂| * ε) * |Mφ| := by ring
      _ ≤ |Mρ| * ((|Mφ| + |M₂|) * (ε + c / (1 - c))) * (|Mφ| + 1) := by
        gcongr
        linarith
      _ = _ := by ring

/-- *The steered field is a $`C^n`-small change of the field, jointly in the time and the point.*
Let {lean}`v` be jointly $`C^{n+1}`, let {lean}`T` be a compact set of times, {lean}`B` a compact
subset of {lean}`E`, {lean}`ρ` a $`C^{n+1}` function with $`|\rho| \le 1` whose derivatives of
orders $`0` to $`n + 1` are bounded by {lean}`R`, $`c < 1` and {lean}`M` real. There is a constant
$`C` such that the following holds for every $`C^n` map $`h` whose displacement
$`h - \operatorname{id}` is {lean}`c`-Lipschitz, supported in {lean}`B`, and has derivatives of
orders $`0` to {lean}`n` bounded by $`\varepsilon \le M`. At every time $`\tau \in T` and every
point, the derivatives of orders $`0` to {lean}`n` in $`(\tau, y)` of the difference
$`v' \tau y - v \tau y` between the steered field and {lean}`v` are bounded by $`C \varepsilon`. -/
theorem
    exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_displacementIsotopyGenerator_sub_le
    {n : ℕ} (hvs : ContDiff ℝ (n + 1) fun p : ℝ × E ↦ v p.1 p.2) {T : Set ℝ} (hT : IsCompact T)
    {B : Set E} (hB : IsCompact B) (hρ : ∀ τ, |ρ τ| ≤ 1) (hρc : ContDiff ℝ (n + 1) ρ) {R : ℝ}
    (hR : ∀ i ≤ n + 1, ∀ τ, ‖iteratedDeriv i ρ τ‖ ≤ R) (hc : c < 1) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {h : E → E} (hu : LipschitzWith c fun z ↦ h z - z) {ε : ℝ},
      ContDiff ℝ n h → (support fun z ↦ h z - z) ⊆ B → ε ≤ M →
      (∀ i ≤ n, ∀ z, ‖iteratedFDeriv ℝ i (fun z ↦ h z - z) z‖ ≤ ε) →
      ∀ τ ∈ T, ∀ y, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun p : ℝ × E ↦ timeDependentFlowBoxPushforward
        hv τ₀ (displacementIsotopyGenerator hu hc hρ) p.1 p.2 - v p.1 p.2) (τ, y)‖ ≤ C * ε := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_iteratedFDeriv_timeDependentFlowBoxPushforward_sub_le (hv := hv) (τ₀ := τ₀) hvs
      hT hB
  obtain ⟨K, hK⟩ := exists_norm_iteratedFDeriv_displacementIsotopyGenerator_uncurry_le (E := E) n
    hc M R
  refine ⟨C * |K|, by positivity, ?_⟩
  intro h hu ε hh hsupp hεM hε τ hτ y j hj
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 (Nat.zero_le n) 0)
  -- The generator `(τ, y) ↦ Z_τ y` is jointly `C^n`, with slices supported in `B`.
  have hZ : ContDiff ℝ n fun p : ℝ × E ↦ displacementIsotopyGenerator hu hc hρ p.1 p.2 :=
    contDiff_displacementIsotopyGenerator hu hc hρ hh hρc
  refine (hC (ε := |K| * ε) hZ
    (fun τ ↦ (support_displacementIsotopyGenerator_subset hu hc hρ τ).trans hsupp)
    (fun τ' _ z i hi ↦ (hK hu hρ hh hρc hR hεM hε (τ', z) i hi).trans ?_) τ hτ y j hj).trans_eq
      (by ring)
  exact mul_le_mul_of_nonneg_right (le_abs_self K) hε0

end TauCeti
