/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.DomainDependent.Basic
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Section
import TauCeti.Analysis.Calculus.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing Floer cylinders broken at an orbit

Let $`(V, \omega)` be a finite-dimensional symplectic vector space, $`H_t` a Hamiltonian and
$`J_t(y)` a family of endomorphisms, both of period one in $`t`, and let $`x` be a one-periodic
orbit of $`X_{H_t}`. Let $`u` and $`v` be Floer cylinders of the datum $`K = H_t dt`, with $`u`
converging to $`x` as $`s \to +\infty` and $`v` converging to $`x` as $`s \to -\infty`,
exponentially in $`C^1`, and suppose that the Sobolev realizations $`D_u`,
$`D_v : W^{1,q}(\mathbb{R} \times S^1, V) \to L^q(\mathbb{R} \times S^1, V)` of their linearized
operators are onto, with bounded right inverses $`Q_u` and $`Q_v`, for an exponent
$`2 < q < \infty`. This file proves that for every large gluing parameter $`R` the pre-glued map
$`w_R` = {forward_lean (ns := TauCeti)}`TauCeti.Floer.preglue x u v R` is corrected to a weak
solution $`w_R + \xi_R` of the Floer equation by a section $`\xi_R \in W^{1,q}` of norm
$`O(e^{-\kappa R})`, which is unique in a ball of radius independent of $`R` in the range of a right
inverse of $`D_{w_R}`
({forward}`TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`).

The proof is the Newton iteration for the Floer section around $`w_R`
({name}`TauCeti.SymplecticForm.exists_mem_range_norm_le_add_floerSection_eq_zero` and
{name}`TauCeti.SymplecticForm.eq_of_add_floerSection_eq_zero`). Its three inputs are uniform in
$`R`:

* *the error*: the Floer operator of $`w_R` has $`L^q` norm $`O(e^{-\kappa R})` (see
  {name (full := TauCeti.SymplecticForm.exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero)}`exists_eventually_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero`);
* *the right inverse*: $`D_{w_R}` has a right inverse of norm at most $`8 (\|Q_u\| + \|Q_v\|)`
  ({name}`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue`);
* *the quadratic estimate*: its constant $`\|e\| (2 K + M B + N)` involves the Sobolev embedding
  $`e`, bounds $`K` on $`\partial_y J` and $`M` on its Lipschitz constant, the Lipschitz constant
  $`N` of the derivative in $`y` of the zeroth-order term $`G = -J X_H`, and a bound $`B` on
  $`\partial t w_R`. The first four do not depend on $`R`, and $`\partial t w_R` is bounded
  independently of $`R` when $`\partial t u` and $`\partial t v` are bounded, since in the
  $`t`-direction the cutoff of the pre-gluing is constant
  ({name}`TauCeti.SymplecticForm.exists_forall_norm_fderiv_preglue_apply_le`).

The quadratic estimate needs global bounds on $`J`, on the derivatives of $`J` and $`G` in $`y` and
on their Lipschitz constants; these are hypotheses on the data. Uniqueness holds in a ball whose
radius depends only on these constants and on $`\|Q_u\| + \|Q_v\|`, so the correction, of norm
$`O(e^{-\kappa R})`, eventually lies inside it.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52 (2012), Chapter 10, on the gluing theorem.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories.
-/

public section

open Filter Set Function MeasureTheory Topology
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer
open CylinderSobolev (W1p continuousValue fst_ae_eq_continuousValue)
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V}

/-- *The Newton correction of an approximate solution for the datum $`K = H_t dt`.* Under the bounds
on {lean}`J`, $`\partial_y J` and $`\partial_y G` of
{forward}`TauCeti.SymplecticForm.exists_eventually_exists_mem_range_ae_floer_preglue_add`, let
{lean}`w` be a continuous map with $`\partial t w` bounded by {lean}`B'`, let {lean}`Q` be a right
inverse of $`D_w` on $`W^{1,q}` of norm at most {lean}`A`, and let $`c \in L^q` represent $`F(w)`,
with $`\|c\| \le \delta`. If $`2 A^2 \Lambda \delta < 1`, $`A \Lambda r < 1` and
$`2 A \delta \le r`, where $`\Lambda \ge \|e\| (2 K + M B' + N)`, then there is a section $`\xi` in
the range of {lean}`Q`, of norm at most $`2 A \delta`, which is the unique $`\eta` in the range of
{lean}`Q` with $`\|\eta\| \le r` for which $`w + \eta` is a weak solution of the Floer equation. -/
private theorem exists_mem_range_ae_floer_add_iff (ω : SymplecticForm V) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) {C₀ : ℝ} {K L M N : ℝ≥0} (hJC : ∀ t y, ‖J t y‖ ≤ C₀)
    (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K) (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    {w : ℝ × ℝ → V} (hw : Continuous w) {B' : ℝ} (hwB : ∀ z, ‖fderiv ℝ w z (0, 1)‖ ≤ B')
    {Q : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQ : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w).comp Q =
      ContinuousLinearMap.id ℝ _)
    {c : Lp V q stripMeasure}
    (hc : c =ᵐ[stripMeasure] ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) w)
    {A δ Λ r : ℝ} (hQA : ‖Q‖ ≤ A) (hcδ : ‖c‖ ≤ δ)
    (hΛ : ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N) ≤ Λ) (hδ : 2 * A ^ 2 * Λ * δ < 1)
    (hr : A * Λ * r < 1) (hδr : 2 * A * δ ≤ r) :
    ∃ ξ ∈ range Q, ‖ξ‖ ≤ 2 * A * δ ∧ ∀ η ∈ range Q, ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
      fderiv ℝ w z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
        J z.2 (w z + continuousValue q η z) (fderiv ℝ w z (0, 1) +
          ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
            ω.hamiltonianVectorField (H z.2) (w z + continuousValue q η z)) = 0) ↔ η = ξ) := by
  set G := ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
  -- The coefficients of the Floer section are continuous, with jointly continuous `y`-derivatives.
  obtain ⟨hJd, hGd, ⟨hJc, hGc, hJ'c, hG'c⟩, hX⟩ := ω.floerData_of_contDiff hJ hH
  have hKt (z : ℝ × ℝ) : DifferentiableAt ℝ (ω.hamiltonianVectorField (H z.2)) (w z) :=
    (hX z (w z)).2
  have hA : 0 ≤ A := (norm_nonneg Q).trans hQA
  have hB' : 0 ≤ B' := (norm_nonneg _).trans (hwB 0)
  have hΛ0 : 0 ≤ Λ :=
    (by positivity : 0 ≤ ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N)).trans hΛ
  have hr0 : 0 ≤ r :=
    (by positivity : 0 ≤ 2 * A * ‖c‖).trans ((by gcongr : 2 * A * ‖c‖ ≤ 2 * A * δ).trans hδr)
  -- The Newton iteration around `w` has a zero of norm at most `2 A δ`, unique in the `r`-ball.
  obtain ⟨ξ, hξQ, hξn, hξc⟩ := exists_mem_range_norm_le_add_floerSection_eq_zero
    (J' := fun z y ↦ fderiv ℝ (J z.2) y) (G' := fun z y ↦ fderiv ℝ (G z) y) hq hqt hJc
    hGc hJ'c hG'c hw.aestronglyMeasurable hwB (fun z y ↦ hJC z.2 y) hJd
    (fun z y ↦ hJ'K z.2 y) (fun z ↦ hJ'L z.2) hGd hG'K hG'L
    (fun _ ↦ by simp [hamiltonianVectorField_const]) hKt hQ (lt_of_le_of_lt (by gcongr) hδ)
  have hξ : ‖ξ‖ ≤ 2 * A * δ := hξn.trans (by gcongr)
  refine ⟨ξ, hξQ, hξ, fun η hηQ hηr ↦ ?_⟩
  -- The zeros of `c + S` are the weak solutions.
  have hiff := add_floerSection_eq_zero_iff (fst_ae_eq_continuousValue hq hqt) hJc
    hGc hw.aestronglyMeasurable hwB (fun z y ↦ hJC z.2 y)
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hJd z) (hJ'K z.2))
    (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hGd z) (hG'K z)) hc η
  simp only [hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hiff
  rw [← hiff]
  refine ⟨fun hη ↦ eq_of_add_floerSection_eq_zero (J' := fun z y ↦ fderiv ℝ (J z.2) y)
    (G' := fun z y ↦ fderiv ℝ (G z) y) hq hqt hJc hGc hJ'c hG'c
    hw.aestronglyMeasurable hwB (fun z y ↦ hJC z.2 y) hJd (fun z y ↦ hJ'K z.2 y)
    (fun z ↦ hJ'L z.2) hGd hG'K hG'L (fun _ ↦ by simp [hamiltonianVectorField_const]) hKt hQ
    (lt_of_le_of_lt (by gcongr) hr) hηr (hξ.trans hδr) hηQ hη hξQ hξc, ?_⟩
  rintro rfl
  exact hξc

/-- *Gluing two Floer cylinders broken at an orbit.* Let $`2 < q < \infty`. Let {lean}`J` be a
$`C^1` family of endomorphisms and {lean}`H` a $`C^2` Hamiltonian, both of period one in $`t`, with
{lean}`J`, its derivative $`\partial_y J` and the derivative $`\partial_y G` of the zeroth-order
term $`G = -J X_H` of the Floer operator of the datum $`K = H_t dt` bounded, and $`\partial_y J` and
$`\partial_y G` Lipschitz in $`y`, uniformly in the other variables. Let {lean}`x` be an orbit of
$`X_{H_t}` of period one, and let {lean}`u` and {lean}`v` be $`C^1` solutions of the Floer equation
on $`\mathbb{R} \times [0, 1]` with bounded $`t`-derivatives, converging to {lean}`x` in $`C^1`
uniformly in $`t`, as $`s \to +\infty` and as $`s \to -\infty` respectively, and exponentially at
the rate $`\kappa > 0` on $`t \in [0, 1]`. Suppose that the realizations of $`D_u` and $`D_v` on
$`W^{1,q}` of the cylinder have bounded right inverses $`Q_u` and $`Q_v`.

Then there are constants $`C'` and $`r > 0` such that for every large gluing parameter $`R` the
realization of $`D_{w_R}` along the pre-glued map $`w_R` has a right inverse $`Q` of norm at most
$`8 (\|Q_u\| + \|Q_v\|)`, and a section $`\xi` in the range of $`Q` with
$`\|\xi\| \le C' e^{-\kappa R}` and $`\|\xi\| \le r` is the unique $`\eta` in the range of $`Q` with
$`\|\eta\| \le r` for which $`w_R + \eta` solves the Floer equation
$`\partial s u + J_t(u) (\partial t u - X_{H_t}(u)) = 0` almost everywhere on the strip, with
$`u = w_R + \eta` read through the continuous representative of $`\eta` and its derivatives
$`\partial w_R + \eta_s`, $`\partial w_R + \eta_t` through the weak derivatives of $`\eta`. -/
theorem exists_eventually_exists_mem_range_ae_floer_preglue_add (ω : SymplecticForm V)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q) (hqt : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1) (hHp : Periodic H 1) {C₀ : ℝ}
    {K L M N : ℝ≥0} (hJC : ∀ t y, ‖J t y‖ ≤ C₀) (hJ'K : ∀ t y, ‖fderiv ℝ (J t) y‖ ≤ K)
    (hJ'L : ∀ t, LipschitzWith M (fderiv ℝ (J t)))
    (hG'K : ∀ z y,
      ‖fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z) y‖ ≤ L)
    (hG'L : ∀ z, LipschitzWith N
      (fderiv ℝ (ω.floerZerothOrder (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) z)))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) {B C κ : ℝ} (hκ : 0 < κ)
    (huB : ∀ z, ‖fderiv ℝ u z (0, 1)‖ ≤ B) (hvB : ∀ z, ‖fderiv ℝ v z (0, 1)‖ ≤ B)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t)) (fun t ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdue : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdve : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    (huF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∃ C' r : ℝ, 0 < r ∧ ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) ∧
        ∃ ξ ∈ range Q, ‖ξ‖ ≤ C' * Real.exp (-(κ * R)) ∧ ‖ξ‖ ≤ r ∧
          ∀ η ∈ range Q, ‖η‖ ≤ r → ((∀ᵐ z ∂stripMeasure,
            fderiv ℝ (preglue x u v R) z (1, 0) + ((η : Lp (V × V × V) q stripMeasure) z).2.1 +
              J z.2 (preglue x u v R z + continuousValue q η z)
                (fderiv ℝ (preglue x u v R) z (0, 1) +
                    ((η : Lp (V × V × V) q stripMeasure) z).2.2 -
                  ω.hamiltonianVectorField (H z.2) (preglue x u v R z + continuousValue q η z)) =
              0) ↔ η = ξ) := by
  -- The uniform constants: the bound `B'` on `∂t w_R`, the error and the quadratic estimate.
  obtain ⟨B', hB'⟩ := ω.exists_forall_norm_fderiv_preglue_apply_le (hH.of_le one_le_two) hx hxp
    (hu.differentiable one_ne_zero) (hv.differentiable one_ne_zero) huB hvB
  obtain ⟨C'', hC''⟩ :=
    ω.exists_eventually_memLp_and_eLpNorm_floerOperator_preglue_le_of_floerOperator_eq_zero hH
      hJ.continuous hx hκ hu.continuous hv.continuous
      (Eventually.of_forall fun _ _ _ ↦ hu.differentiable one_ne_zero _) hue hdue
      (Eventually.of_forall fun _ _ _ ↦ hv.differentiable one_ne_zero _) hve hdve huF hvF
  set S := ‖Qu‖ + ‖Qv‖
  set Λ := ‖continuousValue (V := V) q‖ * (2 * K + M * B' + N)
  have hB'0 : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 0)
  set r := 1 / (8 * S * Λ + 1) with hr
  have hr₁ : 8 * S * Λ * r < 1 := by
    rw [hr, mul_one_div, div_lt_one (by positivity)]
    linarith
  -- The error `C'' e^{-κ R}` eventually satisfies the smallness conditions of the Newton step.
  have hT : Tendsto (fun R ↦ Real.exp (-(κ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
  have h₁ := hT.const_mul (2 * (8 * S) ^ 2 * Λ * C'')
  have h₂ := hT.const_mul (2 * (8 * S) * C'')
  rw [mul_zero] at h₁ h₂
  refine ⟨2 * (8 * S) * C'', r, by positivity, ?_⟩
  filter_upwards [ω.eventually_exists_rightInverse_floerSobolevOperator_preglue hJ hH hJp hHp hx
    hxp hu hv hux hdux hvx hdvx hQu hQv, hC'', h₁.eventually (gt_mem_nhds one_pos),
    h₂.eventually (gt_mem_nhds (by positivity : 0 < r))] with R ⟨Q, hQ, hQn⟩ hF hR₁ hR₂
  obtain ⟨hM, hMn⟩ := hF q Fact.out
  have hcn : ‖hM.toLp‖ ≤ C'' * Real.exp (-(κ * R)) := by rwa [Lp.norm_toLp]
  have hR₂' : 2 * (8 * S) * (C'' * Real.exp (-(κ * R))) ≤ r := by
    simpa only [mul_assoc] using hR₂.le
  obtain ⟨ξ, hξQ, hξ, hξη⟩ := exists_mem_range_ae_floer_add_iff ω hq hqt hJ hH hJC hJ'K hJ'L hG'K
    hG'L (differentiable_preglue (fun t ↦ (hx t).differentiableAt) (hu.differentiable one_ne_zero)
      (hv.differentiable one_ne_zero)).continuous (hB' R) hQ hM.coeFn_toLp hQn hcn (Λ := Λ) le_rfl
    (by simpa only [mul_assoc] using hR₁) hr₁ hR₂'
  exact ⟨Q, hQ, hQn, ξ, hξQ, by simpa only [mul_assoc] using hξ, hξ.trans hR₂', hξη⟩

end TauCeti.SymplecticForm
