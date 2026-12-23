/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
-- Support only: the drift-free case is read off the lower-order principle.
import TauCeti.Analysis.InnerProductSpace.Laplacian.LowerOrderMaximumPrinciple
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak maximum principle for $`-\Delta + c` with a nonnegative zeroth-order term

{module}`TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple` proves the weak maximum
principle for the bare Laplacian: a subharmonic ($`0 \le \Delta f`) function on a compact set is
bounded on all of $`K` by any bound it satisfies on $`\operatorname{frontier}(K)`. This file
restores the zeroth-order term, i.e. it allows the operator $`L u = -\Delta u + c u` with a
*nonnegative* coefficient $`c`.

The sign condition $`c \ge 0` is load-bearing: it is exactly what lets the maximum principle survive
the extra term. A subsolution of $`L`, $`L f \le 0`, is a function with $`c \cdot f \le \Delta f` on
the interior, and the conclusion is one-sided in the standard $`\sup u \le \sup_{\partial} u^+`
shape: a subsolution bounded by a *nonnegative* $`m` on the frontier is bounded by $`m` throughout.
(The nonnegativity of $`m` is needed once $`c \ne 0`; on the set where $`f \le 0 \le m` the estimate
is automatic, and the argument only has to control the set where $`f` is positive, where
$`c \cdot f \ge 0` makes $`f` subharmonic.)

The weak maximum principle is the drift-free case ($`b = 0`, $`\beta = 0`) of
{name}`TauCeti.le_of_mul_le_laplacian_add_fderiv_le_frontier` of
{module}`TauCeti.Analysis.InnerProductSpace.Laplacian.LowerOrderMaximumPrinciple`; the remaining
statements on compact sets are deduced from it.

On the whole space $`E` there is no frontier. For a *positive* constant $`c`, a bound on the
function replaces the boundary condition: a $`C^2` subsolution of $`-\Delta + c` that is bounded
above is nonpositive, and a supersolution that is bounded below is nonnegative. These statements are
proved directly, by the second-derivative test at a maximum of the perturbation
$`f - \delta \|\cdot\|^2`.

## Main declarations

* {forward}`TauCeti.le_of_mul_le_laplacian_le_frontier`: *weak maximum principle for $`-\Delta + c`,
  $`c \ge 0`*. A continuous function that is $`C^2` on the interior with $`c \cdot f \le \Delta f`
  (a subsolution of $`-\Delta + c`) and $`c \ge 0` there is bounded by any nonnegative $`m` it
  respects on $`\operatorname{frontier}(K)`.
* {forward}`TauCeti.le_of_mul_le_laplacian_le_of_le_frontier`: *comparison principle for
  $`-\Delta + c`, $`c \ge 0`*. A subsolution $`f` and a supersolution $`g` ordered by $`f \le g` on
  $`\operatorname{frontier}(K)` stay ordered $`f \le g` on all of $`K`.
* {forward}`TauCeti.ge_of_laplacian_le_mul_ge_frontier`: the dual weak minimum principle for
  supersolutions ($`\Delta f \le c \cdot f`), bounded below by any nonpositive lower bound on the
  frontier.
* {forward}`TauCeti.abs_le_of_laplacian_eq_mul_abs_le_frontier`: a solution of
  $`-\Delta u + c u = 0` ($`\Delta f = c \cdot f`) is bounded on $`K` by any bound its absolute
  value respects on $`\operatorname{frontier}(K)`.
* {forward}`TauCeti.eqOn_of_laplacian_sub_mul_eq_of_eqOn_frontier`: *uniqueness for the Dirichlet
  problem for $`-\Delta + c`*. Two functions with the same $`\Delta \cdot - c \cdot \cdot` on the
  interior and the same boundary values agree on $`K`.
* {forward}`TauCeti.nonpos_of_mul_le_laplacian_of_bddAbove`: *maximum principle on the whole space
  for $`-\Delta + c`, $`c > 0`*. A $`C^2` subsolution on all of $`E` that is bounded above is
  nonpositive.
* {forward}`TauCeti.nonneg_of_laplacian_le_mul_of_bddBelow`: the dual minimum principle on the whole
  space: a $`C^2` supersolution of $`-\Delta + c`, $`c > 0`, that is bounded below is nonnegative.
* {forward}`TauCeti.eq_zero_of_laplacian_eq_mul_of_isBounded`: a bounded $`C^2` solution of
  $`\Delta f = c f` on all of $`E`, $`c > 0`, vanishes.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Nontrivial

variable [Nontrivial E]

/-- *Weak maximum principle for the operator $`-\Delta + c` with $`c \ge 0`.*

Let {lean}`K` be compact. If {lean}`f` is continuous on {lean}`K`, is $`C^2` on {lean}`interior K`,
and is a subsolution of $`-\Delta + c` there ({lean}`c x * f x ≤ Δ f x`) with a nonnegative
coefficient ({lean}`0 ≤ c x`), then any *nonnegative* bound {lean}`m` that {lean}`f` respects on
{lean}`frontier K` bounds {lean}`f` on all of {lean}`K`.

The nonnegativity of {lean}`m` cannot be dropped once $`c \ne 0`; it encodes the
$`\sup u \le \sup_{\partial} u^+` shape of the estimate. -/
theorem le_of_mul_le_laplacian_le_frontier {K : Set E} (hK : IsCompact K) {c f : E → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hcont : ContinuousOn f K) (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x) (hsub : ∀ ⦃x⦄, x ∈ interior K → c x * f x ≤ Δ f x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ m) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ m := by
  intro x hxK
  exact le_of_mul_le_laplacian_add_fderiv_le_frontier (b := 0) (β := 0) hK hm hcont hcd hc
    (fun _ _ => by simp) (fun y hy => by simpa using hsub hy) hbdry hxK

/-- *Comparison principle for $`-\Delta + c` with $`c \ge 0`.*

Let {lean}`K` be compact and let {lean}`f`, {lean}`g` be continuous on {lean}`K` and $`C^2` on
{lean}`interior K`, with a nonnegative coefficient {lean}`c` there. If {lean}`f` is a subsolution
and {lean}`g` a supersolution of $`-\Delta + c` ($`c \cdot f \le \Delta f` and
$`\Delta g \le c \cdot g`) and $`f \le g` on {lean}`frontier K`, then $`f \le g` on all of
{lean}`K`. This is the two-function form of {name}`le_of_mul_le_laplacian_le_frontier`. -/
theorem le_of_mul_le_laplacian_le_of_le_frontier {K : Set E} (hK : IsCompact K) {c f g : E → ℝ}
    (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hsub : ∀ ⦃x⦄, x ∈ interior K → c x * f x ≤ Δ f x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → Δ g x ≤ c x * g x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ g x) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ g x := by
  intro x hxK
  -- Bound the difference `f - g` above by `0` via the weak maximum principle for `-Δ + c`.
  have hdiff : ∀ ⦃y⦄, y ∈ K → (f - g) y ≤ 0 :=
    le_of_mul_le_laplacian_le_frontier (c := c) hK le_rfl (hfcont.sub hgcont)
      (fun y hy => (hfcd hy).sub (hgcd hy)) hc
      (fun y hy => by
        rw [(hfcd hy).laplacian_sub (hgcd hy), Pi.sub_apply, mul_sub]
        linarith [hsub hy, hsuper hy])
      (fun y hy => by
        rw [Pi.sub_apply]
        linarith [hbdry hy])
  have := hdiff hxK
  rw [Pi.sub_apply] at this
  linarith

/-- *Weak minimum principle for supersolutions of $`-\Delta + c` with $`c \ge 0`.*

The dual of {name}`le_of_mul_le_laplacian_le_frontier`: a continuous, $`C^2`, supersolution
({lean}`Δ f x ≤ c x * f x`) with a nonnegative coefficient is bounded below on {lean}`K` by any
*nonpositive* lower bound it respects on {lean}`frontier K`. -/
theorem ge_of_laplacian_le_mul_ge_frontier {K : Set E} (hK : IsCompact K) {c f : E → ℝ} {m : ℝ}
    (hm : m ≤ 0) (hcont : ContinuousOn f K) (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x) (hsuper : ∀ ⦃x⦄, x ∈ interior K → Δ f x ≤ c x * f x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → m ≤ f x) :
    ∀ ⦃x⦄, x ∈ K → m ≤ f x := by
  intro x hxK
  have hle := le_of_mul_le_laplacian_le_frontier (c := c) (f := -f) (m := -m) hK (by linarith)
    hcont.neg (fun y hy => (hcd hy).neg) hc
    (fun y hy => by
      have h1 : Δ (-f) y = -Δ f y := by rw [congrFun laplacian_neg y, Pi.neg_apply]
      rw [h1, Pi.neg_apply, mul_neg]
      linarith [hsuper hy])
    (fun y hy => by rw [Pi.neg_apply]; linarith [hbdry hy]) hxK
  rw [Pi.neg_apply] at hle
  linarith

/-- A solution of $`-\Delta u + c u = 0` ($`\Delta f = c \cdot f`) with $`c \ge 0`, continuous on a
compact set {lean}`K` and $`C^2` on its interior, is bounded on {lean}`K` by any bound {lean}`M` its
absolute value respects on {lean}`frontier K`. -/
theorem abs_le_of_laplacian_eq_mul_abs_le_frontier {K : Set E} (hK : IsCompact K) {c f : E → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hcont : ContinuousOn f K)
    (hcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hsol : ∀ ⦃x⦄, x ∈ interior K → Δ f x = c x * f x) (hbdry : ∀ ⦃x⦄, x ∈ frontier K → |f x| ≤ M) :
    ∀ ⦃x⦄, x ∈ K → |f x| ≤ M := by
  intro x hxK
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · exact ge_of_laplacian_le_mul_ge_frontier (c := c) hK (by linarith) hcont hcd hc
      (fun y hy => (hsol hy).le) (fun y hy => (abs_le.mp (hbdry hy)).1) hxK
  · exact le_of_mul_le_laplacian_le_frontier (c := c) hK hM hcont hcd hc
      (fun y hy => (hsol hy).ge) (fun y hy => (abs_le.mp (hbdry hy)).2) hxK

/-- *Uniqueness for the Dirichlet problem for $`-\Delta + c` with $`c \ge 0`.*

If {lean}`f` and {lean}`g` are continuous on a compact set {lean}`K`, $`C^2` on {lean}`interior K`
with the same source term $`\Delta \cdot - c \cdot \cdot` there (so both solve
$`-\Delta u + c u = h` for one $`h`), and agree on {lean}`frontier K`, then they agree on all of
{lean}`K`. -/
theorem eqOn_of_laplacian_sub_mul_eq_of_eqOn_frontier {K : Set E} (hK : IsCompact K)
    {c f g : E → ℝ} (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x) (hc : ∀ ⦃x⦄, x ∈ interior K → 0 ≤ c x)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → Δ f x - c x * f x = Δ g x - c x * g x)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x = g x) :
    Set.EqOn f g K := by
  intro x hxK
  have habs : |(f - g) x| ≤ 0 := by
    refine abs_le_of_laplacian_eq_mul_abs_le_frontier (c := c) (f := f - g) hK le_rfl
      (hfcont.sub hgcont) (fun y hy => (hfcd hy).sub (hgcd hy)) hc (fun y hy => ?_)
      (fun y hy => ?_) hxK
    · rw [(hfcd hy).laplacian_sub (hgcd hy), Pi.sub_apply, mul_sub]
      linarith [hlap hy]
    · rw [Pi.sub_apply, hbdry hy]
      simp
  rw [Pi.sub_apply] at habs
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

end Nontrivial

/-! ### The whole space

On all of $`E` there is no frontier. For a positive constant $`c` a one-sided bound replaces the
boundary condition: the perturbation $`f - \delta \|\cdot\|^2` attains its maximum, where the
second-derivative test bounds $`c f` by $`2 (\dim E) \delta`. -/

/-- *Maximum principle on the whole space for $`-\Delta + c`, $`c > 0`.* A $`C^2` function on all of
{lean}`E` that is bounded above and a subsolution of $`-\Delta + c` ($`c f \le \Delta f`) for a
positive constant {lean}`c` is nonpositive. -/
theorem nonpos_of_mul_le_laplacian_of_bddAbove {c : ℝ} (hc : 0 < c) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hbdd : BddAbove (Set.range f)) (hsub : ∀ x, c * f x ≤ Δ f x) (x : E) :
    f x ≤ 0 := by
  obtain ⟨M, hM⟩ := hbdd
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  -- For every `δ > 0`, `f x ≤ δ (2 n / c + ‖x‖²)`.
  have key : ∀ δ > 0, f x ≤ δ * (2 * n / c + ‖x‖ ^ 2) := by
    intro δ hδ
    set v : E → ℝ := fun y => f y + (-δ) • ‖y‖ ^ 2
    have hv : Continuous v := hf.continuous.add (by fun_prop)
    have hlim : Filter.Tendsto v (Filter.cocompact E) Filter.atBot := by
      refine Filter.tendsto_atBot_mono (fun y => ?_ : ∀ y, v y ≤ M + -δ * ‖y‖ ^ 2) ?_
      · have := hM ⟨y, rfl⟩
        simp only [v, smul_eq_mul]
        linarith
      · exact Filter.tendsto_atBot_add_const_left _ M <| Filter.Tendsto.const_mul_atTop_of_neg
          (neg_neg_of_pos hδ) <| (Filter.tendsto_pow_atTop two_ne_zero).comp
            tendsto_norm_cocompact_atTop
    obtain ⟨x₀, hx₀⟩ := hv.exists_forall_ge hlim
    have hcd : ContDiffAt ℝ 2 f x₀ := hf.contDiffAt
    have hlap := laplacian_nonpos_of_isLocalMax
      (hcd.add ((contDiff_norm_sq ℝ).contDiffAt.const_smul (-δ)))
      (Filter.Eventually.of_forall hx₀ : IsLocalMax v x₀)
    rw [laplacian_add_const_smul_norm_sq _ hcd] at hlap
    have h₀ : f x₀ ≤ 2 * n / c * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith [hsub x₀]
    have hx := hx₀ x
    simp only [v, smul_eq_mul] at hx
    nlinarith [sq_nonneg ‖x₀‖]
  refine ge_of_tendsto (?_ : Filter.Tendsto (fun δ : ℝ => δ * (2 * n / c + ‖x‖ ^ 2))
    (𝓝[>] 0) (𝓝 0)) (eventually_mem_nhdsWithin.mono key)
  have hcont : Continuous fun δ : ℝ => δ * (2 * n / c + ‖x‖ ^ 2) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- *Minimum principle on the whole space for $`-\Delta + c`, $`c > 0`.* A $`C^2` function on all of
{lean}`E` that is bounded below and a supersolution of $`-\Delta + c` ($`\Delta f \le c f`) for a
positive constant {lean}`c` is nonnegative. -/
theorem nonneg_of_laplacian_le_mul_of_bddBelow {c : ℝ} (hc : 0 < c) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f)) (hsup : ∀ x, Δ f x ≤ c * f x) (x : E) :
    0 ≤ f x := by
  have hneg : BddAbove (Set.range (-f)) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨-m, by rintro _ ⟨y, rfl⟩; simpa using hm ⟨y, rfl⟩⟩
  have := nonpos_of_mul_le_laplacian_of_bddAbove (f := -f) hc hf.neg hneg (fun y => ?_) x
  · simpa using this
  · rw [laplacian_neg, Pi.neg_apply, Pi.neg_apply, mul_neg]
    exact neg_le_neg (hsup y)

/-- *Liouville theorem for $`-\Delta + c`, $`c > 0`.* A bounded $`C^2` solution of $`\Delta f = c f`
on all of {lean}`E`, for a positive constant {lean}`c`, vanishes. -/
theorem eq_zero_of_laplacian_eq_mul_of_isBounded {c : ℝ} (hc : 0 < c) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hbdd : Bornology.IsBounded (Set.range f))
    (hsol : ∀ x, Δ f x = c * f x) : f = 0 := by
  rw [isBounded_iff_bddBelow_bddAbove] at hbdd
  ext x
  exact le_antisymm (nonpos_of_mul_le_laplacian_of_bddAbove hc hf hbdd.2 (fun y => (hsol y).ge) x)
    (nonneg_of_laplacian_le_mul_of_bddBelow hc hf hbdd.1 (fun y => (hsol y).le) x)

end TauCeti

end
