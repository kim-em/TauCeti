/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.AbsRpow
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.HeatEquation
public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Solvability
import scripts.DocRoles

set_option doc.verso true

/-!
# The initial datum $`|x|^{3+\beta}`: the data space of the Cauchy problem is sharp

For every order $`k` and $`0 < \alpha < 1`, the heat equation has an isomorphism
$`u \mapsto (\partial_t u - \Delta u, u(\cdot, 0))` from $`C_{\mathrm{par},b}^{k+2+\alpha}` onto
$`C_{\mathrm{par},b}^{k+\alpha} \times C_b^{k+2,\alpha}`
({name}`TauCeti.ParabolicCkHolderSpace.heatInitialDataCLE`), and so does every uniformly parabolic
equation with coefficients in $`C_{\mathrm{par},b}^{k+\alpha}`
({name}`TauCeti.ParabolicCkHolderSpace.euclideanInitialDataCLE`). This file first shows on the line,
at order $`k = 1`, that the initial datum cannot be taken in a larger space than $`C_b^{3,\alpha}`,
and then the same at every order for every uniformly parabolic operator.

Let $`0 < \beta < \alpha` and let $`\chi` be a $`C^4` cutoff with compact support. The datum
$`u_0(x) = \chi(x) |x|^{3+\beta}` has third derivative
$`(3 + \beta)(2 + \beta)(1 + \beta) \operatorname{sign}(x) |x|^\beta` near the origin wherever
$`\chi = 1` there, which is $`\beta`-Hölder but not $`\alpha`-Hölder at $`0`. So

* $`u_0 \in C_b^{3,\beta}` for $`\beta \le 1`
  ({name}`TauCeti.exists_ckHolderSpace_coe_eq_mul_abs_rpow` at $`k = 3`, in
  {module}`TauCeti.Analysis.Holder.AbsRpow`);
* no element of $`C_b^{3,\alpha}` agrees with $`|x|^{3+\beta}` near $`0`
  ({name}`TauCeti.not_exists_ckHolderSpace_coe_eq_of_eventuallyEq_abs_rpow`, ibid.);
* hence no map in $`C_{\mathrm{par},b}^{3+\alpha}` has such a time slice
  ({forward}`TauCeti.not_exists_parabolicCkHolderSpace_slabMk_eq_of_eventuallyEq_abs_rpow`), since
  the slices of a map of order $`3 + \alpha` lie in $`C_b^{3,\alpha}`;
* the solution of the heat equation with datum $`u_0` lies in $`C_{\mathrm{par},b}^{3+\beta}` but
  not in $`C_{\mathrm{par},b}^{3+\alpha}`
  ({forward}`TauCeti.exists_heatInitialDataL_fst_eq_zero_and_not_exists_parabolicCkHolderSpace_coe_eq`).

Thus the solution is no more regular than its datum, and the order-one isomorphism at exponent
$`\alpha` does not extend to data in $`C_b^{3,\beta}`.

## Every order and every uniformly parabolic operator

On $`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` and a time slab
$`\mathbb{R}^n \times [0, T]`, the initial-data isomorphism of order $`k`
({name}`TauCeti.ParabolicCkHolderSpace.euclideanInitialDataCLE`) solves

$`P u = f`, $`u(\cdot, 0) = g`,
$`P u = \partial_t u - a^{ij} \partial_i \partial_j u - b^i \partial_i u - c u`,

for $`f \in C_{\mathrm{par},b}^{k+\alpha}` and $`g \in C_b^{k+2,\alpha}` with a solution in
$`C_{\mathrm{par},b}^{k+2+\alpha}`. The Hölder exponent of the initial datum cannot be lowered here
either, even at the price of one more derivative. Let $`0 < \beta < \alpha < 1` and let $`g` be the
power $`|x_i|^{k + 3 + \beta}` of one coordinate, cut off away from the hyperplane $`x_i = 0`. Then:

* the datum $`g` constructed by {name}`TauCeti.exists_ckHolderSpace_eq_abs_rpow_comp_succ` lies in
  $`C_b^{k+3,\beta}` and, as the same function, in $`C_b^{k+2,\alpha}`, so the isomorphism of order
  $`k` applies and gives a solution $`u \in C_{\mathrm{par},b}^{k+2+\alpha}`;
* $`g` does not lie in $`C_b^{k+3,\alpha}`
  ({name}`TauCeti.not_exists_ckHolderSpace_eq_abs_rpow_comp`), so the isomorphism of order $`k + 1`
  does not apply;
* and $`u` does not lie in $`C_{\mathrm{par},b}^{k+3+\alpha}`, for any coefficients and any forcing
  ({forward}`TauCeti.ParabolicCkHolderSpace.not_exists_eq_euclideanInitialDataCLE_symm_of_eq_abs_rpow`).

The obstruction is the initial trace: every element of $`C_{\mathrm{par},b}^{k+\alpha}` restricts at
every time to an element of $`C_b^{k,\alpha}`
({name}`TauCeti.ParabolicCkHolderSpace.spatialTraceL`), while $`|\mathcal{l} x|^{k + \beta}` agrees
near $`\mathcal{l} = 0` with no element of $`C_b^{k,\alpha}` when $`\beta < \alpha`
({forward}`TauCeti.ParabolicCkHolderSpace.not_exists_eq_abs_rpow_comp`).

For $`k = 0`, the heat equation and $`\iota` with one element, this gives the same conclusion as the
order-one statement on the line above, $`u \notin C_{\mathrm{par},b}^{3+\alpha}`, but for the
order-zero solution at exponent $`\alpha`, where the theorem above uses the order-one solution at
exponent $`\beta`.

## References

* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 4
  (the heat equation in parabolic Hölder spaces).
* N. V. Krylov, _Lectures on elliptic and parabolic equations in Hölder spaces_, AMS, 1996,
  Chapter 8.
-/

public section

namespace TauCeti

open Filter Metric Set Topology ParabolicSpaceTime
open scoped NNReal

/-! ### Parabolic Hölder maps and the heat equation -/

/-- *No map of order $`3 + \alpha` has a slice $`|x|^{3+\beta}`.* For $`0 < \beta < \alpha`, no map
in $`C_{\mathrm{par},b}^{3+\alpha}(\mathbb{R} \times [a, b])` has, at any time {lean}`t`, a spatial
slice that agrees with $`|x|^{3+\beta}` near $`0`, since every slice lies in $`C_b^{3,\alpha}`. -/
theorem not_exists_parabolicCkHolderSpace_slabMk_eq_of_eventuallyEq_abs_rpow {β α : ℝ≥0}
    (hβ : 0 < β) (hβα : β < α) {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : g =ᶠ[𝓝 0] fun x ↦ |x| ^ (3 + (β : ℝ))) (t : Icc a b) :
    ¬ ∃ v : ParabolicCkHolderSpace 3 α ℝ ℝ hab, ∀ x, v (slabMk x t) = g x := by
  rintro ⟨v, hv⟩
  exact not_exists_ckHolderSpace_coe_eq_of_eventuallyEq_abs_rpow 3 hβ hβα
    (by simpa only [Nat.cast_ofNat] using hg)
    ⟨ParabolicCkHolderSpace.spatialTraceL t v,
      funext fun x ↦ by rw [ParabolicCkHolderSpace.spatialTraceL_apply, hv]⟩

/-- *The data space of the order-one Cauchy problem is sharp.* Let $`0 < \beta < 1`,
$`\beta < \alpha`, $`T > 0`, and let {lean}`χ` be a compactly supported $`C^4` function on the line
equal to $`1` near $`0`. The heat equation $`\partial_t u - u'' = 0` on $`\mathbb{R} \times [0, T]`
with initial datum $`\chi(x) |x|^{3+\beta}`, which lies in $`C_b^{3,\beta}` but not in
$`C_b^{3,\alpha}`, has a solution $`u` in $`C_{\mathrm{par},b}^{3+\beta}`, and no map in
$`C_{\mathrm{par},b}^{3+\alpha}` has the values of $`u`. -/
theorem exists_heatInitialDataL_fst_eq_zero_and_not_exists_parabolicCkHolderSpace_coe_eq
    {β α T : ℝ≥0} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hβα : β < α) (hT : (0 : ℝ) < T)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 4 χ) (hχc : HasCompactSupport χ) (hχ₁ : χ =ᶠ[𝓝 0] 1) :
    ∃ u : ParabolicCkHolderSpace 3 β ℝ ℝ hT,
      (ParabolicCkHolderSpace.heatInitialDataL 1 hβ₁.le hT u).1 = 0 ∧
      (∀ x, u (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩) = χ x * |x| ^ (3 + (β : ℝ))) ∧
      ¬ ∃ v : ParabolicCkHolderSpace 3 α ℝ ℝ hT, ⇑v = ⇑u := by
  obtain ⟨g, hg⟩ := exists_ckHolderSpace_coe_eq_mul_abs_rpow 3 hβ₀ hβ₁.le hχ hχc
  have hu := ParabolicCkHolderSpace.heatInitialDataL_heatSolutionL (k := 1) (hT := hT) hβ₀ hβ₁
    (0, g)
  set u := ParabolicCkHolderSpace.heatSolutionL 1 hβ₀ hβ₁ hT (0, g)
  have htrace (x : ℝ) : u (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩) = χ x * |x| ^ (3 + (β : ℝ)) := by
    have h := congrArg (fun d ↦ d.2 x) hu
    simp only [ParabolicCkHolderSpace.heatInitialDataL_snd,
      ParabolicCkHolderSpace.spatialTraceL_apply] at h
    rw [h, hg, Nat.cast_ofNat]
  refine ⟨u, by rw [hu], htrace, fun ⟨v, hv⟩ ↦ ?_⟩
  refine not_exists_parabolicCkHolderSpace_slabMk_eq_of_eventuallyEq_abs_rpow hβ₀ hβα hT
    (g := fun x ↦ χ x * |x| ^ (3 + (β : ℝ))) ?_ ⟨0, left_mem_Icc.2 hT.le⟩
    ⟨v, fun x ↦ by rw [hv, htrace]⟩
  filter_upwards [hχ₁] with x hx
  simp [hx]

/-! ### Every order -/

namespace ParabolicCkHolderSpace

/-- *No parabolic Hölder map of order {lean}`k` has $`|\mathcal{l} x|^{k + \beta}` as a time slice,
for $`\beta < \alpha`.* For $`0 < \beta < \alpha`, a nonzero continuous linear functional {lean}`ℓ`
and any time {lean}`t` of the slab, no element of $`C_{\mathrm{par},b}^{k+\alpha}(E \times [a, b])`
equals $`|\mathcal{l} x|^{k + \beta}` at time {lean}`t` wherever $`|\mathcal{l} x| < 1`: its slice
at time {lean}`t` lies in $`C_b^{k,\alpha}(E)`. -/
theorem not_exists_eq_abs_rpow_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {α β : ℝ≥0} {a b : ℝ} {hab : a < b} (hβ0 : 0 < β) (hβα : β < α) {ℓ : E →L[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) (t : Icc a b) :
    ¬ ∃ u : ParabolicCkHolderSpace k α E ℝ hab,
      ∀ x, |ℓ x| < 1 → u (slabMk x t) = |ℓ x| ^ ((k : ℝ) + β) := by
  rintro ⟨u, hu⟩
  exact not_exists_ckHolderSpace_eq_abs_rpow_comp k hβ0 hβα hℓ
    ⟨spatialTraceL t u, fun x hx ↦ by rw [spatialTraceL_apply]; exact hu x hx⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {α β T : ℝ≥0} {hT : (0 : ℝ) < T}

/-- *The solution of the Cauchy problem gains no regularity from a better datum of lower Hölder
exponent.* Let $`0 < \beta < \alpha < 1`, let the coefficients and the forcing have order {lean}`k`,
and let the initial datum $`g \in C_b^{k+2,\alpha}` equal $`|x_i|^{k + 3 + \beta}` wherever
$`|x_i| < 1`. Then the solution $`u \in C_{\mathrm{par},b}^{k+2+\alpha}` of $`P u = f`,
$`u(\cdot, 0) = g` does not lie in $`C_{\mathrm{par},b}^{k+3+\alpha}`. Such data exist:
{name}`TauCeti.exists_ckHolderSpace_eq_abs_rpow_comp_succ` constructs one that, as the same
function, also lies in $`C_b^{k+3,\beta}`. That higher membership is a property of the constructed
datum; the hypothesis here only asks {lean}`g` to match the power where $`|x_i| < 1`. -/
theorem not_exists_eq_euclideanInitialDataCLE_symm_of_eq_abs_rpow (hα₀ : 0 < α)
    (hα₁ : α < 1) (a : ι → ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    (b : ι → ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    (c : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ ι) ℝ hT)
    {g : CkHolderSpace (k + 2) α (EuclideanSpace ℝ ι) ℝ} (hβ0 : 0 < β) (hβα : β < α) (i : ι)
    (hg : ∀ x : EuclideanSpace ℝ ι, |x i| < 1 → g x = |x i| ^ (((k + 3 : ℕ) : ℝ) + β)) :
    ¬ ∃ v : ParabolicCkHolderSpace (k + 3) α (EuclideanSpace ℝ ι) ℝ hT,
      ∀ p, v p = (euclideanInitialDataCLE hα₀ hα₁ a b c ha).symm (f, g) p := by
  rintro ⟨v, hv⟩
  have hproj : EuclideanSpace.proj (𝕜 := ℝ) i ≠ 0 := fun h ↦ by
    simpa using congrArg (fun e ↦ e (EuclideanSpace.single i 1)) h
  refine not_exists_eq_abs_rpow_comp hβ0 hβα hproj ⟨0, left_mem_Icc.2 hT.le⟩ ⟨v, fun x hx ↦ ?_⟩
  have htrace := spatialTraceL_euclideanInitialDataCLE_symm_apply hα₀ hα₁ a b c ha (f, g)
  rw [hv, ← spatialTraceL_apply, htrace]
  exact hg x hx

end ParabolicCkHolderSpace

end TauCeti
