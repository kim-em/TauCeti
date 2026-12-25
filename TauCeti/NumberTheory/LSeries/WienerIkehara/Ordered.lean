/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.WienerIkehara.Variants
import TauCeti.Analysis.Convex.Cone.PositiveDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The Wiener--Ikehara theorem for coefficients in an ordered vector space

Let $`E` be a finite-dimensional real normed space with a partial order compatible with its module
structure and a closed positive cone; for instance $`\iota \to \mathbb{R}` with the coordinatewise
order for a finite type $`\iota`, or any finite-dimensional ordered real normed algebra with closed
positive cone. For coefficients $`a n \in E` that are eventually nonnegative, this file deduces the
asymptotic $`x^{-1} \sum_{1 \le n \le x} a n \to \kappa` in $`E` from the scalar theorem
{name}`TauCeti.LSeries.wienerIkehara_of_eventually_nonneg`.

Mathlib's {name}`LSeries` has complex coefficients, so the analytic input is stated one monotone
continuous linear functional $`\varphi i` at a time, for a family whose span contains every monotone
continuous linear functional (for $`\iota \to \mathbb{R}`, the coordinate projections): the real
coefficients $`\varphi i (a n)` are eventually nonnegative, and their Dirichlet series, less
$`\varphi i \kappa / (s - 1)`, is required to extend continuously to $`\operatorname{Re} s \ge 1`.
The scalar theorem then gives the asymptotic for every $`\varphi i (a n)`, and by linearity for
every functional in their span. Monotone continuous functionals separate the points of $`E` because
its positive cone is closed ({name}`TauCeti.eq_iff_forall_monotone_dual_eq`, a consequence of
Farkas' lemma), so evaluation at them is an injective linear map from the finite-dimensional space
$`E`, hence a closed embedding, and the scalar limits assemble to the limit in $`E`
({name}`TauCeti.tendsto_iff_forall_monotone_dual`).

Finite dimensionality is what turns convergence against each functional into convergence in $`E`.
Closedness of the positive cone is what makes the monotone functionals separate points: for the
lexicographic order on $`\mathbb{R}^2`, whose positive cone is not closed, the monotone continuous
linear functionals are the nonnegative multiples of the first coordinate, so the hypotheses say
nothing about the second coordinates of the $`a n`.

## Main results

* {forward}`TauCeti.LSeries.wienerIkehara_of_forall_monotone_dual`: the Wiener--Ikehara theorem for
  eventually nonnegative coefficients in a finite-dimensional ordered real normed space with
  closed positive cone.

## References

* J. Korevaar, _Tauberian Theory: A Century of Developments_, Chapter III.
-/

public section

open Filter Topology

namespace TauCeti.LSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [OrderClosedTopology E]

/-- *The Wiener--Ikehara theorem for coefficients in an ordered vector space.* Let {lean}`E` be a
finite-dimensional ordered real normed space with closed positive cone, and let $`a n \in E` satisfy
$`0 \le a n` for all large $`n`. Let $`\varphi i` be a family of monotone continuous linear
functionals on {lean}`E` whose span contains every monotone continuous linear functional. Suppose
that for each $`i`, the Dirichlet series of the real coefficients $`\varphi i (a n)` has sum $`F s`
on $`\operatorname{Re} s > 1` and there is a function $`G` continuous on
$`\operatorname{Re} s \ge 1` with $`G s = F s - \varphi i \kappa / (s - 1)` on
$`\operatorname{Re} s > 1`. Then $`x^{-1} \sum_{1 \le n \le x} a n \to \kappa` in {lean}`E` as
$`x \to \infty`.

For $`E = \iota \to \mathbb{R}` one may take the coordinate projections, for $`E = \mathbb{R}` the
identity alone, and in general all monotone continuous linear functionals. -/
theorem wienerIkehara_of_forall_monotone_dual {ι : Type*} {φ : ι → StrongDual ℝ E}
    (hφ : ∀ i, Monotone (φ i))
    (hspan : ∀ ψ : StrongDual ℝ E, Monotone ψ → ψ ∈ Submodule.span ℝ (Set.range φ))
    {a : ℕ → E} {κ : E} (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    (hFG : ∀ i, ∃ F G : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (φ i (a n) : ℂ)) s (F s)) ∧
      ContinuousOn G {s : ℂ | 1 ≤ s.re} ∧ ∀ s : ℂ, 1 < s.re → G s = F s - φ i κ / (s - 1)) :
    Tendsto (fun x : ℝ ↦ x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) atTop (𝓝 κ) := by
  -- Against each `φ i` this is the scalar theorem for the coefficients `φ i (a n)`.
  have hi (i : ι) : Tendsto (fun x : ℝ ↦ φ i (x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)) atTop
      (𝓝 (φ i κ)) := by
    obtain ⟨F, G, hF, hG, hGF⟩ := hFG i
    have hφa : ∀ᶠ n in atTop, 0 ≤ φ i (a n) :=
      ha.mono fun n hn ↦ (monotone_iff_map_nonneg (φ i)).1 (hφ i) _ hn
    have key (x : ℝ) : φ i (x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) =
        x⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, φ i (a n) := by
      rw [map_smul, map_sum, smul_eq_mul]
    simpa only [key] using wienerIkehara_of_eventually_nonneg hφa hF hG hGF
  -- These limits are linear in the functional, so they hold on the span of the `φ i`.
  have hspan' (ψ : StrongDual ℝ E) (hψ : ψ ∈ Submodule.span ℝ (Set.range φ)) :
      Tendsto (fun x : ℝ ↦ ψ (x⁻¹ • ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n)) atTop (𝓝 (ψ κ)) := by
    induction hψ using Submodule.span_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hi i
    | zero => simpa only [zero_apply] using tendsto_const_nhds
    | add ψ₁ ψ₂ _ _ h₁ h₂ => simpa only [add_apply] using h₁.add h₂
    | smul c ψ _ h =>
      simpa only [smul_apply, smul_eq_mul] using h.const_mul c
  -- The span contains the monotone functionals, which detect convergence in `E`.
  exact tendsto_iff_forall_monotone_dual.2 fun ψ hψ ↦ hspan' ψ (hspan ψ hψ)

end TauCeti.LSeries
