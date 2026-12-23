/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Complex.Runge.Hull
public import TauCeti.Analysis.Complex.Runge.CompactPair
public import TauCeti.Analysis.Normed.Module.Exhaustion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.Runge.Basic
import TauCeti.Analysis.Complex.Runge.SimpleFraction
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Analysis.Normed.Module.FilledIn
import TauCeti.LinearAlgebra.Complex.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# Runge's approximation theorem and holomorphic hulls

This file proves Runge's approximation theorem in its domain-relative form on open subsets
$`\Omega \subseteq \mathbb{C}`: a compact subset $`K \subseteq \Omega` admits uniform approximation
of neighbourhood-holomorphic functions by $`\Omega`-holomorphic functions if and only if
$`(\Omega, K)` is a Runge compact pair, i.e. no connected component of
{forward_lean}`(Ω \ K : Set ℂ)` is relatively compact in $`\Omega`
({forward}`TauCeti.isRungeCompactPair_iff_approximation`). Together with the explicit filled compact
exhaustions $`\operatorname{filledExhaustion}(\Omega)`
({module}`TauCeti.Analysis.Normed.Module.Exhaustion`), these equivalences provide the
compact-to-global patching step for constructing global holomorphic functions on arbitrary open
plane sets.

Building on the forward approximation theorems in {module}`TauCeti.Analysis.Complex.Runge.Basic`, we
identify {forward_lean}`TauCeti.holomorphicHull Ω K` with $`\operatorname{fillIn}(\Omega, K)`, the
union of $`K` and all relatively compact connected components of {forward_lean}`(Ω \ K : Set ℂ)` in
$`\Omega` ({forward}`TauCeti.holomorphicHull_eq_fill`), establishing
{forward_lean (ns := TauCeti)}`holomorphicHull Ω K = K ↔ IsFilledIn K Ω`. Specializing to
{forward_lean}`Ω = Set.univ` links
{forward_lean}`TauCeti.holomorphicHull Set.univ K = TauCeti.filledHull K`, polynomial convexity in
dimension one, and uniform polynomial approximation on compact sets with connected complement.

## Main results

* {forward}`IsOpen.isRungeCompactPair_holomorphicHull`,
  {forward}`IsOpen.isRungeCompactPair_filledExhaustion`, and
  {forward}`IsOpen.exists_subset_interior_and_isRungeCompactPair`: holomorphic hulls of compact
  subsets and stages of {name}`TauCeti.filledExhaustion` form Runge compact pairs with $`\Omega`,
  which absorb every compact subset of $`\Omega` into their interior.
* {forward}`TauCeti.differentiableOn_tsum_of_forall_norm_le_filledExhaustion`: a series of
  holomorphic functions whose $`k`-th term is bounded on the $`k`-th stage by a summable sequence
  has a holomorphic sum.
* {forward}`TauCeti.isRungeCompactPair_iff_approximation`: the full domain-relative Runge
  equivalence.
* {forward}`TauCeti.holomorphicHull_eq_fill` and
  {forward}`TauCeti.holomorphicHull_eq_self_iff_isFilledIn`: topological characterization of
  {forward_lean}`TauCeti.holomorphicHull Ω K` for open $`\Omega` and compact $`K \subseteq \Omega`.
* {forward}`TauCeti.isRungeCompactPair_iff_holomorphicHull_eq` and
  {forward}`TauCeti.isRungeCompactPair_iff_forall_mem_sdiff_exists_differentiableOn_norm_lt_one_lt`:
  holomorphic-hull and strict point-separation criteria for Runge compact pairs.
* {forward}`TauCeti.holomorphicHull_univ_eq_filledHull`,
  {forward}`IsCompact.isPolynomiallyConvex_image_const_iff_isConnected_compl`, and
  {forward}`IsCompact.isConnected_compl_iff_forall_differentiableOn_exists_polynomial_norm_sub_lt`:
  specialization to {forward_lean}`Ω = Set.univ` and the polynomial Runge theorem on $`\mathbb{C}`.

## References

* A. Rainer, _Advanced Complex Analysis_, §11 (Theorem 11.1, Lemma 11.3, Theorem 11.7).
* L. Hörmander, _An Introduction to Complex Analysis in Several Variables_, 3rd ed.,
  Theorems 1.3.1 and 1.3.9.
* W. Rudin, _Real and Complex Analysis_, 3rd ed., Theorem 13.5.
-/

public section

open Filter Metric Polynomial Set
open scoped NNReal Topology

namespace TauCeti

/-- For an open set $`\Omega \subseteq \mathbb{C}` and compact $`K \subseteq \Omega`,
{lean}`holomorphicHull Ω K` forms a Runge compact pair with {lean}`Ω`. -/
theorem _root_.IsOpen.isRungeCompactPair_holomorphicHull {Ω K : Set ℂ} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IsRungeCompactPair Ω (holomorphicHull Ω K) :=
  isRungeCompactPair_iff.mpr
    ⟨hΩ, hK.holomorphicHull hKΩ, holomorphicHull_subset_left Ω K, hΩ.isFilledIn_holomorphicHull K⟩

/-- Every stage of {lean}`TauCeti.filledExhaustion Ω` forms a Runge compact pair with an open
$`\Omega \subseteq \mathbb{C}`. -/
theorem _root_.IsOpen.isRungeCompactPair_filledExhaustion {Ω : Set ℂ} (hΩ : IsOpen Ω) (n : ℕ) :
    IsRungeCompactPair Ω (filledExhaustion Ω n) :=
  isRungeCompactPair_iff.mpr
    ⟨hΩ, isCompact_filledExhaustion Ω n, filledExhaustion_subset Ω n,
      hΩ.isFilledIn_filledExhaustion n⟩

/-- Every compact subset {lean}`K` of an open plane set {lean}`Ω` lies inside the interior of a
compact $`L` forming a Runge compact pair $`(\Omega, L)`. -/
theorem _root_.IsOpen.exists_subset_interior_and_isRungeCompactPair {Ω K : Set ℂ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ L, K ⊆ interior L ∧ IsRungeCompactPair Ω L := by
  obtain ⟨n, hn⟩ := hΩ.exists_subset_interior_filledExhaustion hK hKΩ
  exact ⟨filledExhaustion Ω n, hn, hΩ.isRungeCompactPair_filledExhaustion n⟩

/-! ### Domain-relative Runge theorem and holomorphic hulls -/

/-- A series of functions holomorphic on an open set $`Y \subseteq \Omega`, whose $`k`-th term is
bounded by $`u(k)` on the stage $`\operatorname{filledExhaustion}(\Omega, k)` for a summable
{lean}`u`, has a holomorphic sum on {lean}`Y`: each compact subset of {lean}`Y` lies in all but
finitely many stages, so the series converges locally uniformly on {lean}`Y`. This is how Runge
corrections chosen stage by stage sum to a holomorphic function. -/
theorem differentiableOn_tsum_of_forall_norm_le_filledExhaustion {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {Ω Y : Set ℂ} (hY : IsOpen Y)
    (hYΩ : Y ⊆ Ω) {t : ℕ → ℂ → F} {u : ℕ → ℝ} (hu : Summable u)
    (ht : ∀ k, DifferentiableOn ℂ (t k) Y)
    (hb : ∀ k, ∀ z ∈ filledExhaustion Ω k, ‖t k z‖ ≤ u k) :
    DifferentiableOn ℂ (fun z ↦ ∑' k, t k z) Y := by
  refine SummableLocallyUniformlyOn.differentiableOn hY
    (.of_locally_bounded_eventually hY fun K hKY hK ↦ ?_)
    fun k z hz ↦ (ht k).differentiableAt (hY.mem_nhds hz)
  obtain ⟨j, hj⟩ := hK.exists_subset_interior_filledExhaustion
    (hKY.trans (hY.subset_interior_iff.2 hYΩ))
  refine ⟨u, hu, ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop j] with k hk z hz
  exact hb k z (filledExhaustion_mono hk (interior_subset (hj hz)))

/-- *Runge's approximation theorem* (domain-relative form): for compact $`K \subseteq \Omega` with
$`\Omega \subseteq \mathbb{C}` open, {lean}`IsRungeCompactPair Ω K` holds if and only if every
function holomorphic on an open neighbourhood $`U \supseteq K` can be uniformly approximated on
{lean}`K` by functions holomorphic on {lean}`Ω`. -/
theorem isRungeCompactPair_iff_approximation {Ω K : Set ℂ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IsRungeCompactPair Ω K ↔
      ∀ U : Set ℂ, IsOpen U → K ⊆ U →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
        ∀ ε > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Ω ∧
          ∀ z ∈ K, ‖f z - g z‖ < ε := by
  refine ⟨fun hRunge U hU hKU f hf ε hε =>
    hRunge.isFilledIn.exists_differentiableOn_norm_sub_lt
      hRunge.isCompact hRunge.subset hU hKU hf hε,
    fun happrox => ?_⟩
  refine isRungeCompactPair_iff.mpr ⟨hΩ, hK, hKΩ,
    isFilledIn_of_forall_exists_differentiableOn_norm_inv_sub_lt hΩ fun a ha ↦
      happrox {a}ᶜ isOpen_compl_singleton (fun z hz hza ↦ ha.2 (hza ▸ hz)) _
        ((differentiableOn_id.sub_const a).inv fun _ hz ↦ sub_ne_zero.2 hz)⟩

/-- For an open set $`\Omega \subseteq \mathbb{C}` and a compact subset $`K \subseteq \Omega`,
{lean}`holomorphicHull Ω K` coincides with {lean}`TauCeti.fillIn Ω K`, the union of {lean}`K` and
all connected components of {lean}`Ω \ K` whose closures are compact subsets of {lean}`Ω`. -/
theorem holomorphicHull_eq_fill {Ω K : Set ℂ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    holomorphicHull Ω K = fillIn Ω K := by
  refine Subset.antisymm (fun z hz => ?_)
    (hΩ.fillIn_subset_holomorphicHull hKΩ)
  set Ktilde : Set ℂ := fillIn Ω K
  by_contra hzKt
  -- Step 1: Adjoin `z ∉ Ktilde` to the filled compact set `Ktilde`, preserving Runge's condition.
  have hKt_cpt : IsCompact Ktilde := hK.fillIn hΩ
  have hRunge₁ : IsRungeCompactPair Ω (insert z Ktilde) :=
    isRungeCompactPair_iff.mpr ⟨hΩ, hKt_cpt.insert z,
      insert_subset_iff.mpr ⟨holomorphicHull_subset_left _ _ hz, fillIn_subset hKΩ⟩,
      (isFilledIn_fillIn Ω K).insert Complex.one_lt_rank_real_complex (hΩ.sdiff hKt_cpt.isClosed) z⟩
  -- Step 2: Separate `z` from `Ktilde` by a `0`/`1` function on disjoint open sets.
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hKt_cpt.isClosed.isOpen_compl z hzKt
  set r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  let U₁ : Set ℂ := (closedBall z r')ᶜ
  let U₂ : Set ℂ := ball z r'
  have hU₁ : IsOpen U₁ := isClosed_closedBall.isOpen_compl
  have hKtU₁ : Ktilde ⊆ U₁ := fun w hwK hw_cb =>
    hr_ball (closedBall_subset_ball (half_lt_self hr) hw_cb) hwK
  have hdisj : Disjoint U₁ U₂ :=
    disjoint_left.mpr fun _ hw1 hw2 => hw1 (ball_subset_closedBall hw2)
  classical
  let f : ℂ → ℂ := fun w => if w ∈ U₁ then 0 else 1
  have hf_diff : DifferentiableOn ℂ f (U₁ ∪ U₂) :=
    ((differentiableOn_const 0).congr fun _ hw => by simp [f, hw]).union_of_isOpen
      ((differentiableOn_const 1).congr fun _ hw => by simp [f, hdisj.notMem_of_mem_right hw])
      hU₁ isOpen_ball
  -- Step 3: Approximate `f` on `insert z Ktilde` via Runge and contradict the hull bound at `z`.
  obtain ⟨g, hg_diff, hg_lt⟩ :=
    hRunge₁.isFilledIn.exists_differentiableOn_norm_sub_lt hRunge₁.isCompact hRunge₁.subset
      (hU₁.union isOpen_ball)
      (insert_subset_iff.mpr ⟨Or.inr (mem_ball_self hr'), hKtU₁.trans subset_union_left⟩)
      hf_diff (by norm_num : (0 : ℝ) < 1 / 3)
  have hgK : ∀ w ∈ K, ‖g w‖ ≤ (1 / 3 : ℝ) := fun w hwK => by
    have hwKt : w ∈ Ktilde := (fillIn Ω).le_closure K hwK
    have hlt := hg_lt w (mem_insert_of_mem z hwKt)
    have hfw : f w = 0 := by simp [f, hKtU₁ hwKt]
    rw [hfw, zero_sub, norm_neg] at hlt
    exact hlt.le
  have hgz := norm_le_of_mem_holomorphicHull hz hg_diff hgK
  have hgz1 := hg_lt z (mem_insert z Ktilde)
  have hfz : f z = 1 := by simp [f, hdisj.notMem_of_mem_right (mem_ball_self hr')]
  rw [hfz] at hgz1
  have htri : (1 : ℝ) ≤ ‖(1 : ℂ) - g z‖ + ‖g z‖ := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le ((1 : ℂ) - g z) (g z)
  linarith

/-- For compact $`K \subseteq \Omega` with {lean}`Ω` open, {lean}`holomorphicHull Ω K = K` if and
only if {lean}`K` is filled in {lean}`Ω`. -/
theorem holomorphicHull_eq_self_iff_isFilledIn {Ω K : Set ℂ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    holomorphicHull Ω K = K ↔ IsFilledIn K Ω := by
  rw [holomorphicHull_eq_fill hΩ hK hKΩ, fillIn_eq_self_iff_isFilledIn]

/-- For an open set $`\Omega \subseteq \mathbb{C}` and a compact set $`K \subseteq \mathbb{C}`,
{lean}`IsRungeCompactPair Ω K` holds if and only if {lean}`holomorphicHull Ω K = K`. -/
theorem isRungeCompactPair_iff_holomorphicHull_eq {Ω K : Set ℂ}
    (hΩ : IsOpen Ω) (hK : IsCompact K) :
    IsRungeCompactPair Ω K ↔ holomorphicHull Ω K = K := by
  refine ⟨fun h => (holomorphicHull_eq_self_iff_isFilledIn hΩ hK h.subset).mpr h.isFilledIn,
    fun h => ?_⟩
  have hKΩ : K ⊆ Ω := h ▸ holomorphicHull_subset_left Ω K
  exact isRungeCompactPair_iff.mpr ⟨hΩ, hK, hKΩ,
    (holomorphicHull_eq_self_iff_isFilledIn hΩ hK hKΩ).mp h⟩

/-- Point-separation criterion for Runge compact pairs: for an open set
$`\Omega \subseteq \mathbb{C}` and a compact subset $`K \subseteq \Omega`,
{lean}`IsRungeCompactPair Ω K` holds if and only if every $`z \in \Omega \setminus K` is strictly
separated from {lean}`K` by an {lean}`Ω`-holomorphic function of modulus $`< 1` on {lean}`K` and
$`> 1` at $`z`. -/
theorem isRungeCompactPair_iff_forall_mem_sdiff_exists_differentiableOn_norm_lt_one_lt
    {Ω K : Set ℂ} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    IsRungeCompactPair Ω K ↔
      ∀ z ∈ Ω \ K, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f Ω ∧ (∀ w ∈ K, ‖f w‖ < 1) ∧ 1 < ‖f z‖ := by
  rw [isRungeCompactPair_iff_holomorphicHull_eq hΩ hK,
    holomorphicHull_eq_self_iff_forall_mem_sdiff_exists_differentiableOn_norm_lt_one_lt hKΩ]

/-- Every stage of {lean}`TauCeti.filledExhaustion Ω` equals its own holomorphic hull in {lean}`Ω`.
-/
@[simp]
theorem holomorphicHull_filledExhaustion {Ω : Set ℂ} (hΩ : IsOpen Ω) (n : ℕ) :
    holomorphicHull Ω (filledExhaustion Ω n) = filledExhaustion Ω n :=
  (isRungeCompactPair_iff_holomorphicHull_eq hΩ (isCompact_filledExhaustion Ω n)).mp
    (hΩ.isRungeCompactPair_filledExhaustion n)

/-- For compact $`K \subseteq \mathbb{C}`, the entire holomorphic hull
{lean}`holomorphicHull Set.univ K` equals the topological filled hull {lean}`TauCeti.filledHull K`.
-/
theorem holomorphicHull_univ_eq_filledHull {K : Set ℂ} (hK : IsCompact K) :
    holomorphicHull Set.univ K = filledHull K := by
  rw [holomorphicHull_eq_fill isOpen_univ hK (subset_univ K), fillIn_univ]

/-- For compact $`K \subseteq \mathbb{C}` and any nonempty index type {lean}`ι`,
{lean}`Function.const ι '' K` is polynomially convex if and only if $`K^c` is connected. -/
theorem _root_.IsCompact.isPolynomiallyConvex_image_const_iff_isConnected_compl
    {ι : Type*} [Nonempty ι] {K : Set ℂ} (hK : IsCompact K) :
    IsPolynomiallyConvex (Function.const ι '' K) ↔ IsConnected Kᶜ := by
  rw [← hK.isBounded.holomorphicHull_univ_eq_self_iff_isPolynomiallyConvex,
    holomorphicHull_univ_eq_filledHull hK,
    filledHull_eq_self_iff_isConnected_compl Complex.one_lt_rank_real_complex hK.isBounded]

/-- *Polynomial Runge theorem*: a compact set $`K \subseteq \mathbb{C}` has connected complement
$`K^c` if and only if every holomorphic function on an open neighbourhood $`U \supseteq K` can be
approximated uniformly on {lean}`K` by polynomials $`p` in {lean}`Polynomial ℂ`. -/
theorem _root_.IsCompact.isConnected_compl_iff_forall_differentiableOn_exists_polynomial_norm_sub_lt
    {K : Set ℂ} (hK : IsCompact K) :
    IsConnected Kᶜ ↔
      ∀ U : Set ℂ, IsOpen U → K ⊆ U →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
        ∀ ε > 0, ∃ p : Polynomial ℂ, ∀ z ∈ K, ‖f z - p.eval z‖ < ε := by
  rw [← filledHull_eq_self_iff_isConnected_compl Complex.one_lt_rank_real_complex hK.isBounded,
    ← isFilledIn_univ_iff hK.isClosed]
  refine ⟨fun hfill U hU hKU f hf ε hε =>
    hfill.exists_polynomial_norm_sub_lt hK hU hKU hf hε, fun h => ?_⟩
  exact ((isRungeCompactPair_iff_approximation isOpen_univ hK (subset_univ K)).mpr
    fun U hU hKU f hf ε hε =>
      let ⟨p, hp⟩ := h U hU hKU f hf ε hε
      ⟨fun z => p.eval z, p.differentiable.differentiableOn, hp⟩).isFilledIn

end TauCeti
