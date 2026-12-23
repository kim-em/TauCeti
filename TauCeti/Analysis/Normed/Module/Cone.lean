/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Cone.InfDist
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Topology.Algebra.Module.Cone
import TauCeti.Topology.MetricSpace.CoboundedImage
import scripts.DocRoles

set_option doc.verso true

/-!
# Rapid decay in conic neighbourhoods

Let $`\Gamma` be an open subset of a real normed space which is closed under multiplication by
positive reals, such as an open cone of frequencies in microlocal analysis. Every $`\xi \in \Gamma`
lies in a smaller open cone $`\Gamma'` which stays inside $`\Gamma` after perturbations proportional
to the size of the frequency: for some $`c > 0`, the closed ball of radius $`c \|\eta\|` about every
$`\eta \in \Gamma'` lies in $`\Gamma`. Take $`\Gamma'` to be the cone over a small ball about
$`\xi`. Such a $`\Gamma'` can also be chosen inside a closed cone $`F` whose nonzero elements lie in
$`\Gamma`: the cones over a small open and the concentric closed ball of directions.

This is the geometric input to the localization of rapid decay in cones. If $`F` grows at most
polynomially and decays rapidly on $`\Gamma`, and the coefficients $`a(i)` decay rapidly in
$`\|v i\|`, then the superposition $`\sum_i a(i) \cdot F(\eta - v(i))` decays rapidly on $`\Gamma'`:
the shifts with $`\|v i\| \le c \|\eta\|` evaluate $`F` at points of $`\Gamma` of size comparable to
$`\|\eta\|`, and the remaining shifts have $`\|v i\|` comparable to $`\|\eta\|`, where the decay of
the coefficients wins. Applied to the Fourier coefficients of a smooth function, this shows that
rapid decay of a localized Fourier transform in a cone survives multiplication of the cutoff by a
smooth function.

Rapid decay in a cone also survives multiplication by a function of polynomial growth in other
variables: if $`g` decays rapidly on a cone around $`a \zeta_0 \ne 0`, then
$`g(a \zeta) \, h(b \zeta)` decays rapidly on the cone of those $`\zeta` with $`a \zeta` in that
cone and $`\|b \zeta\| < c \|a \zeta\|`. This is how the localized Fourier transform of a tensor
product inherits the decay of one of its factors.

In a proper space, if every unit vector of a closed cone lies in an open cone, finitely many of
these cones cover the nonzero vectors of the closed cone, by compactness of the unit sphere. This is
how conditions imposed direction by direction combine into one condition on a whole closed cone of
frequencies. By the same compactness, a continuous linear map $`L` with no zeros on the nonzero
vectors of a closed cone $`V` is bounded below there, $`\|\eta\| \le c \|L \eta\|`, and maps $`V` to
a closed cone. This is how a closed cone of frequencies is transported along the transpose of a
linear map.

Applying a linear automorphism $`B`, the image of a smaller cone also separates: there are an open
cone $`\Gamma'` around $`B \eta_0` and $`c > 0` such that $`B \zeta` is at distance at least
$`c (\|\xi\| + \|\zeta\|)` from every $`\xi \in \Gamma'` whenever $`\zeta \notin \Gamma` or
$`\|\zeta\| < c \|\xi\|`. This is how a cone in which a localized Fourier transform decays is
transported along the transposed derivative of a change of variables.

Similarly, for a continuous linear map $`p` on a proper space and an open cone $`\Gamma` containing
the nonzero vectors that $`p` maps to the ray through $`\xi_0 \ne 0`, the image $`p \zeta` of every
$`\zeta \notin \Gamma` stays at distance at least $`c (\|\xi\| + \|\zeta\|)` from every $`\xi` in an
open cone $`\Gamma'` around $`\xi_0`. Then if $`F` decays rapidly on $`\Gamma` and $`g` decays
rapidly everywhere, $`g(\xi - p \zeta) \, F(\zeta)` decays rapidly in $`\xi \in \Gamma'` and
$`\zeta` jointly. This is how a cone in which a localized Fourier transform decays is transported
along the transpose of an injective linear map, such as the inclusion $`x \mapsto (x, 0)`.

For a cone $`\Gamma \subseteq E \times E` of directions over an open set $`\Omega`, closed in
$`\Omega \times (E \setminus \{0\})`, a closed cone of directions avoiding the directions of
$`\Gamma` at a point $`x_0 \in \Omega` still avoids them over a neighbourhood of $`x_0`, again by
compactness of the unit sphere. This is how a cone in which a localized Fourier transform decays is
chosen uniformly near a point.

Conversely, decay forbids constancy: a function with $`(1 + \|\eta\|) \|g \eta\|` bounded on an open
cone around $`\xi \ne 0` vanishes wherever it is constant along a line $`t \mapsto t \cdot \xi + w`,
since the line eventually lies in the cone. This is how lower bounds on wave front sets are proved.

## Main results

* {forward}`IsOpen.exists_cone_exists_smul_mem`: the open cone over an open set containing $`\xi`.
* {forward}`IsOpen.exists_cone_closedBall_subset`: an open cone $`\Gamma` containing $`\xi` contains
  a smaller open cone $`\Gamma'` containing $`\xi` such that
  $`\operatorname{closedBall}(\eta, c \|\eta\|) \subseteq \Gamma` for every $`\eta \in \Gamma'`.
* {forward}`IsOpen.exists_isOpen_cone_subset_isClosed_cone`: an open cone $`\Gamma` containing
  $`\xi` contains the nonzero elements of a closed cone $`F` which contains an open cone $`\Gamma'`
  containing $`\xi`.
* {forward}`IsOpen.eq_zero_of_forall_smul_add_eq`: a function with $`(1 + \|\eta\|) \|g \eta\|`
  bounded on an open cone around $`\xi \ne 0` vanishes wherever it is constant along a line
  $`t \mapsto t \cdot \xi + w`.
* {forward}`IsOpen.exists_pos_setOf_norm_fst_lt_subset`: an open cone of $`E \times D` containing
  the nonzero vectors of $`\{0\} \times D` contains a cone $`\|\zeta_1\| < c \|\zeta_2\|` around
  them.
* {forward}`IsOpen.exists_cone_mul_add_le_norm_sub`: for a linear automorphism $`B`, an open cone
  $`\Gamma'` around $`B \eta_0` with $`c (\|\xi\| + \|\zeta\|) \le \|B \zeta - \xi\|` for
  $`\xi \in \Gamma'` and $`\zeta \notin \Gamma` or $`\|\zeta\| < c \|\xi\|`.
* {forward}`IsOpen.exists_pos_forall_mul_norm_le_norm_apply_sub_smul`,
  {forward}`IsOpen.exists_cone_mul_add_le_norm_apply_sub`: for an open cone $`\Gamma` containing the
  nonzero vectors that $`p` maps to the ray through $`\xi_0`, $`p \zeta` stays at distance at least
  $`\varepsilon \|\zeta\|` from the ray for $`\zeta \notin \Gamma`, and at distance at least
  $`c (\|\xi\| + \|\zeta\|)` from an open cone $`\Gamma'` around $`\xi_0`.
* {forward}`TauCeti.exists_one_add_norm_pow_mul_one_add_norm_pow_mul_norm_mul_le`: the joint rapid
  decay of $`g(\xi - p \zeta) \, F(\zeta)` in $`\xi \in \Gamma'` and $`\zeta`.
* {forward}`TauCeti.mem_of_mem_closure_of_forall_closedBall_subset`: the nonzero points of the
  closure of such a $`\Gamma'` still lie in $`\Gamma`.
* {forward}`TauCeti.exists_one_add_norm_pow_mul_norm_le_of_hasSum`: decay of order $`N` on
  $`\Gamma'` of a superposition of translates of a function decaying at order $`N` on $`\Gamma`,
  with rapidly decreasing coefficients, bounded by a weighted $`\mathcal{l}^1` norm of the
  coefficients.
* {forward}`TauCeti.one_add_norm_pow_mul_norm_le_of_hasSum`: the same decay at a single $`\eta`, for
  coefficients that may depend on $`\eta`, from bounds on the coefficients at large shifts.
* {forward}`TauCeti.one_add_norm_pow_mul_norm_apply_sub_le_of_norm_le`,
  {forward}`TauCeti.one_add_norm_pow_mul_norm_apply_sub_le_of_lt_norm`: the bounds on a single
  translate $`F (\eta - v)` with a small or a large shift $`v`.
* {forward}`TauCeti.exists_one_add_norm_pow_mul_norm_apply_sub_le`: the pointwise bound behind
  {forward}`TauCeti.exists_one_add_norm_pow_mul_norm_le_of_hasSum` and its integral form: for
  $`\eta \in \Gamma'` and every shift $`\theta`,
  $`(1 + \|\eta\|)^N (1 + \|\eta - \theta\|)^M \|F (\eta - \theta)\|` is at most a constant times a
  power of $`1 + \|\theta\|`.
* {forward}`TauCeti.exists_cone_decay_mul`: if $`g` decays rapidly on an open cone around
  $`a \zeta_0 \ne 0` and $`h` grows at most polynomially, then
  $`\zeta \mapsto g(a \zeta) \, h(b \zeta)` decays rapidly on an open cone around $`\zeta_0`,
  provided $`\|\zeta\| \le \|a \zeta\| + \|b \zeta\|`.
* {forward}`TauCeti.exists_finset_diff_singleton_subset_biUnion`: if every unit vector of a closed
  cone $`V` lies in an open cone, finitely many of these cones cover the nonzero vectors of $`V`;
  {forward}`TauCeti.exists_finset_compl_singleton_subset_biUnion` is the case $`V = E`.
* {forward}`ContinuousLinearMap.exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp`,
  {forward}`ContinuousLinearMap.isClosed_image_of_isClosed_cone_of_apply_eq_zero_imp`: a continuous
  linear map without zeros on the nonzero vectors of a closed cone is bounded below on it and maps
  it to a closed set.
* {forward}`TauCeti.exists_forall_le_of_diff_singleton_subset_biUnion`: bounds on finitely many sets
  covering the nonzero elements of $`V` combine into one bound on $`V`.
* {forward}`TauCeti.exists_finset_subset_biUnion_interior_and_isOpen_cone`: finitely many of given
  neighbourhoods of the points of a compact set cover it, and the corresponding open cones
  intersect in an open cone.
* {forward}`IsOpen.isClosed_insert_zero_setOf_mem`, {forward}`IsOpen.exists_mem_nhds_disjoint_prod`,
  {forward}`IsOpen.exists_mem_nhds_cone_disjoint_prod_infDist_lt`: for a cone
  $`\Gamma \subseteq E \times E` closed in $`\Omega \times (E \setminus \{0\})`, the directions of
  $`\Gamma` at $`x_0 \in \Omega` with $`0` form a closed set, a closed cone of directions avoiding
  $`\Gamma` at $`x_0` avoids it over a neighbourhood of $`x_0`, and the directions far from those of
  $`\Gamma` at $`x_0` form such a cone.
* {forward}`IsClosed.zero_mem_of_smul_mem`: a nonempty closed set closed under multiplication by
  positive reals contains $`0`.
* {forward}`TauCeti.forall_smul_mem_neg`, {forward}`TauCeti.forall_smul_mem_compl`,
  {forward}`TauCeti.forall_smul_mem_add`, {forward}`TauCeti.forall_smul_mem_insert_zero`: the
  negative and the complement of a set closed under multiplication by positive reals, the sum of two
  such sets, and such a set with $`0` adjoined, are closed under multiplication by positive reals;
  so is $`\{0\}` ({forward}`TauCeti.forall_smul_mem_singleton_zero`).
* {forward}`TauCeti.exists_nhds_cone_le_norm_of_continuous_of_homogeneous`: a continuous function
  $`f (y, \eta)`, positively homogeneous of degree $`N` in $`\eta` and nonzero at $`(x, \xi)`, is
  bounded below by $`c_0 \|\eta\|^N` for $`y` near $`x` and $`\eta` in an open cone around $`\xi`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, proof of Lemma 8.1.1.
-/

public section

open Metric Set

namespace IsOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cone over an open set: if {lean}`V` is open and contains {lean}`ξ`, there is an open set
$`\Gamma` containing {lean}`ξ` and closed under multiplication by positive reals, every element of
which is rescaled by some $`t > 0` into {lean}`V`. -/
theorem exists_cone_exists_smul_mem {V : Set E} (hV : IsOpen V) {ξ : E} (hξ : ξ ∈ V) :
    ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∀ η ∈ Γ, ∃ t : ℝ, 0 < t ∧ t • η ∈ V := by
  set Γ : Set E := ⋃ t ∈ Ioi (0 : ℝ), (t • ·) ⁻¹' V
  have hmem {η : E} : η ∈ Γ ↔ ∃ t : ℝ, 0 < t ∧ t • η ∈ V := by simp [Γ]
  refine ⟨Γ, isOpen_biUnion fun t _ ↦ hV.preimage (continuous_const_smul t),
    hmem.2 ⟨1, one_pos, by simpa using hξ⟩, fun s hs η hη ↦ ?_, fun η ↦ hmem.1⟩
  obtain ⟨t, ht, htη⟩ := hmem.1 hη
  exact hmem.2 ⟨t / s, div_pos ht hs, by rwa [smul_smul, div_mul_cancel₀ _ hs.ne']⟩

/-- An open set {lean}`Γ` closed under multiplication by positive reals contains, around each of its
points {lean}`ξ`, a smaller open set $`\Gamma'` closed under multiplication by positive reals such
that, for some $`c > 0`, the closed ball of radius $`c \|\eta\|` about every $`\eta \in \Gamma'`
lies in {lean}`Γ`. -/
theorem exists_cone_closedBall_subset {Γ : Set E} (hΓ : IsOpen Γ)
    (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) {ξ : E} (hξ : ξ ∈ Γ) :
    ∃ Γ' : Set E, IsOpen Γ' ∧ ξ ∈ Γ' ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ', t • η ∈ Γ') ∧
      ∃ c > 0, ∀ η ∈ Γ', closedBall η (c * ‖η‖) ⊆ Γ := by
  obtain ⟨r, hr, hball⟩ := isOpen_iff.1 hΓ ξ hξ
  -- `Γ'` is the cone over the ball of radius `r / 2` about `ξ`.
  obtain ⟨Γ', hΓ'o, hξ', hcone', hmem⟩ :=
    exists_cone_exists_smul_mem (isOpen_ball (x := ξ)) (mem_ball_self (half_pos hr))
  refine ⟨Γ', hΓ'o, hξ', hcone', r / (2 * ‖ξ‖ + r), by positivity, fun η hη ζ hζ ↦ ?_⟩
  obtain ⟨t, ht, htη⟩ := hmem η hη
  rw [mem_ball] at htη
  -- Rescaled by `t`, the point `ζ` is within `r` of `ξ`, since `t ‖η‖ < ‖ξ‖ + r / 2`.
  have hnorm : t * ‖η‖ < ‖ξ‖ + r / 2 := by
    have h := norm_le_norm_add_norm_sub' (t • η) ξ
    rw [norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm] at h
    linarith
  have hζη : t * dist ζ η ≤ r / (2 * ‖ξ‖ + r) * (t * ‖η‖) := by
    rw [mem_closedBall] at hζ
    nlinarith
  have hr' : r / (2 * ‖ξ‖ + r) * (‖ξ‖ + r / 2) = r / 2 := by
    field_simp
  have htζ : t • ζ ∈ Γ := by
    refine hball (mem_ball.2 ?_)
    calc dist (t • ζ) ξ ≤ dist (t • ζ) (t • η) + dist (t • η) ξ := dist_triangle _ _ _
      _ = t * dist ζ η + dist (t • η) ξ := by
        rw [dist_smul₀, Real.norm_of_nonneg ht.le]
      _ < r / 2 + r / 2 := by
        refine add_lt_add_of_le_of_lt ?_ htη
        calc t * dist ζ η ≤ r / (2 * ‖ξ‖ + r) * (t * ‖η‖) := hζη
          _ ≤ r / (2 * ‖ξ‖ + r) * (‖ξ‖ + r / 2) := by gcongr
          _ = r / 2 := hr'
      _ = r := add_halves r
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hcone t⁻¹ (inv_pos.2 ht) _ htζ

/-- *A closed cone between two open cones.* If {lean}`Γ` is open, closed under multiplication by
positive reals and contains {lean}`ξ`, there are a closed cone $`F`, whose nonzero elements lie in
{lean}`Γ`, and an open cone $`\Gamma' \subseteq F` containing {lean}`ξ`. For $`\xi \ne 0` these are
the cones over the closed and the open ball of directions of a small radius about the direction of
{lean}`ξ`. -/
theorem exists_isOpen_cone_subset_isClosed_cone {Γ : Set E} (hΓ : IsOpen Γ)
    (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) {ξ : E} (hξ : ξ ∈ Γ) :
    ∃ F Γ' : Set E, IsClosed F ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ F, t • η ∈ F) ∧
      (∀ η ∈ F, η ≠ 0 → η ∈ Γ) ∧ IsOpen Γ' ∧ ξ ∈ Γ' ∧
        (∀ t : ℝ, 0 < t → ∀ η ∈ Γ', t • η ∈ Γ') ∧ Γ' ⊆ F := by
  have hdir (η : E) (hη : η ≠ 0) (h : NormedSpace.normalize η ∈ Γ) : η ∈ Γ := by
    simpa [NormedSpace.norm_smul_normalize] using hcone ‖η‖ (norm_pos_iff.2 hη) _ h
  by_cases hξ0 : ξ = 0
  · -- An open cone containing `0` contains every vector.
    subst hξ0
    obtain ⟨r, hr, hball⟩ := isOpen_iff.1 hΓ 0 hξ
    refine ⟨univ, univ, isClosed_univ, fun _ _ _ _ ↦ mem_univ _, fun η _ hη ↦ hdir η hη ?_,
      isOpen_univ, mem_univ _, fun _ _ _ _ ↦ mem_univ _, subset_rfl⟩
    simpa [smul_smul, hr.ne'] using hcone (2 / r) (by positivity) _
      (hball (mem_ball_zero_iff.2 (show ‖(r / 2) • NormedSpace.normalize η‖ < r by
        rw [norm_smul, NormedSpace.norm_normalize_eq_one_iff.2 hη,
          Real.norm_of_nonneg (half_pos hr).le]
        linarith)))
  obtain ⟨ε, hε, hεΓ⟩ := isOpen_iff.1 hΓ (NormedSpace.normalize ξ)
    (hcone _ (inv_pos.2 (norm_pos_iff.2 hξ0)) ξ hξ)
  refine ⟨{η | η = 0 ∨ NormedSpace.normalize η ∈ closedBall (NormedSpace.normalize ξ) (ε / 2)},
    {η | η ≠ 0} ∩ NormedSpace.normalize ⁻¹' ball (NormedSpace.normalize ξ) (ε / 2),
    NormedSpace.isClosed_setOf_eq_zero_or_normalize_mem isClosed_closedBall,
    fun t ht η hη ↦ hη.imp (fun h ↦ by simp [h]) fun h ↦ ?_,
    fun η hη hη0 ↦ hdir η hη0
      (hεΓ (closedBall_subset_ball (half_lt_self hε) (hη.resolve_left hη0))),
    ContinuousOn.isOpen_inter_preimage
      (fun x hx ↦ ContinuousAt.continuousWithinAt (Filter.tendsto_id.normalize hx)) isOpen_ne
      isOpen_ball,
    ⟨hξ0, mem_ball_self (half_pos hε)⟩, fun t ht η hη ↦ ⟨smul_ne_zero ht.ne' hη.1, ?_⟩,
    fun η hη ↦ Or.inr (ball_subset_closedBall hη.2)⟩
  · rwa [mem_ofPred_eq, NormedSpace.normalize_smul_of_pos ht]
  · rw [mem_preimage, NormedSpace.normalize_smul_of_pos ht]
    exact hη.2

/-- If {lean}`ζ` is at distance more than $`c_2 \|\nu\|` from {lean}`ν`, with $`0 < c_2 \le 1`, then
{lean}`B ζ` is at distance at least a fixed multiple of {lean}`‖B ν‖ + ‖ζ‖` from {lean}`B ν`. -/
private theorem mul_add_le_norm_sub_of_mul_lt_norm_sub (B : E ≃L[ℝ] E) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hc₂1 : c₂ ≤ 1) {ν ζ : E} (hfar : c₂ * ‖ν‖ < ‖ζ - ν‖) :
    c₂ / (3 * (1 + ‖(B : E →L[ℝ] E)‖) * (1 + ‖(B.symm : E →L[ℝ] E)‖)) * (‖B ν‖ + ‖ζ‖) ≤
      ‖B ζ - B ν‖ := by
  set M := ‖(B : E →L[ℝ] E)‖
  set M' := ‖(B.symm : E →L[ℝ] E)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hM' : 0 ≤ M' := norm_nonneg _
  have hξν : ‖B ν‖ ≤ M * ‖ν‖ := (B : E →L[ℝ] E).le_opNorm ν
  have hζν : ‖ζ - ν‖ ≤ M' * ‖B ζ - B ν‖ := by
    have h : B.symm (B ζ - B ν) = ζ - ν := by simp
    rw [← h]
    exact (B.symm : E →L[ℝ] E).le_opNorm _
  have hζ' : ‖ζ‖ ≤ ‖ζ - ν‖ + ‖ν‖ := by simpa using norm_add_le (ζ - ν) ν
  have h1 : c₂ * ‖B ν‖ ≤ M * ‖ζ - ν‖ :=
    calc c₂ * ‖B ν‖ ≤ c₂ * (M * ‖ν‖) := mul_le_mul_of_nonneg_left hξν hc₂.le
      _ = M * (c₂ * ‖ν‖) := by ring
      _ ≤ M * ‖ζ - ν‖ := mul_le_mul_of_nonneg_left hfar.le hM
  have h2 : c₂ * ‖ζ‖ ≤ 2 * ‖ζ - ν‖ := by nlinarith [norm_nonneg (ζ - ν)]
  have hsum : c₂ * (‖B ν‖ + ‖ζ‖) ≤ 3 * (1 + M) * ‖ζ - ν‖ := by
    nlinarith [h1, h2, norm_nonneg (ζ - ν)]
  calc c₂ / (3 * (1 + M) * (1 + M')) * (‖B ν‖ + ‖ζ‖)
      ≤ 3 * (1 + M) * ‖ζ - ν‖ / (3 * (1 + M) * (1 + M')) := by
        rw [div_mul_eq_mul_div]
        gcongr
    _ = ‖ζ - ν‖ / (1 + M') := by field_simp
    _ ≤ ‖B ζ - B ν‖ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg (B ζ - B ν)]

/-- If {lean}`ζ` is small compared with {lean}`ξ`, $`\|\zeta\| < c \|\xi\|` with
$`4 c (1 + \|B\|) \le 1`, then $`c (\|\xi\| + \|\zeta\|) \le \|B \zeta - \xi\|`. -/
private theorem mul_add_le_norm_sub_of_norm_lt (B : E →L[ℝ] E) {c : ℝ} (hc : 0 < c)
    (hcB : c * (4 * (1 + ‖B‖)) ≤ 1) {ξ ζ : E} (hζ : ‖ζ‖ < c * ‖ξ‖) :
    c * (‖ξ‖ + ‖ζ‖) ≤ ‖B ζ - ξ‖ := by
  have hM : 0 ≤ ‖B‖ := norm_nonneg _
  have hBζ : ‖B ζ‖ ≤ ‖B‖ * ‖ζ‖ := B.le_opNorm ζ
  have htri : ‖ξ‖ ≤ ‖B ζ - ξ‖ + ‖B ζ‖ := by
    have h := norm_le_norm_add_norm_sub' ξ (B ζ)
    rw [norm_sub_rev] at h
    linarith
  have h1 : ‖B‖ * ‖ζ‖ ≤ ‖B‖ * (c * ‖ξ‖) := mul_le_mul_of_nonneg_left hζ.le hM
  have h2 : c * ‖ζ‖ ≤ c * (c * ‖ξ‖) := mul_le_mul_of_nonneg_left hζ.le hc.le
  have hcoef : c + c * c + ‖B‖ * c ≤ 1 := by nlinarith
  have hX : (c + c * c + ‖B‖ * c) * ‖ξ‖ ≤ ‖ξ‖ := by
    simpa using mul_le_mul_of_nonneg_right hcoef (norm_nonneg ξ)
  nlinarith [h1, h2, hX, htri, hBζ]

/-- *Separation from a cone.* Let {lean}`Γ` be an open set closed under multiplication by positive
reals, $`\eta_0 \in \Gamma`, and {lean}`B` a continuous linear automorphism. There are an open set
$`\Gamma'` closed under multiplication by positive reals with $`B \eta_0 \in \Gamma'` and $`c > 0`
such that for every $`\xi \in \Gamma'` and every $`\zeta` which lies outside {lean}`Γ`, or is small
compared with $`\xi`, the vector $`B \zeta` is far from $`\xi`:
$`c (\|\xi\| + \|\zeta\|) \le \|B \zeta - \xi\|` whenever $`\zeta \notin \Gamma` or
$`\|\zeta\| < c \|\xi\|`. -/
theorem exists_cone_mul_add_le_norm_sub {Γ : Set E} (hΓ : IsOpen Γ)
    (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) {η₀ : E} (hη₀ : η₀ ∈ Γ) (B : E ≃L[ℝ] E) :
    ∃ Γ' : Set E, IsOpen Γ' ∧ B η₀ ∈ Γ' ∧ (∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ', t • ξ ∈ Γ') ∧
      ∃ c > 0, ∀ ξ ∈ Γ', ∀ ζ, (ζ ∉ Γ ∨ ‖ζ‖ < c * ‖ξ‖) → c * (‖ξ‖ + ‖ζ‖) ≤ ‖B ζ - ξ‖ := by
  obtain ⟨Γ'', hΓ'', hη₀'', hcone'', c₁, hc₁, hball⟩ := hΓ.exists_cone_closedBall_subset hcone hη₀
  set M := ‖(B : E →L[ℝ] E)‖
  set c₂ := min c₁ 1
  have hc₂ : 0 < c₂ := lt_min hc₁ one_pos
  set c := min (c₂ / (3 * (1 + M) * (1 + ‖(B.symm : E →L[ℝ] E)‖))) (1 / (4 * (1 + M)))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨B.symm ⁻¹' Γ'', hΓ''.preimage B.symm.continuous, by simpa using hη₀'',
    fun t ht ξ hξ ↦ by simpa using hcone'' t ht _ hξ, c, hc, fun ξ hξ ζ hζ ↦ ?_⟩
  rcases hζ with hζ | hζ
  · -- `ζ` lies outside the ball of radius `c₁ ‖B⁻¹ ξ‖ ≥ c₂ ‖B⁻¹ ξ‖` about `B⁻¹ ξ`.
    have hfar : c₂ * ‖B.symm ξ‖ < ‖ζ - B.symm ξ‖ := by
      by_contra h
      refine hζ (hball _ hξ (mem_closedBall.2 ?_))
      rw [dist_eq_norm]
      exact (not_lt.1 h).trans (by gcongr; exact min_le_left _ _)
    have h := mul_add_le_norm_sub_of_mul_lt_norm_sub B hc₂ (min_le_right _ _) hfar
    rw [B.apply_symm_apply] at h
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h
  · have hcB : c ≤ 1 / (4 * (1 + M)) := min_le_right _ _
    exact mul_add_le_norm_sub_of_norm_lt _ hc ((le_div_iff₀ (by positivity)).1 hcB) hζ

/-- An open cone of $`E \times D` containing the nonzero vectors of $`\{0\} \times D` contains a
cone $`\|\zeta_1\| < c \|\zeta_2\|` around them, by compactness of the unit sphere of {lean}`D`. -/
theorem exists_pos_setOf_norm_fst_lt_subset {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [ProperSpace D] {Γ : Set (E × D)} (hΓ : IsOpen Γ)
    (hcone : ∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ, t • ζ ∈ Γ) (hD : ∀ b : D, b ≠ 0 → ((0 : E), b) ∈ Γ) :
    ∃ c > 0, {ζ : E × D | ‖ζ.1‖ < c * ‖ζ.2‖} ⊆ Γ := by
  have hι : Continuous fun b : D ↦ ((0 : E), b) := continuous_const.prodMk continuous_id
  obtain ⟨c, hc, hcΓ⟩ := ((isCompact_sphere (0 : D) 1).image hι).exists_cthickening_subset_open
    hΓ (image_subset_iff.2 fun b hb ↦ hD b (ne_zero_of_mem_unit_sphere ⟨b, hb⟩))
  refine ⟨c, hc, fun ζ hζ ↦ ?_⟩
  -- Rescaled to a unit second component, `ζ` lies within `c` of a conormal direction.
  have hs : 0 < ‖ζ.2‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hζ) hc.le
  set s := ‖ζ.2‖
  have hmem : s⁻¹ • ζ ∈ Γ := by
    refine hcΓ (mem_cthickening_of_dist_le _ ((0 : E), s⁻¹ • ζ.2) _ _
      (mem_image_of_mem _ ?_) ?_)
    · simp [norm_smul, inv_mul_cancel₀ hs.ne', s]
    · simp only [Prod.dist_eq, Prod.smul_fst, Prod.smul_snd, dist_self, dist_zero_right,
        norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
      refine max_le ?_ hc.le
      rw [inv_mul_le_iff₀ hs, mul_comm]
      exact le_of_lt hζ
  simpa [smul_smul, mul_inv_cancel₀ hs.ne'] using hcone s hs _ hmem

/-- *Distance from a ray outside a cone.* Let {lean}`p` be a continuous linear map from a proper
real normed space {lean}`X`, and let {lean}`Γ` be an open subset of {lean}`X` closed under
multiplication by positive reals containing every nonzero $`\zeta` with $`p \zeta` on the ray
{lean}`{s • ξ₀ | s ≥ 0}`. Then $`p \zeta` is at distance at least $`\varepsilon \|\zeta\|` from the
ray for every $`\zeta \notin \Gamma`, for some $`\varepsilon > 0`. -/
theorem exists_pos_forall_mul_norm_le_norm_apply_sub_smul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ProperSpace X] {Γ : Set X} (hΓ : IsOpen Γ)
    (hcone : ∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ, t • ζ ∈ Γ) (p : X →L[ℝ] E) {ξ₀ : E}
    (hray : ∀ ζ : X, ζ ≠ 0 → ∀ s : ℝ, 0 ≤ s → p ζ = s • ξ₀ → ζ ∈ Γ) :
    ∃ ε > 0, ∀ ζ ∉ Γ, ∀ s : ℝ, 0 ≤ s → ε * ‖ζ‖ ≤ ‖p ζ - s • ξ₀‖ := by
  -- The unit vectors outside `Γ` form a compact set, which `p` maps away from the closed ray.
  set R : Set E := (fun s : ℝ ↦ s • ξ₀) '' Ici 0
  have hR : IsClosed R := isClosedMap_smul_left ξ₀ _ isClosed_Ici
  have hRne : R.Nonempty := ⟨_, mem_image_of_mem _ (self_mem_Ici (a := (0 : ℝ)))⟩
  obtain ⟨ε, hε, hεS⟩ :=
    ((isCompact_sphere (0 : X) 1).inter_right hΓ.isClosed_compl).exists_forall_le'
    (f := fun ζ ↦ infDist (p ζ) R) ((continuous_infDist_pt R).comp p.continuous).continuousOn
    (a := 0) fun ζ ⟨hζ, hζΓ⟩ ↦ by
      refine (infDist_pos_iff_notMem_closure hRne).1 ?_
      rw [hR.closure_eq]
      rintro ⟨s, hs, hsζ⟩
      exact hζΓ (hray ζ (ne_zero_of_mem_unit_sphere ⟨ζ, hζ⟩) s hs hsζ.symm)
  -- Rescale `ζ` to a unit vector.
  refine ⟨ε, hε, fun ζ hζ s hs ↦ ?_⟩
  rcases eq_or_ne ζ 0 with rfl | hζ0
  · simp
  have hpos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have hu : ‖ζ‖⁻¹ • ζ ∈ sphere (0 : X) 1 ∩ Γᶜ := by
    refine ⟨by simp [norm_smul, hpos.ne'], fun hmem ↦ hζ ?_⟩
    simpa [smul_smul, mul_inv_cancel₀ hpos.ne'] using hcone ‖ζ‖ hpos _ hmem
  have hdist : infDist (p (‖ζ‖⁻¹ • ζ)) R ≤ ‖ζ‖⁻¹ * ‖p ζ - s • ξ₀‖ := by
    refine (infDist_le_dist_of_mem (mem_image_of_mem (fun s : ℝ ↦ s • ξ₀)
      (show ‖ζ‖⁻¹ * s ∈ Ici 0 from mul_nonneg (inv_nonneg.2 hpos.le) hs))).trans (le_of_eq ?_)
    rw [dist_eq_norm, map_smul, ← smul_smul, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  have h := (hεS _ hu).trans hdist
  rwa [inv_mul_eq_div, le_div_iff₀ hpos] at h

/-- *Separation from a cone around the preimage of a ray.* Let {lean}`p` be a continuous linear map
from a proper real normed space {lean}`X`, let $`\xi_0 \ne 0`, and let {lean}`Γ` be an open subset
of {lean}`X` closed under multiplication by positive reals containing every nonzero $`\zeta` with
$`p \zeta` on the ray {lean}`{s • ξ₀ | s ≥ 0}`. There are an open set $`\Gamma'` closed under
multiplication by positive reals with $`\xi_0 \in \Gamma'` and $`c > 0` such that $`p \zeta` is at
distance at least $`c (\|\xi\| + \|\zeta\|)` from every $`\xi \in \Gamma'` whenever
$`\zeta \notin \Gamma`. -/
theorem exists_cone_mul_add_le_norm_apply_sub {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ProperSpace X] {Γ : Set X} (hΓ : IsOpen Γ)
    (hcone : ∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ, t • ζ ∈ Γ) (p : X →L[ℝ] E) {ξ₀ : E} (hξ₀ : ξ₀ ≠ 0)
    (hray : ∀ ζ : X, ζ ≠ 0 → ∀ s : ℝ, 0 ≤ s → p ζ = s • ξ₀ → ζ ∈ Γ) :
    ∃ Γ' : Set E, IsOpen Γ' ∧ ξ₀ ∈ Γ' ∧ (∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ', t • ξ ∈ Γ') ∧
      ∃ c > 0, ∀ ξ ∈ Γ', ∀ ζ ∉ Γ, c * (‖ξ‖ + ‖ζ‖) ≤ ‖p ζ - ξ‖ := by
  obtain ⟨ε, hε, hfar⟩ := hΓ.exists_pos_forall_mul_norm_le_norm_apply_sub_smul hcone p hray
  -- `Γ'` is the cone of the `ξ` close to the ray, relative to `‖ξ‖`.
  set M := ‖p‖
  have hM : 0 ≤ M := norm_nonneg _
  set δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  have hδM : (M + 1) * δ = ε / 2 := by
    simp only [δ]
    field_simp
  refine ⟨⋃ s ∈ Ioi (0 : ℝ), {ξ | ‖ξ - s • ξ₀‖ < δ * ‖ξ‖},
    isOpen_biUnion fun s _ ↦ isOpen_lt (by fun_prop) (by fun_prop),
    mem_iUnion₂.2 ⟨1, one_pos, by simpa using mul_pos hδ (norm_pos_iff.2 hξ₀)⟩,
    fun t ht ξ hξ ↦ ?_, ε / (1 + 3 * (ε + M)), by positivity, fun ξ hξ ζ hζ ↦ ?_⟩
  · obtain ⟨s, hs, hξs⟩ := mem_iUnion₂.1 hξ
    refine mem_iUnion₂.2 ⟨t * s, mul_pos ht hs, ?_⟩
    simp only [mem_ofPred_eq] at hξs ⊢
    rw [← smul_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_left_comm]
    exact mul_lt_mul_of_pos_left hξs ht
  · obtain ⟨s, hs, hξs⟩ := mem_iUnion₂.1 hξ
    simp only [mem_ofPred_eq] at hξs
    have h1 : ‖p ζ - s • ξ₀‖ ≤ ‖p ζ - ξ‖ + ‖ξ - s • ξ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 : ‖ξ‖ ≤ ‖p ζ - ξ‖ + M * ‖ζ‖ := by
      calc ‖ξ‖ ≤ ‖p ζ - ξ‖ + ‖p ζ‖ := by
            simpa [norm_sub_rev, add_comm] using norm_le_norm_add_norm_sub' ξ (p ζ)
        _ ≤ _ := by gcongr; exact p.le_opNorm ζ
    have hA : ε * ‖ζ‖ ≤ ‖p ζ - ξ‖ + δ * ‖ξ‖ := by linarith [hfar ζ hζ s hs.le]
    have hC := mul_le_mul_of_nonneg_left h2 hε.le
    have hD := mul_le_mul_of_nonneg_left hA hM
    have hMδ : M * (δ * ‖ξ‖) ≤ ε / 2 * ‖ξ‖ := by
      rw [← mul_assoc, ← hδM]
      gcongr
      linarith
    have hδ2 : δ * ‖ξ‖ ≤ ε / 2 * ‖ξ‖ := by
      rw [← hδM]
      gcongr
      exact le_mul_of_one_le_left hδ.le (by linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith


open Filter in
/-- *Decay in a cone forces vanishing along lines.* Let {lean}`Γ` be an open cone containing a
nonzero {lean}`ξ`, and let $`(1 + \|\eta\|) \|g \eta\|` be bounded on {lean}`Γ`. If {lean}`g` is
constant along the line $`t \mapsto t \cdot \xi + w`, then the constant is zero: the line eventually
lies in {lean}`Γ`, where $`\|g (t \cdot \xi + w)\| \le C / (1 + \|t \cdot \xi + w\|)` tends to $`0`.
Applied to a localized Fourier transform, this shows that a distribution is not microlocally smooth.
-/
theorem eq_zero_of_forall_smul_add_eq {F : Type*} [NormedAddCommGroup F] {g : E → F} {Γ : Set E}
    (hΓ : IsOpen Γ) {ξ : E} (hξΓ : ξ ∈ Γ) (hξ : ξ ≠ 0)
    (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) {C : ℝ}
    (hC : ∀ η ∈ Γ, (1 + ‖η‖) * ‖g η‖ ≤ C) {w : E} {c : F} (hc : ∀ t : ℝ, g (t • ξ + w) = c) :
    c = 0 := by
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hgrow : Tendsto (fun t : ℝ => 1 + ‖t • ξ + w‖) atTop atTop := by
    refine tendsto_atTop_mono (fun t => ?_)
      (tendsto_atTop_add_const_right _ (-‖w‖) (tendsto_id.atTop_mul_const hξpos))
    have h := norm_sub_le (t • ξ + w) w
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at h
    have := mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg ξ)
    simp only [id]
    linarith
  refine norm_le_zero_iff.1 (ge_of_tendsto ((tendsto_const_nhds (x := C)).div_atTop hgrow) ?_)
  filter_upwards [hΓ.eventually_smul_add_mem hξΓ hcone w] with t ht
  have hbound := hC _ ht
  rw [hc] at hbound
  exact (le_div_iff₀' (by positivity)).2 hbound

end IsOpen

namespace IsClosed

/-- A closed set closed under multiplication by positive reals contains $`0` as soon as it is
nonempty. -/
theorem zero_mem_of_smul_mem {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {V : Set E} (hV : IsClosed V)
    (hVcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ V, t • ξ ∈ V) {ξ : E} (hξ : ξ ∈ V) : (0 : E) ∈ V := by
  have h : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • ξ) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const ξ
    rwa [zero_smul] at h0
  exact hV.mem_of_tendsto h (Filter.Eventually.of_forall fun n ↦ hVcone _ (by positivity) ξ hξ)

end IsClosed

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]

/-- If the closed ball of radius $`c \|\eta\|` about every point $`\eta` of {lean}`Γ'` lies in
{lean}`Γ`, then so does every nonzero point of the closure of {lean}`Γ'`. For an open cone
{lean}`Γ'` as in {name}`IsOpen.exists_cone_closedBall_subset`, the closure of {lean}`Γ'` is a closed
cone whose nonzero points lie in {lean}`Γ`. -/
theorem mem_of_mem_closure_of_forall_closedBall_subset {Γ Γ' : Set E} {c : ℝ} (hc : 0 < c)
    (hΓ' : ∀ η ∈ Γ', closedBall η (c * ‖η‖) ⊆ Γ) {ξ : E} (hξ : ξ ∈ closure Γ') (hξ0 : ξ ≠ 0) :
    ξ ∈ Γ := by
  obtain ⟨η, hη, hξη⟩ := Metric.mem_closure_iff.1 hξ (c * ‖ξ‖ / (1 + c)) (by positivity)
  refine hΓ' η hη (mem_closedBall.2 ?_)
  -- `dist ξ η (1 + c) < c ‖ξ‖ ≤ c (‖η‖ + dist ξ η)`.
  have hnorm : ‖ξ‖ ≤ ‖η‖ + dist ξ η := by
    rw [dist_eq_norm]
    exact norm_le_norm_add_norm_sub' ξ η
  rw [lt_div_iff₀ (by positivity)] at hξη
  nlinarith

/-- *A translate by a small shift.* If $`\|v\| \le c \|\eta\|` with $`c \le 1 / 2` and the closed
ball of radius $`c \|\eta\|` about {lean}`η` lies in a set {lean}`Γ` on which
$`(1 + \|\zeta\|)^n \|F \zeta\| \le C_1`, then $`(1 + \|\eta\|)^n \|F (\eta - v)\| \le 2^n C_1`,
since $`\|\eta - v\| \ge \|\eta\| / 2`. -/
theorem one_add_norm_pow_mul_norm_apply_sub_le_of_norm_le {G : Type*} [NormedAddCommGroup G]
    {F : E → G} {Γ : Set E} {n : ℕ} {C₁ : ℝ} (hdecay : ∀ ζ ∈ Γ, (1 + ‖ζ‖) ^ n * ‖F ζ‖ ≤ C₁) {c : ℝ}
    (hc1 : c ≤ 1 / 2) {η v : E} (hη : closedBall η (c * ‖η‖) ⊆ Γ) (hv : ‖v‖ ≤ c * ‖η‖) :
    (1 + ‖η‖) ^ n * ‖F (η - v)‖ ≤ 2 ^ n * C₁ := by
  have hmem : η - v ∈ Γ := hη (by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv)
  have hle : 1 + ‖η‖ ≤ 2 * (1 + ‖η - v‖) := by
    have := norm_sub_norm_le η v
    nlinarith [norm_nonneg η]
  calc (1 + ‖η‖) ^ n * ‖F (η - v)‖ ≤ (2 * (1 + ‖η - v‖)) ^ n * ‖F (η - v)‖ := by gcongr
    _ = 2 ^ n * ((1 + ‖η - v‖) ^ n * ‖F (η - v)‖) := by rw [mul_pow]; ring
    _ ≤ 2 ^ n * C₁ := by gcongr; exact hdecay _ hmem

/-- *A translate by a large shift.* If {lean}`F` grows at most like $`(1 + \|\zeta\|)^k` and
$`c \|\eta\| < \|v\|` with $`0 < c \le 1`, then $`(1 + \|\eta\|)^N \|F (\eta - v)\|` is bounded by
$`C_0 {c^{-1}}^{N + k} (1 + \|v\|)^{N + 2 k}`, since $`1 + \|\eta\| \le c^{-1} (1 + \|v\|)`. -/
theorem one_add_norm_pow_mul_norm_apply_sub_le_of_lt_norm {G : Type*} [NormedAddCommGroup G]
    {F : E → G} {C₀ : ℝ} {k : ℕ} (hF : ∀ ζ, ‖F ζ‖ ≤ C₀ * (1 + ‖ζ‖) ^ k) (N : ℕ) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) {η v : E} (hv : c * ‖η‖ < ‖v‖) :
    (1 + ‖η‖) ^ N * ‖F (η - v)‖ ≤ C₀ * c⁻¹ ^ (N + k) * (1 + ‖v‖) ^ (N + 2 * k) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (F 0)).trans (by simpa using hF 0)
  have hle : 1 + ‖η‖ ≤ c⁻¹ * (1 + ‖v‖) := by
    rw [le_inv_mul_iff₀ hc]
    nlinarith [norm_nonneg η]
  have hFle : ‖F (η - v)‖ ≤ C₀ * ((1 + ‖η‖) ^ k * (1 + ‖v‖) ^ k) := by
    refine (hF _).trans ?_
    rw [← mul_pow]
    gcongr
    nlinarith [norm_sub_le η v, norm_nonneg η, norm_nonneg v]
  calc (1 + ‖η‖) ^ N * ‖F (η - v)‖
      ≤ (1 + ‖η‖) ^ N * (C₀ * ((1 + ‖η‖) ^ k * (1 + ‖v‖) ^ k)) := by gcongr
    _ = C₀ * ((1 + ‖η‖) ^ (N + k) * (1 + ‖v‖) ^ k) := by ring
    _ ≤ C₀ * ((c⁻¹ * (1 + ‖v‖)) ^ (N + k) * (1 + ‖v‖) ^ k) := by gcongr
    _ = C₀ * c⁻¹ ^ (N + k) * (1 + ‖v‖) ^ (N + 2 * k) := by rw [mul_pow]; ring

/-- *The pointwise bound behind rapid decay on a smaller cone.* Let {lean}`F` grow at most
polynomially and let $`(1 + \|\eta\|)^{N + M} \|F \eta\|` be bounded on a set {lean}`Γ`. If the
closed ball of radius $`c \|\eta\|` about every $`\eta \in \Gamma'` lies in {lean}`Γ`, then
$`(1 + \|\eta\|)^N (1 + \|\eta - \theta\|)^M \|F (\eta - \theta)\|` is at most a constant times
$`(1 + \|\theta\|)^{N + 2 (M + k)}`, for $`\eta \in \Gamma'` and every shift $`\theta`. Shifts with
$`\|\theta\| \le c \|\eta\|` evaluate {lean}`F` at points of {lean}`Γ` of size comparable to
$`\|\eta\|`, and the remaining shifts have $`1 + \|\eta\|` and $`1 + \|\eta - \theta\|` controlled
by powers of $`1 + \|\theta\|`. -/
theorem exists_one_add_norm_pow_mul_norm_apply_sub_le {G : Type*} [SeminormedAddGroup G]
    {F : E → G} {C₀ : ℝ} {k : ℕ} (hF : ∀ ζ, ‖F ζ‖ ≤ C₀ * (1 + ‖ζ‖) ^ k) {Γ Γ' : Set E} {c : ℝ}
    (hc : 0 < c) (hΓ' : ∀ η ∈ Γ', closedBall η (c * ‖η‖) ⊆ Γ) {N M : ℕ}
    (hdecay : ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ (N + M) * ‖F η‖ ≤ C) :
    ∃ D, 0 ≤ D ∧ ∀ η ∈ Γ', ∀ θ,
      (1 + ‖η‖) ^ N * ((1 + ‖η - θ‖) ^ M * ‖F (η - θ)‖) ≤ D * (1 + ‖θ‖) ^ (N + 2 * (M + k)) := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (F 0)).trans (by simpa using hF 0)
  set c' := min c (1 / 2)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hc'1 : c' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C₁, hC₁⟩ := hdecay
  set D := max (2 ^ N * C₁) (C₀ * c'⁻¹ ^ (N + M + k))
  have hD : 0 ≤ D := le_max_of_le_right (by positivity)
  refine ⟨D, hD, fun η hη θ ↦ ?_⟩
  by_cases hθ : ‖θ‖ ≤ c' * ‖η‖
  · -- Small shifts stay in `Γ`, where `F` decays rapidly, and `‖η - θ‖ ≥ ‖η‖ / 2`.
    have hmem : η - θ ∈ Γ := by
      refine hΓ' η hη (mem_closedBall.2 ?_)
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hθ.trans (by gcongr; exact min_le_left _ _)
    have hle : 1 + ‖η‖ ≤ 2 * (1 + ‖η - θ‖) := by
      have := norm_sub_norm_le η θ
      nlinarith [norm_nonneg η]
    calc (1 + ‖η‖) ^ N * ((1 + ‖η - θ‖) ^ M * ‖F (η - θ)‖)
        ≤ (2 * (1 + ‖η - θ‖)) ^ N * ((1 + ‖η - θ‖) ^ M * ‖F (η - θ)‖) := by gcongr
      _ = 2 ^ N * ((1 + ‖η - θ‖) ^ (N + M) * ‖F (η - θ)‖) := by rw [mul_pow, pow_add]; ring
      _ ≤ 2 ^ N * C₁ := by gcongr; exact hC₁ _ hmem
      _ ≤ D := le_max_left _ _
      _ ≤ D * (1 + ‖θ‖) ^ (N + 2 * (M + k)) :=
        le_mul_of_one_le_right hD (one_le_pow₀ (by linarith [norm_nonneg θ]))
  · -- Large shifts have `1 + ‖η‖ ≤ c'⁻¹ (1 + ‖θ‖)`; use the polynomial growth of `F`.
    push Not at hθ
    have hle : 1 + ‖η‖ ≤ c'⁻¹ * (1 + ‖θ‖) := by
      rw [le_inv_mul_iff₀ hc']
      nlinarith [norm_nonneg η]
    have hle' : 1 + ‖η - θ‖ ≤ c'⁻¹ * (1 + ‖θ‖) ^ 2 :=
      calc 1 + ‖η - θ‖ ≤ (1 + ‖η‖) * (1 + ‖θ‖) := by
            simpa only [sub_eq_add_neg, norm_neg] using one_add_norm_add_le η (-θ)
        _ ≤ c'⁻¹ * (1 + ‖θ‖) * (1 + ‖θ‖) := by gcongr
        _ = c'⁻¹ * (1 + ‖θ‖) ^ 2 := by ring
    calc (1 + ‖η‖) ^ N * ((1 + ‖η - θ‖) ^ M * ‖F (η - θ)‖)
        ≤ (1 + ‖η‖) ^ N * ((1 + ‖η - θ‖) ^ M * (C₀ * (1 + ‖η - θ‖) ^ k)) := by
          gcongr; exact hF _
      _ = C₀ * ((1 + ‖η‖) ^ N * (1 + ‖η - θ‖) ^ (M + k)) := by ring
      _ ≤ C₀ * ((c'⁻¹ * (1 + ‖θ‖)) ^ N * (c'⁻¹ * (1 + ‖θ‖) ^ 2) ^ (M + k)) := by gcongr
      _ = C₀ * c'⁻¹ ^ (N + M + k) * (1 + ‖θ‖) ^ (N + 2 * (M + k)) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ D * (1 + ‖θ‖) ^ (N + 2 * (M + k)) := by gcongr; exact le_max_right _ _

/-- *Rapid decay of a discrete convolution on a smaller cone.* A superposition
$`\sum_i a(i) \cdot F(\eta - v(i))` of translates of a function {lean}`F` of polynomial growth, with
coefficients $`a(i)` rapidly decreasing in $`\|v i\|`, decays on every set {lean}`Γ'` whose conic
neighbourhoods $`\operatorname{closedBall}(\eta, c \|\eta\|)`, $`c > 0`, lie in a set {lean}`Γ`, at
every order {lean}`N` at which {lean}`F` decays on {lean}`Γ`: if {lean}`F` grows at most like
$`(1 + \|\zeta\|)^k` and $`(1 + \|\eta\|)^N \|F \eta\|` is bounded on {lean}`Γ`, then
$`(1 + \|\eta\|)^N \left\|\sum_i a(i) \cdot F(\eta - v(i))\right\|` is bounded on {lean}`Γ'` by
$`D \sum_i (1 + \|v(i)\|)^{N + 2 k} \|a(i)\|`, with a constant $`D \ge 0` independent of the
coefficients.
-/
theorem exists_one_add_norm_pow_mul_norm_le_of_hasSum {ι 𝕜 G : Type*} [NormedField 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (v : ι → E) {F : E → G} {C₀ : ℝ} {k : ℕ}
    (hF : ∀ ζ, ‖F ζ‖ ≤ C₀ * (1 + ‖ζ‖) ^ k) {Γ Γ' : Set E} {c : ℝ} (hc : 0 < c)
    (hΓ' : ∀ η ∈ Γ', closedBall η (c * ‖η‖) ⊆ Γ)
    {N : ℕ} (hdecay : ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖F η‖ ≤ C) :
    ∃ D, 0 ≤ D ∧ ∀ a : ι → 𝕜, Summable (fun i ↦ (1 + ‖v i‖) ^ (N + 2 * k) * ‖a i‖) →
      ∀ η ∈ Γ', ∀ s, HasSum (fun i ↦ a i • F (η - v i)) s →
        (1 + ‖η‖) ^ N * ‖s‖ ≤ D * ∑' i, (1 + ‖v i‖) ^ (N + 2 * k) * ‖a i‖ := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (F 0)).trans (by simpa using hF 0)
  set c' := min c (1 / 2)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hc'1 : c' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C₁, hC₁⟩ := hdecay
  set D := max (2 ^ N * C₁) (C₀ * c'⁻¹ ^ (N + k))
  have hD : 0 ≤ D := le_max_of_le_right (by positivity)
  refine ⟨D, hD, fun a ha η hη s hs ↦ ?_⟩
  -- Each translate is bounded by `D (1 + ‖v i‖) ^ (N + 2 k) (1 + ‖η‖) ^ (-N)`.
  have hterm (i : ι) : (1 + ‖η‖) ^ N * ‖F (η - v i)‖ ≤ D * (1 + ‖v i‖) ^ (N + 2 * k) := by
    have h1 : 1 ≤ (1 + ‖v i‖) ^ (N + 2 * k) := one_le_pow₀ (by linarith [norm_nonneg (v i)])
    by_cases hv : ‖v i‖ ≤ c' * ‖η‖
    · -- Small shifts stay in `Γ`, where `F` decays rapidly.
      calc (1 + ‖η‖) ^ N * ‖F (η - v i)‖ ≤ 2 ^ N * C₁ :=
            one_add_norm_pow_mul_norm_apply_sub_le_of_norm_le hC₁ hc'1
              ((closedBall_subset_closedBall (by gcongr; exact min_le_left _ _)).trans
                (hΓ' η hη)) hv
        _ ≤ D := le_max_left _ _
        _ ≤ D * (1 + ‖v i‖) ^ (N + 2 * k) := le_mul_of_one_le_right hD h1
    · -- Large shifts have `‖v i‖` comparable to `‖η‖`; use the polynomial growth of `F`.
      push Not at hv
      refine (one_add_norm_pow_mul_norm_apply_sub_le_of_lt_norm hF N hc' (by linarith) hv).trans ?_
      gcongr
      exact le_max_right _ _
  have hp : 0 < (1 + ‖η‖) ^ N := by positivity
  have hbound := hs.norm_le_of_bounded ((ha.hasSum.mul_left D).div_const _) fun i ↦ by
    rw [norm_smul, le_div_iff₀ hp]
    nlinarith [hterm i, norm_nonneg (a i)]
  rw [le_div_iff₀ hp] at hbound
  linarith

/-- *Decay of a discrete convolution with frequency-dependent coefficients.* Let {lean}`F` grow at
most like $`(1 + \|\zeta\|)^k` and satisfy $`(1 + \|\zeta\|)^{N + q} \|F \zeta\| \le C_1` on a set
{lean}`Γ` containing the closed ball of radius $`c \|\eta\|` about {lean}`η`, with
$`0 < c \le 1 / 2`. If the coefficients $`a(i)`, which may depend on {lean}`η`, are bounded by
{lean}`A₀`, and those with $`\|v i\| > c \|\eta\|` satisfy $`\|v i\|^{N + 2 k + q} \|a i\| \le A_1`,
then the sum $`s = \sum_i a(i) \cdot F(\eta - v(i))` has $`(1 + \|\eta\|)^N \|s\|` bounded by a
constant depending only on these data, times $`\sum_i (1 + \|v(i)\|)^{-q}`. -/
theorem one_add_norm_pow_mul_norm_le_of_hasSum {ι 𝕜 G : Type*} [NormedField 𝕜]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] (v : ι → E) {q : ℕ}
    (hv : Summable fun i ↦ ((1 + ‖v i‖) ^ q)⁻¹) {F : E → G} {C₀ : ℝ} {k : ℕ}
    (hF : ∀ ζ, ‖F ζ‖ ≤ C₀ * (1 + ‖ζ‖) ^ k) {Γ : Set E} {N : ℕ} {C₁ : ℝ}
    (hdecay : ∀ ζ ∈ Γ, (1 + ‖ζ‖) ^ (N + q) * ‖F ζ‖ ≤ C₁) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1 / 2)
    {η : E} (hη : closedBall η (c * ‖η‖) ⊆ Γ) {a : ι → 𝕜} {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA₁ : 0 ≤ A₁) (ha₀ : ∀ i, ‖a i‖ ≤ A₀)
    (ha₁ : ∀ i, c * ‖η‖ < ‖v i‖ → ‖v i‖ ^ (N + 2 * k + q) * ‖a i‖ ≤ A₁) {s : G}
    (hs : HasSum (fun i ↦ a i • F (η - v i)) s) :
    (1 + ‖η‖) ^ N * ‖s‖ ≤ (A₀ * 2 ^ (N + q) * C₁ +
      C₀ * c⁻¹ ^ (N + k) * (2 ^ (N + 2 * k + q) * (A₀ + A₁))) * ∑' i, ((1 + ‖v i‖) ^ q)⁻¹ := by
  have hC₀ : 0 ≤ C₀ := (norm_nonneg (F 0)).trans (by simpa using hF 0)
  have hC₁ : 0 ≤ C₁ := (by positivity : 0 ≤ (1 + ‖η‖) ^ (N + q) * ‖F η‖).trans
    (hdecay η (hη (mem_closedBall_self (by positivity))))
  have hp : 0 < (1 + ‖η‖) ^ N := by positivity
  -- Each term is bounded by the constant times `(1 + ‖v i‖) ^ (-q) / (1 + ‖η‖) ^ N`.
  have hterm (i : ι) : ‖a i • F (η - v i)‖ ≤ (A₀ * 2 ^ (N + q) * C₁ +
      C₀ * c⁻¹ ^ (N + k) * (2 ^ (N + 2 * k + q) * (A₀ + A₁))) * ((1 + ‖v i‖) ^ q)⁻¹ /
        (1 + ‖η‖) ^ N := by
    rw [le_div_iff₀ hp, norm_smul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases hvi : ‖v i‖ ≤ c * ‖η‖
    · -- Small shifts: `1 + ‖v i‖ ≤ 1 + ‖η‖`, and `F` decays at order `N + q` near `η`.
      have hvη : 1 + ‖v i‖ ≤ 1 + ‖η‖ := by nlinarith [norm_nonneg η]
      calc ‖a i‖ * ‖F (η - v i)‖ * (1 + ‖η‖) ^ N * (1 + ‖v i‖) ^ q
          ≤ A₀ * ‖F (η - v i)‖ * (1 + ‖η‖) ^ N * (1 + ‖η‖) ^ q := by gcongr; exact ha₀ i
        _ = A₀ * ((1 + ‖η‖) ^ (N + q) * ‖F (η - v i)‖) := by rw [pow_add]; ring
        _ ≤ A₀ * (2 ^ (N + q) * C₁) := by
            gcongr A₀ * ?_
            exact one_add_norm_pow_mul_norm_apply_sub_le_of_norm_le hdecay hc1 hη hvi
        _ ≤ _ := le_add_of_le_of_nonneg (by rw [mul_assoc]) (by positivity)
    · -- Large shifts: the coefficient decays at order `N + 2 k + q` in `‖v i‖`.
      push Not at hvi
      have hav : (1 + ‖v i‖) ^ (N + 2 * k + q) * ‖a i‖ ≤ 2 ^ (N + 2 * k + q) * (A₀ + A₁) :=
        calc (1 + ‖v i‖) ^ (N + 2 * k + q) * ‖a i‖
            ≤ 2 ^ (N + 2 * k + q - 1) * (1 ^ (N + 2 * k + q) + ‖v i‖ ^ (N + 2 * k + q)) *
                ‖a i‖ := by
              gcongr; exact add_pow_le zero_le_one (norm_nonneg _) _
          _ = 2 ^ (N + 2 * k + q - 1) * (‖a i‖ + ‖v i‖ ^ (N + 2 * k + q) * ‖a i‖) := by ring
          _ ≤ 2 ^ (N + 2 * k + q) * (A₀ + A₁) := mul_le_mul
              (pow_le_pow_right₀ one_le_two (by omega)) (add_le_add (ha₀ i) (ha₁ i hvi))
              (by positivity) (by positivity)
      calc ‖a i‖ * ‖F (η - v i)‖ * (1 + ‖η‖) ^ N * (1 + ‖v i‖) ^ q
          = ‖a i‖ * ((1 + ‖η‖) ^ N * ‖F (η - v i)‖) * (1 + ‖v i‖) ^ q := by ring
        _ ≤ ‖a i‖ * (C₀ * c⁻¹ ^ (N + k) * (1 + ‖v i‖) ^ (N + 2 * k)) * (1 + ‖v i‖) ^ q := by
            gcongr ‖a i‖ * ?_ * _
            exact one_add_norm_pow_mul_norm_apply_sub_le_of_lt_norm hF N hc (by linarith) hvi
        _ = C₀ * c⁻¹ ^ (N + k) * ((1 + ‖v i‖) ^ (N + 2 * k + q) * ‖a i‖) := by
            rw [pow_add _ (N + 2 * k) q]; ring
        _ ≤ C₀ * c⁻¹ ^ (N + k) * (2 ^ (N + 2 * k + q) * (A₀ + A₁)) := by gcongr
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hbound := hs.norm_le_of_bounded ((hv.hasSum.mul_left _).div_const _) hterm
  rw [le_div_iff₀ hp] at hbound
  linarith

/-- *Rapid decay of a product on a cone.* If {lean}`g` decays rapidly on an open cone {lean}`Γ`
containing {lean}`a ζ₀ ≠ 0` and {lean}`h` grows at most polynomially, then
$`\zeta \mapsto g(a \zeta) \, h(b \zeta)` decays rapidly on an open cone containing {lean}`ζ₀`,
provided $`\|\zeta\| \le \|a \zeta\| + \|b \zeta\|`. The cone is that of the $`\zeta` with
$`a \zeta \in \Gamma` and $`\|b \zeta\| < c \|a \zeta\|`, on which $`\|\zeta\|` and $`\|b \zeta\|`
are at most $`(1 + c) \|a \zeta\|`. -/
theorem exists_cone_decay_mul {X A B 𝕜 : Type*} [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B]
    (a : X →L[ℝ] A) (b : X →L[ℝ] B) (hab : ∀ ζ, ‖ζ‖ ≤ ‖a ζ‖ + ‖b ζ‖) {Γ : Set A}
    (hΓ : IsOpen Γ) (hcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ, t • ξ ∈ Γ) {ζ₀ : X} (hζ₀ : a ζ₀ ∈ Γ)
    (ha₀ : a ζ₀ ≠ 0) {g : A → 𝕜} {h : B → 𝕜}
    (hg : ∀ N : ℕ, ∃ C, ∀ ξ ∈ Γ, (1 + ‖ξ‖) ^ N * ‖g ξ‖ ≤ C)
    (hh : ∃ (C : ℝ) (k : ℕ), ∀ η, ‖h η‖ ≤ C * (1 + ‖η‖) ^ k) :
    ∃ Γ' : Set X, IsOpen Γ' ∧ ζ₀ ∈ Γ' ∧ (∀ t : ℝ, 0 < t → ∀ ζ ∈ Γ', t • ζ ∈ Γ') ∧
      ∀ N : ℕ, ∃ C, ∀ ζ ∈ Γ', (1 + ‖ζ‖) ^ N * ‖g (a ζ) * h (b ζ)‖ ≤ C := by
  obtain ⟨C₀, k, hC₀⟩ := hh
  have hC₀' : 0 ≤ C₀ := by simpa using (norm_nonneg _).trans (hC₀ 0)
  have ha₀' : 0 < ‖a ζ₀‖ := norm_pos_iff.2 ha₀
  set c := ‖b ζ₀‖ / ‖a ζ₀‖ + 1 with hc_def
  have hc : 0 < c := by positivity
  refine ⟨a ⁻¹' Γ ∩ {ζ | ‖b ζ‖ < c * ‖a ζ‖},
    (hΓ.preimage a.continuous).inter (isOpen_lt (by fun_prop) (by fun_prop)), ⟨hζ₀, ?_⟩, ?_,
    fun N ↦ ?_⟩
  · have : c * ‖a ζ₀‖ = ‖b ζ₀‖ + ‖a ζ₀‖ := by
      rw [hc_def, add_mul, div_mul_cancel₀ _ ha₀'.ne', one_mul]
    simp only [mem_ofPred_eq, this]
    linarith
  · rintro t ht ζ ⟨h₁, h₂⟩
    refine ⟨by simpa using hcone t ht _ h₁, ?_⟩
    simp only [mem_ofPred_eq, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
    rw [mul_left_comm]
    exact mul_lt_mul_of_pos_left h₂ ht
  · obtain ⟨C, hC⟩ := hg (N + k)
    refine ⟨(1 + c) ^ (N + k) * C₀ * C, fun ζ ⟨h₁, h₂⟩ ↦ ?_⟩
    have h₂' : ‖b ζ‖ ≤ c * ‖a ζ‖ := h₂.le
    have hr : 0 ≤ ‖a ζ‖ := norm_nonneg _
    have hζ : 1 + ‖ζ‖ ≤ (1 + c) * (1 + ‖a ζ‖) := by nlinarith [hab ζ]
    have hb : 1 + ‖b ζ‖ ≤ (1 + c) * (1 + ‖a ζ‖) := by nlinarith
    have hh' : ‖h (b ζ)‖ ≤ C₀ * ((1 + c) * (1 + ‖a ζ‖)) ^ k :=
      (hC₀ _).trans (by gcongr)
    calc (1 + ‖ζ‖) ^ N * ‖g (a ζ) * h (b ζ)‖
        = (1 + ‖ζ‖) ^ N * ‖h (b ζ)‖ * ‖g (a ζ)‖ := by rw [norm_mul]; ring
      _ ≤ ((1 + c) * (1 + ‖a ζ‖)) ^ N * (C₀ * ((1 + c) * (1 + ‖a ζ‖)) ^ k) * ‖g (a ζ)‖ := by
          gcongr
      _ = (1 + c) ^ (N + k) * C₀ * ((1 + ‖a ζ‖) ^ (N + k) * ‖g (a ζ)‖) := by
          rw [mul_pow, mul_pow, pow_add, pow_add]
          ring
      _ ≤ (1 + c) ^ (N + k) * C₀ * C := by gcongr; exact hC _ h₁

/-- *Joint rapid decay of a product separated by a cone.* Let {lean}`p : X →L[ℝ] E` and suppose that
$`p \zeta` is at distance at least $`c (\|\xi\| + \|\zeta\|)` from every $`\xi \in \Gamma'` whenever
$`\zeta \notin \Gamma`, as in {name}`IsOpen.exists_cone_mul_add_le_norm_apply_sub`. If {lean}`F`
grows at most polynomially and decays rapidly on {lean}`Γ`, and {lean}`g` decays rapidly, then
$`g(\xi - p \zeta) \, F(\zeta)` decays rapidly in $`\xi \in \Gamma'` and in $`\zeta` jointly: for
$`\zeta \in \Gamma` both factors contribute, and for $`\zeta \notin \Gamma` the argument of
{lean}`g` is comparable to $`\|\xi\| + \|\zeta\|`. -/
theorem exists_one_add_norm_pow_mul_one_add_norm_pow_mul_norm_mul_le {X 𝕜 : Type*}
    [NormedSpace ℝ E] [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X] (p : X →L[ℝ] E)
    {Γ : Set X} {Γ' : Set E} {c : ℝ} (hc : 0 < c)
    (hsep : ∀ ξ ∈ Γ', ∀ ζ ∉ Γ, c * (‖ξ‖ + ‖ζ‖) ≤ ‖p ζ - ξ‖) {g : E → 𝕜} {F : X → 𝕜}
    (hg : ∀ N : ℕ, ∃ C, ∀ v, (1 + ‖v‖) ^ N * ‖g v‖ ≤ C)
    (hF : ∃ (C : ℝ) (k : ℕ), ∀ ζ, ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ k)
    (hFΓ : ∀ N : ℕ, ∃ C, ∀ ζ ∈ Γ, (1 + ‖ζ‖) ^ N * ‖F ζ‖ ≤ C) (N : ℕ) :
    ∃ C, ∀ ξ ∈ Γ', ∀ ζ, (1 + ‖ξ‖) ^ N * ((1 + ‖ζ‖) ^ N * ‖g (ξ - p ζ) * F ζ‖) ≤ C := by
  obtain ⟨C₀, k, hC₀⟩ := hF
  have hC₀' : 0 ≤ C₀ := by simpa using (norm_nonneg _).trans (hC₀ 0)
  obtain ⟨C₁, hC₁⟩ := hg N
  obtain ⟨C₂, hC₂⟩ := hFΓ (2 * N)
  obtain ⟨C₃, hC₃⟩ := hg (2 * N + k)
  have hC₁' : 0 ≤ C₁ := (by positivity : (0 : ℝ) ≤ (1 + ‖(0 : E)‖) ^ N * ‖g 0‖).trans (hC₁ 0)
  set M := ‖p‖
  set A := 1 + c⁻¹
  refine ⟨max ((1 + M) ^ N * (C₁ * C₂)) (C₀ * A ^ (2 * N + k) * C₃), fun ξ hξ ζ ↦ ?_⟩
  have hd : 0 ≤ ‖ξ - p ζ‖ := norm_nonneg _
  rw [norm_mul]
  by_cases hζ : ζ ∈ Γ
  · -- `1 + ‖ξ‖ ≤ (1 + M) (1 + ‖ξ - p ζ‖) (1 + ‖ζ‖)`, and `F` decays at `ζ`.
    have hξ' : ‖ξ‖ ≤ ‖ξ - p ζ‖ + M * ‖ζ‖ :=
      (norm_le_norm_sub_add ξ (p ζ)).trans (by gcongr; exact p.le_opNorm ζ)
    have hle : 1 + ‖ξ‖ ≤ (1 + M) * ((1 + ‖ξ - p ζ‖) * (1 + ‖ζ‖)) := by
      have hM : 0 ≤ M := norm_nonneg _
      nlinarith [norm_nonneg ζ, mul_nonneg hd (norm_nonneg ζ), mul_nonneg hM hd,
        mul_nonneg hM (mul_nonneg hd (norm_nonneg ζ))]
    calc (1 + ‖ξ‖) ^ N * ((1 + ‖ζ‖) ^ N * (‖g (ξ - p ζ)‖ * ‖F ζ‖))
        ≤ ((1 + M) * ((1 + ‖ξ - p ζ‖) * (1 + ‖ζ‖))) ^ N *
            ((1 + ‖ζ‖) ^ N * (‖g (ξ - p ζ)‖ * ‖F ζ‖)) := by gcongr
      _ = (1 + M) ^ N * (((1 + ‖ξ - p ζ‖) ^ N * ‖g (ξ - p ζ)‖) *
            ((1 + ‖ζ‖) ^ (2 * N) * ‖F ζ‖)) := by rw [mul_pow, mul_pow, two_mul, pow_add]; ring
      _ ≤ (1 + M) ^ N * (C₁ * C₂) := by gcongr; exacts [hC₁ _, hC₂ ζ hζ]
      _ ≤ _ := le_max_left _ _
  · -- Both `1 + ‖ξ‖` and `1 + ‖ζ‖` are at most `A (1 + ‖ξ - p ζ‖)`.
    have hs := hsep ξ hξ ζ hζ
    rw [norm_sub_rev] at hs
    have hsum : ‖ξ‖ + ‖ζ‖ ≤ c⁻¹ * ‖ξ - p ζ‖ := by rwa [le_inv_mul_iff₀ hc]
    have hcinv : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
    have hξ' : 1 + ‖ξ‖ ≤ A * (1 + ‖ξ - p ζ‖) := by
      nlinarith [norm_nonneg ζ, mul_nonneg hcinv hd]
    have hζ' : 1 + ‖ζ‖ ≤ A * (1 + ‖ξ - p ζ‖) := by
      nlinarith [norm_nonneg ξ, mul_nonneg hcinv hd]
    calc (1 + ‖ξ‖) ^ N * ((1 + ‖ζ‖) ^ N * (‖g (ξ - p ζ)‖ * ‖F ζ‖))
        ≤ (A * (1 + ‖ξ - p ζ‖)) ^ N * ((A * (1 + ‖ξ - p ζ‖)) ^ N *
            (‖g (ξ - p ζ)‖ * (C₀ * (A * (1 + ‖ξ - p ζ‖)) ^ k))) := by
          gcongr
          exact (hC₀ ζ).trans (by gcongr)
      _ = C₀ * A ^ (2 * N + k) * ((1 + ‖ξ - p ζ‖) ^ (2 * N + k) * ‖g (ξ - p ζ)‖) := by
          rw [mul_pow, mul_pow, two_mul, pow_add, pow_add, pow_add, pow_add]; ring
      _ ≤ C₀ * A ^ (2 * N + k) * C₃ := by gcongr; exact hC₃ _
      _ ≤ _ := le_max_right _ _


/-- *Finitely many open cones cover a closed cone.* Let {lean}`V` be a closed subset of a proper
real normed space closed under multiplication by positive reals. If every unit vector $`\xi` of
{lean}`V` lies in an open set $`\Gamma \xi` closed under multiplication by positive reals, then
finitely many of these cones cover every nonzero vector of {lean}`V`: the unit vectors of {lean}`V`
form a compact set. -/
theorem exists_finset_diff_singleton_subset_biUnion [NormedSpace ℝ E] [ProperSpace E] {V : Set E}
    (hV : IsClosed V) (hVcone : ∀ t : ℝ, 0 < t → ∀ η ∈ V, t • η ∈ V)
    {Γ : sphere (0 : E) 1 → Set E} (hΓ : ∀ ξ, IsOpen (Γ ξ))
    (hξΓ : ∀ ξ : sphere (0 : E) 1, (ξ : E) ∈ V → (ξ : E) ∈ Γ ξ)
    (hcone : ∀ ξ, ∀ t : ℝ, 0 < t → ∀ η ∈ Γ ξ, t • η ∈ Γ ξ) :
    ∃ t : Finset (sphere (0 : E) 1), V \ {0} ⊆ ⋃ ξ ∈ t, Γ ξ := by
  obtain ⟨t, ht⟩ := ((isCompact_sphere (0 : E) 1).inter_left hV).elim_finite_subcover Γ hΓ
    fun ζ hζ ↦ mem_iUnion.2 ⟨⟨ζ, hζ.2⟩, hξΓ _ hζ.1⟩
  refine ⟨t, fun η hη ↦ ?_⟩
  -- The direction of `η` lies in one of the finitely many cones, hence so does `η`.
  have hη' : 0 < ‖η‖ := norm_pos_iff.2 hη.2
  obtain ⟨ξ, hξt, hηξ⟩ := mem_iUnion₂.1 (ht (show ‖η‖⁻¹ • η ∈ V ∩ sphere (0 : E) 1 from
    ⟨hVcone _ (inv_pos.2 hη') η hη.1, by simp [norm_smul, inv_mul_cancel₀ hη'.ne']⟩))
  exact mem_iUnion₂.2 ⟨ξ, hξt, by
    simpa [smul_smul, mul_inv_cancel₀ hη'.ne'] using hcone ξ ‖η‖ hη' _ hηξ⟩

/-- *Finitely many open cones cover the nonzero vectors.* If every unit vector $`\xi` of a proper
real normed space lies in an open set $`\Gamma \xi` closed under multiplication by positive reals,
then finitely many of these cones cover every nonzero vector: the unit sphere is compact. -/
theorem exists_finset_compl_singleton_subset_biUnion [NormedSpace ℝ E] [ProperSpace E]
    {Γ : sphere (0 : E) 1 → Set E} (hΓ : ∀ ξ, IsOpen (Γ ξ)) (hξΓ : ∀ ξ, (ξ : E) ∈ Γ ξ)
    (hcone : ∀ ξ, ∀ t : ℝ, 0 < t → ∀ η ∈ Γ ξ, t • η ∈ Γ ξ) :
    ∃ t : Finset (sphere (0 : E) 1), {0}ᶜ ⊆ ⋃ ξ ∈ t, Γ ξ := by
  simpa [compl_eq_univ_sdiff] using exists_finset_diff_singleton_subset_biUnion isClosed_univ
    (fun _ _ _ _ ↦ mem_univ _) hΓ (fun ξ _ ↦ hξΓ ξ) hcone

/-- *A uniform bound from a finite cover.* If finitely many sets $`\Gamma \xi` cover the nonzero
elements of {lean}`V` and {lean}`f` is bounded by $`C \xi` on each $`\Gamma \xi`, then {lean}`f` is
bounded on all of {lean}`V` by a nonnegative constant. Combined with
{name}`TauCeti.exists_finset_diff_singleton_subset_biUnion`, this turns estimates on open cones
around each direction into one estimate on a closed cone. -/
theorem exists_forall_le_of_diff_singleton_subset_biUnion {X ι : Type*} [Zero X] {V : Set X}
    {t : Finset ι} {Γ : ι → Set X} (ht : V \ {0} ⊆ ⋃ ξ ∈ t, Γ ξ) {f : X → ℝ} {C : ι → ℝ}
    (hC : ∀ ξ ∈ t, ∀ η ∈ Γ ξ, f η ≤ C ξ) : ∃ C, 0 ≤ C ∧ ∀ η ∈ V, f η ≤ C := by
  have hsum : 0 ≤ ∑ ξ ∈ t, |C ξ| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨|f 0| + ∑ ξ ∈ t, |C ξ|, add_nonneg (abs_nonneg _) hsum, fun η hη ↦ ?_⟩
  rcases eq_or_ne η 0 with rfl | hη0
  · exact (le_abs_self _).trans (le_add_of_nonneg_right hsum)
  obtain ⟨ξ, hξt, hηΓ⟩ := mem_iUnion₂.1 (ht ⟨hη, hη0⟩)
  calc f η ≤ C ξ := hC ξ hξt η hηΓ
    _ ≤ |C ξ| := le_abs_self _
    _ ≤ ∑ ξ ∈ t, |C ξ| := Finset.single_le_sum (f := fun ξ ↦ |C ξ|) (fun _ _ ↦ abs_nonneg _) hξt
    _ ≤ |f 0| + ∑ ξ ∈ t, |C ξ| := le_add_of_nonneg_left (abs_nonneg _)

/-- *Finitely many neighbourhoods and cones over a compact set.* Given at each point $`x` of a
compact set {lean}`K` a neighbourhood $`U(x)` and an open set $`\Gamma x`, in a possibly different
space, containing {lean}`ξ` and closed under multiplication by positive reals, finitely many of the
interiors of the $`U(x)` cover {lean}`K`, and the intersection of the corresponding sets $`\Gamma x`
is again open, contains {lean}`ξ` and is closed under multiplication by positive reals. -/
theorem exists_finset_subset_biUnion_interior_and_isOpen_cone {X F : Type*}
    [TopologicalSpace X] [TopologicalSpace F] [SMul ℝ F] {K : Set X} {ξ : F} (hK : IsCompact K)
    {U : K → Set X} {Γ : K → Set F} (hU : ∀ x : K, U x ∈ nhds (x : X))
    (hΓ : ∀ x, IsOpen (Γ x)) (hξΓ : ∀ x, ξ ∈ Γ x)
    (hcone : ∀ x, ∀ t : ℝ, 0 < t → ∀ η ∈ Γ x, t • η ∈ Γ x) :
    ∃ t : Finset K, K ⊆ ⋃ x ∈ t, interior (U x) ∧ IsOpen (⋂ x ∈ t, Γ x) ∧ ξ ∈ ⋂ x ∈ t, Γ x ∧
      ∀ c : ℝ, 0 < c → ∀ η ∈ ⋂ x ∈ t, Γ x, c • η ∈ ⋂ x ∈ t, Γ x := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ interior (U x))
    (fun _ ↦ isOpen_interior) fun x hx ↦
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hU ⟨x, hx⟩)⟩
  exact ⟨t, ht, isOpen_biInter_finset fun x _ ↦ hΓ x, mem_iInter₂.2 fun x _ ↦ hξΓ x,
    fun c hc η hη ↦ mem_iInter₂.2 fun x hx ↦ hcone x c hc η (mem_iInter₂.1 hη x hx)⟩

open Pointwise in
/-- The negative $`-\Gamma` of a set closed under multiplication by positive reals is again closed
under multiplication by positive reals. -/
theorem forall_smul_mem_neg [Module ℝ E] {Γ : Set E}
    (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) :
    ∀ t : ℝ, 0 < t → ∀ η ∈ -Γ, t • η ∈ -Γ := fun t ht η hη ↦ by
  rw [Set.mem_neg, ← smul_neg]
  exact hcone t ht _ (Set.mem_neg.1 hη)

/-- The complement of a set closed under multiplication by positive reals is again closed under
multiplication by positive reals. -/
theorem forall_smul_mem_compl [Module ℝ E] {Γ : Set E}
    (hcone : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) :
    ∀ t : ℝ, 0 < t → ∀ η ∈ Γᶜ, t • η ∈ Γᶜ := fun t ht η hη htη ↦
  hη (by simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hcone t⁻¹ (inv_pos.2 ht) _ htη)

open Pointwise in
/-- The sum $`\Gamma_1 + \Gamma_2` of two sets closed under multiplication by positive reals is
again closed under multiplication by positive reals. -/
theorem forall_smul_mem_add [Module ℝ E] {Γ₁ Γ₂ : Set E}
    (hc₁ : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ₁, t • η ∈ Γ₁) (hc₂ : ∀ t : ℝ, 0 < t → ∀ η ∈ Γ₂, t • η ∈ Γ₂) :
    ∀ t : ℝ, 0 < t → ∀ η ∈ Γ₁ + Γ₂, t • η ∈ Γ₁ + Γ₂ := by
  rintro t ht _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨t • a, hc₁ t ht a ha, t • b, hc₂ t ht b hb, (smul_add t a b).symm⟩

/-- Adjoining $`0` to a set closed under multiplication by positive reals keeps it closed under
multiplication by positive reals. -/
theorem forall_smul_mem_insert_zero [Module ℝ E] {Γ : Set E}
    (hc : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Γ, t • ξ ∈ Γ) :
    ∀ t : ℝ, 0 < t → ∀ ξ ∈ insert 0 Γ, t • ξ ∈ insert 0 Γ := by
  rintro t ht ξ (rfl | hξ)
  · simp
  · exact Set.mem_insert_of_mem _ (hc t ht ξ hξ)

/-- The set $`\{0\}` is closed under multiplication by positive reals. -/
theorem forall_smul_mem_singleton_zero [Module ℝ E] :
    ∀ t : ℝ, 0 < t → ∀ ξ ∈ ({0} : Set E), t • ξ ∈ ({0} : Set E) := by
  rintro t - ξ rfl
  simp

section NormedSpace

variable [NormedSpace ℝ E]

open Topology in
/-- *An elliptic cone for a homogeneous function, uniformly near a point.* Let $`f (y, \eta)` be
continuous and positively homogeneous of degree {lean}`N` in $`\eta`. If {lean}`f (x, ξ) ≠ 0`, then
there are a neighbourhood $`U` of {lean}`x`, an open cone $`\Gamma` around {lean}`ξ` and $`c_0 > 0`
such that $`c_0 \|\eta\|^N \le \|f (y, \eta)\|` for every $`y \in U` and $`\eta \in \Gamma`. -/
theorem exists_nhds_cone_le_norm_of_continuous_of_homogeneous {f : E × E → ℂ}
    (hf : Continuous f) {N : ℕ}
    (hhom : ∀ y η : E, ∀ t : ℝ, 0 < t → f (y, t • η) = (t : ℂ) ^ N * f (y, η)) {x ξ : E}
    (hξ : f (x, ξ) ≠ 0) :
    ∃ U ∈ 𝓝 x, ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧ (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ y ∈ U, ∀ η ∈ Γ, c₀ * ‖η‖ ^ N ≤ ‖f (y, η)‖ := by
  -- `‖ξ‖ ^ N ≠ 0`: otherwise `ξ = 0` and `N ≠ 0`, and homogeneity forces `f (x, 0) = 0`.
  have hξN : 0 < ‖ξ‖ ^ N := by
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have h2 := congrArg norm (hhom x 0 2 two_pos)
        rw [smul_zero, norm_mul, norm_pow, Complex.norm_real, Real.norm_two] at h2
        have h2N : (2 : ℝ) ≤ 2 ^ N := le_self_pow₀ one_le_two hN.ne'
        exact absurd (norm_eq_zero.1 (by nlinarith [norm_nonneg (f (x, 0))])) hξ
    · exact pow_pos (norm_pos_iff.2 hξ0) N
  set c₀ : ℝ := ‖f (x, ξ)‖ / (2 * ‖ξ‖ ^ N)
  have hc₀ : 0 < c₀ := div_pos (norm_pos_iff.2 hξ) (by positivity)
  -- A product neighbourhood `U × V` of `(x, ξ)` on which `c₀ ‖η‖ ^ N < ‖f (y, η)‖`.
  have hO : IsOpen {p : E × E | c₀ * ‖p.2‖ ^ N < ‖f p‖} :=
    isOpen_lt (by fun_prop) hf.norm
  have hxξ : (x, ξ) ∈ {p : E × E | c₀ * ‖p.2‖ ^ N < ‖f p‖} := by
    simp only [mem_ofPred_eq, c₀]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hξN.ne']
    linarith [norm_pos_iff.2 hξ]
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hxξ)
  -- The cone over `interior V`.
  obtain ⟨Γ, hΓ, hξΓ, hcone, hmem⟩ :=
    isOpen_interior.exists_cone_exists_smul_mem (mem_interior_iff_mem_nhds.2 hV)
  refine ⟨U, hU, Γ, hΓ, hξΓ, hcone, c₀, hc₀, fun y hy η hη ↦ ?_⟩
  obtain ⟨t, ht, hη⟩ := hmem η hη
  have h : c₀ * ‖t • η‖ ^ N < ‖f (y, t • η)‖ := hUV (mk_mem_prod hy (interior_subset hη))
  rw [hhom y η t ht] at h
  simp only [norm_mul, norm_pow, Complex.norm_real, norm_smul, Real.norm_of_nonneg ht.le,
    mul_pow] at h
  refine (lt_of_mul_lt_mul_left ?_ (pow_pos ht N).le).le
  linarith

end NormedSpace

end TauCeti

namespace IsOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- *The directions of a cone at a point.* If $`\Gamma \subseteq E \times E` is closed in
$`\Omega \times (E \setminus \{0\})`, then for $`x \in \Omega` the directions $`\xi` with
$`(x, \xi) \in \Gamma`, together with $`0`, form a closed set. -/
theorem isClosed_insert_zero_setOf_mem {Ω : Set E} {Γ : Set (E × E)}
    (hΓ : IsOpen ((Ω ×ˢ {0}ᶜ) \ Γ)) {x : E} (hx : x ∈ Ω) :
    IsClosed (insert 0 {ξ | (x, ξ) ∈ Γ}) := by
  refine isOpen_compl_iff.1 ?_
  have h : (insert 0 {ξ | (x, ξ) ∈ Γ})ᶜ = (fun ξ ↦ (x, ξ)) ⁻¹' ((Ω ×ˢ {0}ᶜ) \ Γ) := by
    ext ξ
    simp [hx]
  rw [h]
  exact hΓ.preimage (by fun_prop)

/-- *A cone of directions avoiding {lean}`Γ` at a point avoids it nearby.* Let
$`\Gamma \subseteq E \times E` be closed in $`\Omega \times (E \setminus \{0\})`, closed under
positive scaling of the second component, with nonzero second components. If no nonzero direction of
the closed cone {lean}`A` is a direction of {lean}`Γ` at $`x_0 \in \Omega`, then $`U \times A` is
disjoint from {lean}`Γ` for a neighbourhood $`U` of {lean}`x₀`. -/
theorem exists_mem_nhds_disjoint_prod [ProperSpace E] {Ω : Set E} {Γ : Set (E × E)}
    (hΓ : IsOpen ((Ω ×ˢ {0}ᶜ) \ Γ)) (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ)
    (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0) {x₀ : E} (hx₀ : x₀ ∈ Ω) {A : Set E} (hA : IsClosed A)
    (hAcone : ∀ t : ℝ, 0 < t → ∀ a ∈ A, t • a ∈ A) (hA0 : ∀ a ∈ A, a ≠ 0 → (x₀, a) ∉ Γ) :
    ∃ U ∈ nhds x₀, Disjoint (U ×ˢ A) Γ := by
  set C : Set (E × E) := {x₀} ×ˢ (A ∩ sphere 0 1)
  have hC : IsCompact C := isCompact_singleton.prod ((isCompact_sphere 0 1).inter_left hA)
  have hCsub : C ⊆ (Ω ×ˢ {0}ᶜ) \ Γ := by
    rintro ⟨x, a⟩ ⟨hx, ha, ha1⟩
    rw [mem_singleton_iff] at hx
    subst hx
    have ha0 : a ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨a, ha1⟩
    exact ⟨⟨hx₀, ha0⟩, hA0 a ha ha0⟩
  obtain ⟨δ, hδ, hδsub⟩ := hC.exists_thickening_subset_open hΓ hCsub
  refine ⟨ball x₀ δ, ball_mem_nhds _ hδ, disjoint_left.2 ?_⟩
  rintro ⟨x, a⟩ ⟨hx, ha⟩ hxa
  have ha0 : a ≠ 0 := hΓ0 _ hxa
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hmem : (x, ‖a‖⁻¹ • a) ∈ thickening δ C := by
    refine mem_thickening_iff.2 ⟨(x₀, ‖a‖⁻¹ • a), ⟨rfl, hAcone _ (inv_pos.2 hna) a ha, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']
    · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact mem_ball.1 hx
  exact (hδsub hmem).2 (hcone _ hxa _ (inv_pos.2 hna))

/-- *A cone of directions far from {lean}`Γ` at a point.* Let $`\Gamma \subseteq E \times E` be as
in {name}`IsOpen.exists_mem_nhds_disjoint_prod`. For $`\theta > 0`, the directions $`a` at distance
at least $`\theta \|a\|` from the directions of {lean}`Γ` at $`x_0 \in \Omega` (with $`0` adjoined)
form a closed cone $`A` such that $`U \times A` is disjoint from {lean}`Γ` for a neighbourhood $`U`
of {lean}`x₀`; the directions outside $`A` are within $`\theta \|a\|` of those of {lean}`Γ` at
{lean}`x₀`. -/
theorem exists_mem_nhds_cone_disjoint_prod_infDist_lt [ProperSpace E] {Ω : Set E}
    {Γ : Set (E × E)} (hΓ : IsOpen ((Ω ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) {θ : ℝ} (hθ : 0 < θ) :
    ∃ U ∈ nhds x₀, ∃ A : Set E, IsClosed A ∧ (∀ t : ℝ, 0 < t → ∀ a ∈ A, t • a ∈ A) ∧
      Disjoint (U ×ˢ A) Γ ∧ ∀ a ∉ A, infDist a (insert 0 {ξ | (x₀, ξ) ∈ Γ}) < θ * ‖a‖ := by
  set Z : Set E := insert 0 {ξ | (x₀, ξ) ∈ Γ}
  have hZc : ∀ t : ℝ, 0 < t → ∀ z ∈ Z, t • z ∈ Z :=
    TauCeti.forall_smul_mem_insert_zero fun t ht _ hξ ↦ hcone _ hξ t ht
  set A : Set E := {a | θ * ‖a‖ ≤ infDist a Z}
  have hA : IsClosed A :=
    isClosed_le (continuous_const.mul continuous_norm) (continuous_infDist_pt Z)
  have hAc : ∀ t : ℝ, 0 < t → ∀ a ∈ A, t • a ∈ A := fun t ht a ha ↦ by
    simp only [A, mem_ofPred_eq, infDist_smul_of_smul_mem hZc ht, norm_smul,
      Real.norm_of_nonneg ht.le] at ha ⊢
    nlinarith
  have hAΓ : ∀ a ∈ A, a ≠ 0 → (x₀, a) ∉ Γ := fun a ha ha0 hmem ↦ by
    have h0 : infDist a Z = 0 := infDist_zero_of_mem (Or.inr hmem)
    have : 0 < θ * ‖a‖ := by have := norm_pos_iff.2 ha0; positivity
    exact (lt_irrefl (0 : ℝ)) (this.trans_le (h0 ▸ ha))
  obtain ⟨U, hU, hUΓ⟩ := hΓ.exists_mem_nhds_disjoint_prod hcone hΓ0 hx₀ hA hAc hAΓ
  exact ⟨U, hU, A, hA, hAc, hUΓ, fun a ha ↦ by simpa [A] using ha⟩

end IsOpen

namespace ContinuousLinearMap

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E}

/-- *A linear map is bounded below on a closed cone where it has no zeros.* Let {lean}`V` be a
closed subset of a proper real normed space closed under multiplication by positive reals. If a
continuous linear map {lean}`L` vanishes on no nonzero vector of {lean}`V`, then
$`\|\eta\| \le c \|L \eta\|` on {lean}`V` for some $`c \ge 0`: the norm of {lean}`L` has a positive
minimum on the compact set of unit vectors of {lean}`V`. -/
theorem exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp (L : E →L[ℝ] F)
    (hV : IsClosed V) (hVcone : ∀ t : ℝ, 0 < t → ∀ η ∈ V, t • η ∈ V)
    (hL : ∀ η ∈ V, L η = 0 → η = 0) : ∃ c, 0 ≤ c ∧ ∀ η ∈ V, ‖η‖ ≤ c * ‖L η‖ := by
  set S := V ∩ sphere (0 : E) 1
  -- The direction of a nonzero vector of `V` is a unit vector of `V`.
  have hdir {η : E} (hη : η ∈ V) (hη0 : η ≠ 0) : ‖η‖⁻¹ • η ∈ S :=
    ⟨hVcone _ (inv_pos.2 (norm_pos_iff.2 hη0)) η hη,
      by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hη0)]⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · -- Here `V ⊆ {0}`.
    refine ⟨0, le_rfl, fun η hη ↦ ?_⟩
    by_contra h
    have hη0 : η ≠ 0 := fun h0 ↦ h (by simp [h0])
    exact (hS ▸ hdir hη hη0 : _ ∈ (∅ : Set E))
  obtain ⟨ξ₀, hξ₀, hmin⟩ := ((isCompact_sphere (0 : E) 1).inter_left hV).exists_isMinOn hS
    (continuous_norm.comp L.continuous).continuousOn
  have hm : 0 < ‖L ξ₀‖ := norm_pos_iff.2 fun h ↦ by
    simpa [hL ξ₀ hξ₀.1 h] using hξ₀.2
  refine ⟨‖L ξ₀‖⁻¹, inv_nonneg.2 hm.le, fun η hη ↦ ?_⟩
  rcases eq_or_ne η 0 with rfl | hη0
  · simp
  have h := hmin (hdir hη hη0)
  simp only [mem_ofPred_eq, Function.comp_apply, map_smul, norm_smul, norm_inv, norm_norm] at h
  rw [inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 hη0)] at h
  rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
  exact h

/-- *Having no zeros on a closed cone is an open condition.* Let {lean}`V` be a closed subset of a
proper real normed space closed under multiplication by positive reals. The continuous linear maps
that vanish on no nonzero vector of {lean}`V` form an open set: such a map $`L_0` satisfies
$`\|\eta\| \le c \|L_0 \eta\|` on {lean}`V`
({name}`ContinuousLinearMap.exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp`),
and every $`L` with $`c \|L - L_0\| < 1` still has no zeros there. -/
theorem isOpen_setOf_forall_mem_apply_eq_zero_imp (hV : IsClosed V)
    (hVcone : ∀ t : ℝ, 0 < t → ∀ η ∈ V, t • η ∈ V) :
    IsOpen {L : E →L[ℝ] F | ∀ η ∈ V, L η = 0 → η = 0} := by
  refine Metric.isOpen_iff.2 fun L₀ hL₀ ↦ ?_
  obtain ⟨c, hc, hle⟩ :=
    L₀.exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp hV hVcone hL₀
  refine ⟨(c + 1)⁻¹, by positivity, fun L hL η hη hLη ↦ norm_eq_zero.1 (le_antisymm ?_ ?_)⟩
  · -- `‖η‖ ≤ c ‖L₀ η‖ = c ‖(L₀ - L) η‖ ≤ c ‖L - L₀‖ ‖η‖`, with `c ‖L - L₀‖ < 1`.
    rw [Metric.mem_ball, dist_eq_norm] at hL
    have hnorm : ‖L₀ η‖ ≤ ‖L - L₀‖ * ‖η‖ := by
      simpa [hLη, norm_sub_rev] using (L - L₀).le_opNorm η
    have hlt : c * ‖L - L₀‖ < 1 := by
      calc c * ‖L - L₀‖ ≤ c * (c + 1)⁻¹ := by gcongr
        _ < 1 := by rw [mul_inv_lt_iff₀ (by positivity)]; linarith
    nlinarith [hle η hη, norm_nonneg η, norm_nonneg (L - L₀),
      mul_le_mul_of_nonneg_left hnorm hc]
  · exact norm_nonneg η

/-- *The image of a closed cone under a linear map without zeros on it is closed.* If a continuous
linear map {lean}`L` on a proper real normed space vanishes on no nonzero vector of a closed cone
{lean}`V`, then $`L '' V` is closed: {lean}`L` is bounded below on {lean}`V`
({name}`ContinuousLinearMap.exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp`),
so it tends to infinity along {lean}`V` ({name}`TauCeti.isClosed_image_of_tendsto_cobounded`). -/
theorem isClosed_image_of_isClosed_cone_of_apply_eq_zero_imp (L : E →L[ℝ] F) (hV : IsClosed V)
    (hVcone : ∀ t : ℝ, 0 < t → ∀ η ∈ V, t • η ∈ V) (hL : ∀ η ∈ V, L η = 0 → η = 0) :
    IsClosed (L '' V) := by
  obtain ⟨c, hc, hle⟩ :=
    L.exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp hV hVcone hL
  refine TauCeti.isClosed_image_of_tendsto_cobounded hV L.continuous.continuousOn ?_
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_norm_cobounded_atTop.mono_left inf_le_left).atTop_div_const (by positivity :
      (0 : ℝ) < c + 1))
  filter_upwards [mem_inf_of_right (mem_principal_self V)] with η hη
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hle η hη, norm_nonneg η, norm_nonneg (L η)]

end ContinuousLinearMap
