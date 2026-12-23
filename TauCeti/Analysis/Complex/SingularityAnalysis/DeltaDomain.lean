/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import TauCeti.Analysis.Normed.Group.NearbyNorm
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import scripts.DocRoles

set_option doc.verso true

/-!
# Δ-domains

A Δ-domain is an open disc of radius $`R` from which a closed sector with vertex $`1`, opening away
from the origin, has been removed:
$`\Delta(\varphi, R) = \{z \mid \|z\| < R,\ z \ne 1,\ \varphi < |\arg(z - 1)|\}`. For
$`0 < \varphi < \pi / 2` and $`R > 1` this is the domain on which the transfer theorems of
singularity analysis assume a generating function to be holomorphic: it contains the open unit disc
and reaches beyond the unit circle everywhere except near the singularity $`1`. The Δ-domain at a
point $`\zeta` is the image of $`\Delta(\varphi, R)` under $`z \mapsto \zeta z`, written as the
preimage $`\{z \mid z / \zeta \in \Delta(\varphi, R)\}`.

This file proves the geometry that contour arguments on Δ-domains use. A Δ-domain is open for all
parameters, is star-shaped about $`0` for $`0 \le \varphi` (so that Cauchy's integral formula on
star-shaped domains applies to it), contains the open unit disc for $`\varphi \le \pi / 2` and
$`1 \le R`, and has the singularity $`1` in its closure for $`\varphi < \pi` and $`1 \le R`. For
$`0 \le \varphi \le \pi` the domain is also described without the discontinuous argument, by the
continuous strict inequality $`\operatorname{Re}(z - 1) < \|z - 1\| \cos \varphi`
({forward}`TauCeti.mem_deltaDomain_iff_re_lt`).

## Main definitions

* {forward_lean}`TauCeti.deltaDomain φ R`: the Δ-domain $`\Delta(\varphi, R)` at $`1`.
* {forward_lean}`TauCeti.deltaDomainAt ζ φ R`: the Δ-domain at $`\zeta`.

## Main results

* {forward}`TauCeti.isOpen_deltaDomain`, {forward}`TauCeti.starConvex_deltaDomain`,
  {forward}`TauCeti.ball_subset_deltaDomain`, {forward}`TauCeti.one_mem_closure_deltaDomain`, and
  their conjunction {forward}`TauCeti.deltaDomain_basic`.
* {forward}`TauCeti.deltaDomainAt_eq_image`: for $`\zeta \ne 0`, the Δ-domain at $`\zeta` is the
  image of $`\Delta(\varphi, R)` under multiplication by $`\zeta`;
  {forward}`TauCeti.isOpen_deltaDomainAt`, {forward}`TauCeti.starConvex_deltaDomainAt`,
  {forward}`TauCeti.ball_subset_deltaDomainAt` and {forward}`TauCeti.mem_closure_deltaDomainAt`
  transport the geometry.
* {forward}`TauCeti.exists_pos_closedBall_subset_deltaDomain`: near $`1`, a narrower Δ-domain
  $`\Delta(\varphi', R)`, $`\varphi < \varphi'`, keeps the closed discs of radius
  $`\kappa \|1 - z\|` about its points inside $`\Delta(\varphi, R)`.

## References

* P. Flajolet and R. Sedgewick, _Analytic Combinatorics_, Definition VI.1, p. 389.
* R. Pemantle, M. C. Wilson and S. Melczer, _Analytic Combinatorics in Several Variables_,
  §3.4, p. 71.
-/

public section

open Complex Metric Set
open scoped Real

namespace TauCeti

/-- The Δ-domain $`\Delta(\varphi, R) = \{z \mid \|z\| < R,\ z \ne 1,\ \varphi < |\arg(z - 1)|\}`:
the open disc of radius {lean}`R` with the closed sector $`\{1 + w \mid |\arg w| \le \varphi\}`
removed (Flajolet–Sedgewick, Definition VI.1). It is a Δ-domain at $`1` in the sense of singularity
analysis when $`0 < \varphi < \pi / 2` and $`1 < R`. -/
def deltaDomain (φ R : ℝ) : Set ℂ :=
  {z | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |arg (z - 1)|}

/-- The Δ-domain at {lean}`ζ`, $`\{z \mid z / \zeta \in \Delta(\varphi, R)\}`. For $`\zeta \ne 0` it
is the image of $`\Delta(\varphi, R)` under $`z \mapsto \zeta z`
({forward}`TauCeti.deltaDomainAt_eq_image`). For $`\zeta = 0` it is {name}`univ` or
{lean}`(∅ : Set ℂ)`, since $`z / 0 = 0`. -/
def deltaDomainAt (ζ : ℂ) (φ R : ℝ) : Set ℂ :=
  {z | z / ζ ∈ deltaDomain φ R}

variable {φ φ' R R' x : ℝ} {z w ζ : ℂ}

/-- Membership in $`\Delta(\varphi, R)`, unfolded. -/
@[simp]
theorem mem_deltaDomain : z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ z ≠ 1 ∧ φ < |arg (z - 1)| :=
  Iff.rfl

/-- Membership in the Δ-domain at {lean}`ζ`, unfolded. -/
@[simp]
theorem mem_deltaDomainAt : z ∈ deltaDomainAt ζ φ R ↔ z / ζ ∈ deltaDomain φ R :=
  Iff.rfl

/-! ### The Δ-domain at $`1` -/

/-- For $`0 \le \varphi` the condition $`z \ne 1` in $`\Delta(\varphi, R)` is implied by the angle
condition, because {lean}`arg 0 = 0`. -/
theorem mem_deltaDomain_iff_of_nonneg (hφ : 0 ≤ φ) :
    z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ φ < |arg (z - 1)| := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ?_, h.2⟩⟩
  rintro rfl
  simp only [sub_self, arg_zero, abs_zero] at h
  linarith [h.2]

/-- For $`0 \le \varphi \le \pi`, membership in $`\Delta(\varphi, R)` is a strict inequality between
continuous functions: $`z - 1` lies outside the closed cone
{lean}`{w : ℂ | ‖w‖ * Real.cos φ ≤ w.re}`. -/
theorem mem_deltaDomain_iff_re_lt (hφ : 0 ≤ φ) (hφπ : φ ≤ π) :
    z ∈ deltaDomain φ R ↔ ‖z‖ < R ∧ (z - 1).re < ‖z - 1‖ * Real.cos φ := by
  rw [mem_deltaDomain_iff_of_nonneg hφ]
  refine and_congr_right' ?_
  rw [← not_le, ← not_le, abs_le, ← mem_Icc, arg_mem_Icc_iff_norm_mul_cos_le_re ⟨hφ, hφπ⟩]

/-- For $`0 \le \varphi`, $`\Delta(\varphi, R)` avoids the ray $`[1, \infty)`: $`1 - z` lies in the
slit plane, so that the principal powers and logarithm of $`1 - z` are holomorphic on
$`\Delta(\varphi, R)`. -/
theorem one_sub_mem_slitPlane_of_mem_deltaDomain (hφ : 0 ≤ φ) (hz : z ∈ deltaDomain φ R) :
    1 - z ∈ slitPlane := by
  have harg : arg (z - 1) ≠ 0 := fun h ↦ by
    have := hz.2.2
    simp only [h, abs_zero] at this
    linarith
  rw [Ne, arg_eq_zero_iff, not_and_or, not_le] at harg
  rw [mem_slitPlane_iff]
  rcases harg with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

/-- $`\Delta(\varphi, R)` is empty for $`\pi \le \varphi`, since $`|\arg| \le \pi`. -/
theorem deltaDomain_eq_empty (hφ : π ≤ φ) : deltaDomain φ R = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦ (hz.2.2.trans_le (abs_arg_le_pi _)).not_ge hφ

/-- For $`\varphi < 0` the angle condition is void and $`\Delta(\varphi, R)` is the disc of radius
{lean}`R` punctured at $`1`; this degenerate case is not star-shaped about $`0` when $`1 < R`. -/
theorem deltaDomain_of_neg (hφ : φ < 0) : deltaDomain φ R = ball 0 R \ {1} := by
  ext z
  simp only [mem_deltaDomain, mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hφ.trans_le (abs_nonneg _)⟩⟩

/-- $`\Delta(\varphi, R)` is antitone in the angle {lean}`φ` and monotone in the radius {lean}`R`.
-/
theorem deltaDomain_subset_deltaDomain (hφ : φ' ≤ φ) (hR : R ≤ R') :
    deltaDomain φ R ⊆ deltaDomain φ' R' :=
  fun _ hz ↦ ⟨hz.1.trans_le hR, hz.2.1, hφ.trans_lt hz.2.2⟩

/-- A real point $`x < 1` with $`|x| < R` lies in $`\Delta(\varphi, R)` for every $`\varphi < \pi`,
since {lean}`arg (x - 1) = π`. In particular $`0` and $`-1` lie in $`\Delta(\varphi, R)` once
$`1 < R`. -/
theorem ofReal_mem_deltaDomain (hφ : φ < π) (hx : x < 1) (hxR : |x| < R) :
    (x : ℂ) ∈ deltaDomain φ R := by
  have harg : arg ((x : ℂ) - 1) = π := by
    rw [← ofReal_one, ← ofReal_sub, arg_ofReal_of_neg (by linarith)]
  refine ⟨by rwa [norm_real, Real.norm_eq_abs], ?_, ?_⟩
  · exact_mod_cast hx.ne
  · rwa [harg, abs_of_pos Real.pi_pos]

/-- $`0 \in \Delta(\varphi, R)` for $`\varphi < \pi` and $`0 < R`. -/
theorem zero_mem_deltaDomain (hφ : φ < π) (hR : 0 < R) : (0 : ℂ) ∈ deltaDomain φ R := by
  simpa using ofReal_mem_deltaDomain (x := 0) hφ zero_lt_one (by simpa using hR)

/-- $`\Delta(\varphi, R)` is open, for all {lean}`φ` and {lean}`R`. -/
theorem isOpen_deltaDomain (φ R : ℝ) : IsOpen (deltaDomain φ R) := by
  rcases lt_or_ge φ 0 with hφ | hφ
  · rw [deltaDomain_of_neg hφ]
    exact isOpen_ball.sdiff isClosed_singleton
  rcases le_or_gt φ π with hφπ | hφπ
  · have : deltaDomain φ R = {z | ‖z‖ < R} ∩ {z | (z - 1).re < ‖z - 1‖ * Real.cos φ} := by
      ext z
      exact mem_deltaDomain_iff_re_lt hφ hφπ
    rw [this]
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_re.comp (continuous_sub_right 1))
        ((continuous_norm.comp (continuous_sub_right 1)).mul continuous_const))
  · rw [deltaDomain_eq_empty hφπ.le]
    exact isOpen_empty

/-- For $`0 \le \varphi`, $`\Delta(\varphi, R)` is star-shaped about $`0`. For
$`\pi / 2 \le \varphi` it is even convex, being the intersection of a disc with a convex open
sector; for $`\varphi < 0` it is the punctured disc of {name}`TauCeti.deltaDomain_of_neg`, which is
not star-shaped about $`0` when $`1 < R`. -/
theorem starConvex_deltaDomain (hφ : 0 ≤ φ) : StarConvex ℝ 0 (deltaDomain φ R) := by
  rcases le_or_gt π φ with hπ | hφπ
  · rw [deltaDomain_eq_empty hπ]
    exact starConvex_empty 0
  have hc₁ : Real.cos φ ≤ 1 := Real.cos_le_one φ
  have hc₀ : -1 < Real.cos φ := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hφ le_rfl hφπ
  intro z hz a b ha hb hab
  have hnorm (w : ℂ) : ‖(b : ℂ) * w‖ = b * ‖w‖ := by rw [norm_mul, Complex.norm_of_nonneg hb]
  rw [mem_deltaDomain_iff_re_lt hφ hφπ.le] at hz
  rw [smul_zero, zero_add, mem_deltaDomain_iff_re_lt hφ hφπ.le, real_smul, hnorm]
  obtain ⟨hzR, hzφ⟩ := hz
  have hb₁ : b ≤ 1 := by linarith
  refine ⟨(mul_le_of_le_one_left (norm_nonneg z) hb₁).trans_lt hzR, ?_⟩
  rcases hb.eq_or_lt with rfl | hb₀
  · simpa using hc₀
  -- Write `b z - 1 = b (z - 1) - (1 - b)` and bound its norm from both sides.
  have hsplit : (b : ℂ) * z - 1 = (b : ℂ) * (z - 1) - ((1 - b : ℝ) : ℂ) := by
    push_cast
    ring
  have hn1 : ‖((1 - b : ℝ) : ℂ)‖ = 1 - b := Complex.norm_of_nonneg (by linarith)
  have hup := norm_sub_le ((b : ℂ) * (z - 1)) ((1 - b : ℝ) : ℂ)
  have hlow := norm_sub_norm_le ((b : ℂ) * (z - 1)) ((1 - b : ℝ) : ℂ)
  rw [← hsplit, hnorm, hn1] at hup hlow
  have hre : ((b : ℂ) * z - 1).re = b * (z - 1).re - (1 - b) := by
    simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re]
    ring
  have h1 : b * (z - 1).re < b * (‖z - 1‖ * Real.cos φ) := mul_lt_mul_of_pos_left hzφ hb₀
  rw [hre]
  rcases le_or_gt 0 (Real.cos φ) with hc | hc
  · nlinarith [mul_le_mul_of_nonneg_right hlow hc]
  · nlinarith [mul_le_mul_of_nonpos_right hup hc.le]

/-- For $`\varphi \le \pi / 2` and $`1 \le R`, $`\Delta(\varphi, R)` contains the open unit disc:
there $`\operatorname{Re}(z - 1) < 0`, so $`|\arg (z - 1)| > \pi / 2`. -/
theorem ball_subset_deltaDomain (hφ : φ ≤ π / 2) (hR : 1 ≤ R) :
    ball (0 : ℂ) 1 ⊆ deltaDomain φ R := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hre : (z - 1).re < 0 := by
    rw [sub_re, one_re]
    linarith [re_le_norm z]
  refine ⟨hz.trans_le hR, fun h ↦ by simp [h] at hz, ?_⟩
  exact hφ.trans_lt (not_le.mp fun h ↦ (abs_arg_le_pi_div_two_iff.mp h).not_gt hre)

/-- For $`\varphi < \pi` and $`1 \le R`, the vertex $`1` lies in the closure of
$`\Delta(\varphi, R)`: it is the limit of the real points $`1 - t`, $`t \to 0^+`. -/
theorem one_mem_closure_deltaDomain (hφ : φ < π) (hR : 1 ≤ R) :
    (1 : ℂ) ∈ closure (deltaDomain φ R) := by
  have hseg : MapsTo ((↑) : ℝ → ℂ) (Ioo 0 1) (deltaDomain φ R) := fun x hx ↦
    ofReal_mem_deltaDomain hφ hx.2 (by rw [abs_of_pos hx.1]; linarith [hx.2])
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact right_mem_Icc.mpr zero_le_one
  simpa using map_mem_closure continuous_ofReal h1 hseg

/-- *Basic geometry of Δ-domains.* For $`0 \le \varphi \le \pi / 2` and $`1 \le R`,
$`\Delta(\varphi, R)` is open, star-shaped about $`0`, contains the open unit disc and has $`1` in
its closure (Flajolet–Sedgewick, Definition VI.1). -/
theorem deltaDomain_basic (hφ : 0 ≤ φ) (hφ' : φ ≤ π / 2) (hR : 1 ≤ R) :
    IsOpen (deltaDomain φ R) ∧ StarConvex ℝ 0 (deltaDomain φ R) ∧
      ball (0 : ℂ) 1 ⊆ deltaDomain φ R ∧ (1 : ℂ) ∈ closure (deltaDomain φ R) :=
  ⟨isOpen_deltaDomain φ R, starConvex_deltaDomain hφ, ball_subset_deltaDomain hφ' hR,
    one_mem_closure_deltaDomain (hφ'.trans_lt (by linarith [Real.pi_pos])) hR⟩

/-! ### The Δ-domain at a point -/

/-- The Δ-domain at {lean}`ζ` is the preimage of $`\Delta(\varphi, R)` under $`z \mapsto z / \zeta`.
-/
theorem deltaDomainAt_eq_preimage : deltaDomainAt ζ φ R = (· / ζ) ⁻¹' deltaDomain φ R :=
  ext fun _ ↦ mem_deltaDomainAt

/-- The Δ-domain at $`1` is $`\Delta(\varphi, R)`. -/
@[simp]
theorem deltaDomainAt_one : deltaDomainAt 1 φ R = deltaDomain φ R := by
  ext z
  simp only [mem_deltaDomainAt, div_one]

/-- Since $`z / 0 = 0`, the Δ-domain at $`0` is everything as soon as $`0 \in \Delta(\varphi, R)`,
which holds for $`\varphi < \pi` and $`0 < R`. -/
theorem deltaDomainAt_zero (hφ : φ < π) (hR : 0 < R) : deltaDomainAt 0 φ R = univ :=
  eq_univ_of_forall fun z ↦ by
    rw [mem_deltaDomainAt, div_zero]
    exact zero_mem_deltaDomain hφ hR

/-- The Δ-domain at {lean}`ζ` is empty for $`\pi \le \varphi`, for every {lean}`ζ`. -/
theorem deltaDomainAt_eq_empty (hφ : π ≤ φ) : deltaDomainAt ζ φ R = ∅ := by
  rw [deltaDomainAt_eq_preimage, deltaDomain_eq_empty hφ, preimage_empty]

/-- For $`\zeta \ne 0`, $`\zeta w` lies in the Δ-domain at {lean}`ζ` exactly when
$`w \in \Delta(\varphi, R)`; this is how a function on the Δ-domain at {lean}`ζ` is rescaled to one
on $`\Delta(\varphi, R)`. -/
theorem mul_mem_deltaDomainAt_iff (hζ : ζ ≠ 0) :
    ζ * w ∈ deltaDomainAt ζ φ R ↔ w ∈ deltaDomain φ R := by
  rw [mem_deltaDomainAt, mul_div_cancel_left₀ w hζ]

/-- For $`\zeta \ne 0`, the Δ-domain at {lean}`ζ` is the image of $`\Delta(\varphi, R)` under
$`z \mapsto \zeta z`. -/
theorem deltaDomainAt_eq_image (hζ : ζ ≠ 0) :
    deltaDomainAt ζ φ R = (ζ * ·) '' deltaDomain φ R := by
  ext z
  refine ⟨fun hz ↦ ⟨z / ζ, hz, mul_div_cancel₀ z hζ⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact (mul_mem_deltaDomainAt_iff hζ).mpr hw

/-- The Δ-domain at {lean}`ζ` is antitone in the angle {lean}`φ` and monotone in the radius
{lean}`R`. -/
theorem deltaDomainAt_subset_deltaDomainAt (hφ : φ' ≤ φ) (hR : R ≤ R') :
    deltaDomainAt ζ φ R ⊆ deltaDomainAt ζ φ' R' :=
  fun _ hz ↦ deltaDomain_subset_deltaDomain hφ hR hz

/-- The Δ-domain at {lean}`ζ` is open, for all {lean}`ζ`, {lean}`φ` and {lean}`R`. -/
theorem isOpen_deltaDomainAt (ζ : ℂ) (φ R : ℝ) : IsOpen (deltaDomainAt ζ φ R) := by
  rw [deltaDomainAt_eq_preimage]
  exact (isOpen_deltaDomain φ R).preimage (continuous_id.div_const ζ)

/-- For $`0 \le \varphi`, the Δ-domain at {lean}`ζ` is star-shaped about $`0`. -/
theorem starConvex_deltaDomainAt (hφ : 0 ≤ φ) :
    StarConvex ℝ 0 (deltaDomainAt ζ φ R) := by
  have hlin : IsLinearMap ℝ fun z : ℂ ↦ z / ζ :=
    ⟨fun x y ↦ add_div x y ζ, fun c x ↦ by simp [real_smul, mul_div_assoc]⟩
  rw [deltaDomainAt_eq_preimage]
  exact StarConvex.is_linear_preimage (by simpa using starConvex_deltaDomain hφ) hlin

/-- For $`\varphi \le \pi / 2` and $`1 \le R`, the Δ-domain at {lean}`ζ` contains the open disc of
radius $`\|\zeta\|`. -/
theorem ball_subset_deltaDomainAt (hφ : φ ≤ π / 2) (hR : 1 ≤ R) :
    ball (0 : ℂ) ‖ζ‖ ⊆ deltaDomainAt ζ φ R := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hζ : 0 < ‖ζ‖ := (norm_nonneg z).trans_lt hz
  refine ball_subset_deltaDomain hφ hR ?_
  rw [mem_ball_zero_iff, norm_div, div_lt_one hζ]
  exact hz

/-- For $`\varphi < \pi` and $`1 \le R`, the point {lean}`ζ` lies in the closure of the Δ-domain at
{lean}`ζ`. -/
theorem mem_closure_deltaDomainAt (hφ : φ < π) (hR : 1 ≤ R) :
    ζ ∈ closure (deltaDomainAt ζ φ R) := by
  rcases eq_or_ne ζ 0 with rfl | hζ
  · rw [deltaDomainAt_zero hφ (zero_lt_one.trans_le hR), closure_univ]
    exact mem_univ _
  simpa using map_mem_closure (continuous_const_mul ζ) (one_mem_closure_deltaDomain hφ hR)
    fun w hw ↦ (mul_mem_deltaDomainAt_iff hζ).mpr hw

/-! ### Discs inside a Δ-domain -/

/-- *Discs in a Δ-domain.* For $`\varphi < \varphi'` and $`1 < R` there are $`0 < \kappa \le 1 / 2`
and $`\delta > 0` such that the closed disc of radius $`\kappa \|1 - z\|` about every point $`z` of
$`\Delta(\varphi', R)` with $`\|1 - z\| < \delta` lies in $`\Delta(\varphi, R)`. -/
theorem exists_pos_closedBall_subset_deltaDomain (hφ : φ < φ') (hR : 1 < R) :
    ∃ κ > 0, κ ≤ 1 / 2 ∧ ∃ δ > 0, ∀ z ∈ deltaDomain φ' R, ‖1 - z‖ < δ →
      closedBall z (κ * ‖1 - z‖) ⊆ deltaDomain φ R := by
  -- First the angle condition: the discs stay in `Δ(φ, R)` as long as they stay in `ball 0 R`.
  obtain ⟨κ, hκ, hκ2, hang⟩ : ∃ κ > 0, κ ≤ 1 / 2 ∧ ∀ z ∈ deltaDomain φ' R,
      ∀ w ∈ closedBall z (κ * ‖1 - z‖), ‖w‖ < R → w ∈ deltaDomain φ R := by
    rcases le_or_gt φ' 0 with h0 | h0
    · refine ⟨1 / 2, by norm_num, le_rfl, fun z hz w hw hwR => ?_⟩
      rw [deltaDomain_of_neg (hφ.trans_le h0)]
      refine ⟨mem_ball_zero_iff.2 hwR, fun hw1 => ?_⟩
      rw [mem_singleton_iff] at hw1
      rw [hw1, mem_closedBall, dist_comm, dist_eq_norm] at hw
      have : 0 < ‖1 - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.1.symm)
      linarith [norm_sub_rev z 1]
    rcases le_or_gt π φ' with hπ | hπ
    · exact ⟨1 / 2, by norm_num, le_rfl, fun z hz => by simp [deltaDomain_eq_empty hπ] at hz⟩
    set ψ := max φ 0
    have hψ : Real.cos φ' < Real.cos ψ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (le_max_right _ _) hπ.le (max_lt hφ h0)
    refine ⟨min (1 / 2) ((Real.cos ψ - Real.cos φ') / 2), lt_min (by norm_num) (by linarith),
      min_le_left _ _, fun z hz w hw hwR => ?_⟩
    have hκ' := min_le_right (1 / 2 : ℝ) ((Real.cos ψ - Real.cos φ') / 2)
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_deltaDomain_iff_re_lt h0.le hπ.le] at hz
    have hzw : ‖1 - z‖ = ‖z - 1‖ := norm_sub_rev _ _
    -- The cone `(u).re < ‖u‖ cos ψ` contains the disc of radius `κ ‖z - 1‖` about `z - 1`.
    have hre : (w - 1).re ≤ (z - 1).re + ‖w - z‖ := by
      have := re_le_norm (w - z)
      simp only [sub_re] at this ⊢
      linarith
    have hcos : -‖w - z‖ ≤ (‖w - 1‖ - ‖z - 1‖) * Real.cos ψ := by
      have h1 : |‖w - 1‖ - ‖z - 1‖| ≤ ‖w - z‖ := by
        simpa using abs_norm_sub_norm_le (w - 1) (z - 1)
      have h2 := abs_mul (‖w - 1‖ - ‖z - 1‖) (Real.cos ψ)
      have h3 := mul_le_of_le_one_right (abs_nonneg (‖w - 1‖ - ‖z - 1‖)) (Real.abs_cos_le_one ψ)
      linarith [neg_abs_le ((‖w - 1‖ - ‖z - 1‖) * Real.cos ψ)]
    have hκz := mul_le_mul_of_nonneg_right hκ' (norm_nonneg (z - 1))
    refine deltaDomain_subset_deltaDomain (le_max_left φ 0) le_rfl ?_
    rw [mem_deltaDomain_iff_re_lt (le_max_right _ _) ((max_le hφ.le h0.le).trans hπ.le)]
    refine ⟨hwR, ?_⟩
    nlinarith [hz.2, norm_nonneg (z - 1)]
  -- Then the radius: `‖w‖ ≤ 1 + ‖1 - w‖ ≤ 1 + 2 ‖1 - z‖ < R`.
  refine ⟨κ, hκ, hκ2, (R - 1) / 2, by linarith, fun z hz hzδ w hw => hang z hz w hw ?_⟩
  have h1 := (norm_sub_mem_Icc_of_mem_closedBall hκ2 hw).2
  have h2 := norm_le_norm_add_norm_sub' w 1
  rw [norm_one, norm_sub_rev] at h2
  linarith

end TauCeti
