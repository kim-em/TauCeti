/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Hermitian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.LowerEnvelope
import scripts.DocRoles

set_option doc.verso true

/-!
# The minimum principle for the Hermitian part of a field of two-forms

Let $`V` be a finite-dimensional real inner product space with an almost complex structure $`J`, and
let $`F \colon E \to \Lambda^2 V` be a field of two-vectors on a finite-dimensional real inner
product space $`E`, such as the curvature $`i F_a` of a connection read in a flat chart. Its
Hermitian part $`B_x(v, w) = (F(x)(v, J w) + F(x)(w, J v)) / 2`
({name}`TauCeti.AlmostComplexStructure.hermitianForm`) is a field of symmetric bilinear forms, and a
lower bound $`B \ge -C g` controls the anti-self-dual part of $`F` in dimension four
({name}`TauCeti.AlmostComplexStructure.norm_smul_sub_hodgeStar_le_of_forall_le_hermitianForm_apply_self`).
For the curvature of large-parameter Seiberg–Witten solutions this gives Taubes's refined bound
$`|F_a^-| \le (r / (4 \sqrt{2})) w_+ + C`
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature")}`TauCeti.SeibergWitten.norm_smul_sub_hodgeStar_le`).

This file proves the lower bound on $`B` by the minimum principle for its least eigenvalue
({name}`TauCeti.min_mul_norm_sq_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn`). Over a compact
set $`K`, if $`B \ge m` on unit vectors over $`\operatorname{frontier}(K)`, and at each interior
point $`x` and each unit vector $`v` minimizing $`B_x(w, w)` over the unit sphere with
$`B_x(v, v) < \min m (-k / c_0)` there are a local unit section $`w` through $`v`, $`C^2` at $`x`,
and a drift vector $`b` satisfying the barrier inequality

$`\Delta (B_\cdot(w(\cdot), w(\cdot)))(x) + D(B_\cdot(w(\cdot), w(\cdot)))(x)(b) \le c(x) \cdot B_x(v, v) + k`,
$`c x \ge c_0 > 0`, $`k \ge 0`,

then $`B_x(v, v) \ge \min(m, -k / c_0) \|v\|^2` throughout $`K` (the theorem
{forward (full := TauCeti.AlmostComplexStructure.min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul_add)}`min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul_add`
in the namespace {name}`TauCeti.AlmostComplexStructure`). The barrier inequality is only required at
minimizing unit vectors, that is at eigenvectors for the least eigenvalue of $`B_x`; no regularity
of that eigenvalue across eigenvalue crossings is needed. Here $`J` is a fixed almost complex
structure on the fiber $`V`, as after trivializing by a unitary frame, and $`w` may be any $`C^2`
local unit section through $`v`, for instance one that is constant in that trivialization. The
regularity hypotheses are on $`F` itself: continuity on $`K`, and $`C^2` regularity at the interior
points where the least eigenvalue drops below $`\min m (-k / c_0)`.

The weak form (the theorem
{forward (full := TauCeti.AlmostComplexStructure.mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_nonpos)}`mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_nonpos`
in the same namespace) asks, at minimizing unit vectors $`v` with $`B_x(v, v) < m`, only for
$`\Delta (B_\cdot(w(\cdot), w(\cdot)))(x) + D(B_\cdot(w(\cdot), w(\cdot)))(x)(b) \le 0` with a drift
vector $`\|b\| \le \beta`, and concludes $`B_x(v, v) \ge m \|v\|^2` on $`K`. It covers barrier
inequalities $`\Delta (B_\cdot(w(\cdot), w(\cdot))) \le c \cdot B_x(v, v)` whose coefficient
$`c \ge 0` may vanish, at the level $`m \le 0`.

The positive lower bound $`c_0` on the potential cannot be met where $`c` vanishes, as at the zeros
of the section $`\alpha` in the barrier inequality
$`\Delta B(v, v) = (r / 2) |\alpha|^2 B(v, v) - r |\nabla_v \alpha|^2` of the flat limits. The weak
form with a nonnegative potential
{forward (full := TauCeti.AlmostComplexStructure.min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul)}`min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul`
only asks $`c x \ge 0`, with $`k = 0` and drift vectors of bounded norm, and concludes
$`B_x(v, v) \ge \min(m, 0) \|v\|^2`. With a source $`k \ge 0` and no drift, on a set $`K` inside a
ball of radius $`R` in a space of dimension $`n`, the theorem
{forward (full := TauCeti.AlmostComplexStructure.min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_le_mul_add)}`min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_le_mul_add`
asks $`\Delta (B_\cdot(w(\cdot), w(\cdot)))(x) \le c(x) \cdot B_x(v, v) + k` with $`c x \ge 0` and
concludes $`B_x(v, v) \ge (\min(m, 0) - k R^2 / (2 n)) \|v\|^2`.

All four rest on the continuity and regularity of $`y \mapsto B_y(v y, w y)` along fields of
vectors,
{name (full := TauCeti.AlmostComplexStructure.continuousOn_hermitianForm_apply)}`continuousOn_hermitianForm_apply`
and
{name (full := TauCeti.AlmostComplexStructure.contDiffAt_hermitianForm_apply)}`contDiffAt_hermitianForm_apply`
of {module}`TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Hermitian`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* R. S. Hamilton, _Four-manifolds with positive curvature operator_, J. Differential Geom. 24
  (1986), 153–179, §4.
-/

public section

open InnerProductSpace Laplacian Metric Filter Topology

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- *The minimum principle for the Hermitian part of a field of two-forms.* Let {lean}`F` be
continuous on a compact set {lean}`K`, with Hermitian part $`B_x` given by {lean}`J.hermitianForm`
applied to $`F(x)`. Suppose that $`B_x(v, v) \ge m` for {lean}`x ∈ frontier K` and unit {lean}`v`,
and that at each interior point {lean}`x` and each unit {lean}`v` minimizing $`B_x(u, u)` over the
unit sphere with $`B_x(v, v) < \min m (-k / c_0)`, {lean}`F` is $`C^2` at {lean}`x`,
{lean}`c x ≥ c₀`, and there are a local section $`w` of the unit sphere through {lean}`v`, $`C^2` at
{lean}`x`, and a drift vector $`b` with
$`\Delta (B_\cdot(w(\cdot), w(\cdot)))(x) + D(B_\cdot(w(\cdot), w(\cdot)))(x)(b) \le c(x) \cdot B_x(v, v) + k`,
where $`c_0 > 0` and $`k \ge 0`. Then $`B_x(v, v) \ge \min(m, -k / c_0) \|v\|^2` for every
$`x \in K` and every {lean}`v`. -/
theorem min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul_add
    (J : AlmostComplexStructure V) {K : Set E} (hK : IsCompact K) {F : E → ⋀[ℝ]^2 V} {c : E → ℝ}
    {m k c₀ : ℝ} (hc₀ : 0 < c₀) (hk : 0 ≤ k) (hFc : ContinuousOn F K)
    (hFd : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < min m (-(k / c₀)) → ContDiffAt ℝ 2 F x)
    (hc : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < min m (-(k / c₀)) → c₀ ≤ c x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < min m (-(k / c₀)) →
      ∃ w : E → V, w x = v ∧ (∀ᶠ y in 𝓝 x, w y ∈ sphere (0 : V) 1) ∧ ContDiffAt ℝ 2 w x ∧
        ∃ b : E, Δ (fun y ↦ J.hermitianForm (F y) (w y) (w y)) x +
          fderiv ℝ (fun y ↦ J.hermitianForm (F y) (w y) (w y)) x b ≤
            c x * J.hermitianForm (F x) v v + k)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm (F x) v v) :
    ∀ ⦃x⦄, x ∈ K → ∀ v, min m (-(k / c₀)) * ‖v‖ ^ 2 ≤ J.hermitianForm (F x) v v := by
  refine min_mul_norm_sq_le_of_laplacian_add_fderiv_le_mul_add_of_isMinOn
    (B := fun x ↦ J.hermitianForm (F x)) hK hc₀ hk ?_ hc (fun x hx v hv hmin hlt ↦ ?_) hbdry
  · exact J.continuousOn_hermitianForm_apply (hFc.comp continuousOn_fst Set.mapsTo_fst_prod)
      continuousOn_snd continuousOn_snd
  · obtain ⟨w, hwx, hw, hwd, b, hle⟩ := hsuper hx hv hmin hlt
    refine ⟨w, hwx, hw, ?_, b, hle⟩
    exact J.contDiffAt_hermitianForm_apply (hFd hx hv hmin hlt) hwd hwd

/-- *The weak minimum principle for the Hermitian part of a field of two-forms.* Let {lean}`F` be
continuous on a compact set {lean}`K` in a nontrivial space {lean}`E`, with Hermitian part $`B_x`
given by {lean}`J.hermitianForm` applied to $`F(x)`. Suppose that $`B_x(v, v) \ge m` for
{lean}`x ∈ frontier K` and unit {lean}`v`, and that at each interior point {lean}`x` and each unit
{lean}`v` minimizing $`B_x(u, u)` over the unit sphere with $`B_x(v, v) < m`, {lean}`F` is $`C^2` at
{lean}`x` and there are a local section $`w` of the unit sphere through {lean}`v`, $`C^2` at
{lean}`x`, and a drift vector $`b` with $`\|b\| \le \beta` and
$`\Delta (B_\cdot(w(\cdot), w(\cdot)))(x) + D(B_\cdot(w(\cdot), w(\cdot)))(x)(b) \le 0`. Then
$`B_x(v, v) \ge m \|v\|^2` for every $`x \in K` and every {lean}`v`. -/
theorem mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_nonpos [Nontrivial E]
    (J : AlmostComplexStructure V) {K : Set E} (hK : IsCompact K) {F : E → ⋀[ℝ]^2 V}
    {m β : ℝ} (hFc : ContinuousOn F K)
    (hFd : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < m → ContDiffAt ℝ 2 F x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < m →
      ∃ w : E → V, w x = v ∧ (∀ᶠ y in 𝓝 x, w y ∈ sphere (0 : V) 1) ∧ ContDiffAt ℝ 2 w x ∧
        ∃ b : E, ‖b‖ ≤ β ∧ Δ (fun y ↦ J.hermitianForm (F y) (w y) (w y)) x +
          fderiv ℝ (fun y ↦ J.hermitianForm (F y) (w y) (w y)) x b ≤ 0)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm (F x) v v) :
    ∀ ⦃x⦄, x ∈ K → ∀ v, m * ‖v‖ ^ 2 ≤ J.hermitianForm (F x) v v := by
  refine mul_norm_sq_le_of_laplacian_add_fderiv_nonpos_of_isMinOn
    (B := fun x ↦ J.hermitianForm (F x)) (β := β) hK ?_ (fun x hx v hv hmin hlt ↦ ?_) hbdry
  · exact J.continuousOn_hermitianForm_apply (hFc.comp continuousOn_fst Set.mapsTo_fst_prod)
      continuousOn_snd continuousOn_snd
  · obtain ⟨w, hwx, hw, hwd, b, hb, hle⟩ := hsuper hx hv hmin hlt
    refine ⟨w, hwx, hw, ?_, b, hb, hle⟩
    exact J.contDiffAt_hermitianForm_apply (hFd hx hv hmin hlt) hwd hwd

/-- *The weak minimum principle for the Hermitian part of a field of two-forms, with a nonnegative
potential.* Let {lean}`F` be continuous on a compact set {lean}`K` in a nontrivial space {lean}`E`,
with Hermitian part $`B_x` given by {lean}`J.hermitianForm` applied to $`F(x)`. Suppose that
$`B_x(v, v) \ge m` for {lean}`x ∈ frontier K` and unit {lean}`v`, and that at each interior point
{lean}`x` and each unit {lean}`v` minimizing $`B_x(u, u)` over the unit sphere with
$`B_x(v, v) < \min m 0`, {lean}`F` is $`C^2` at {lean}`x`, {lean}`c x ≥ 0`, and there are a local
section $`w` of the unit sphere through {lean}`v`, $`C^2` at {lean}`x`, and a drift vector $`b` with
$`\|b\| \le \beta` and
$`\Delta (B_\cdot(w(\cdot), w(\cdot)))(x) + D(B_\cdot(w(\cdot), w(\cdot)))(x)(b) \le c(x) \cdot B_x(v, v)`.
Then $`B_x(v, v) \ge \min(m, 0) \|v\|^2` for every $`x \in K` and every {lean}`v`. The potential
{lean}`c` may vanish, as it does at the zeros of the section in the barrier inequality of Taubes's
curvature estimate. -/
theorem min_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_add_fderiv_le_mul
    [Nontrivial E] (J : AlmostComplexStructure V) {K : Set E} (hK : IsCompact K)
    {F : E → ⋀[ℝ]^2 V} {c : E → ℝ} {m β : ℝ} (hFc : ContinuousOn F K)
    (hFd : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < min m 0 → ContDiffAt ℝ 2 F x)
    (hc : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < min m 0 → 0 ≤ c x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < min m 0 →
      ∃ w : E → V, w x = v ∧ (∀ᶠ y in 𝓝 x, w y ∈ sphere (0 : V) 1) ∧ ContDiffAt ℝ 2 w x ∧
        ∃ b : E, ‖b‖ ≤ β ∧ Δ (fun y ↦ J.hermitianForm (F y) (w y) (w y)) x +
          fderiv ℝ (fun y ↦ J.hermitianForm (F y) (w y) (w y)) x b ≤
            c x * J.hermitianForm (F x) v v)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm (F x) v v) :
    ∀ ⦃x⦄, x ∈ K → ∀ v, min m 0 * ‖v‖ ^ 2 ≤ J.hermitianForm (F x) v v := by
  refine min_mul_norm_sq_le_of_laplacian_add_fderiv_le_mul_of_isMinOn
    (B := fun x ↦ J.hermitianForm (F x)) (β := β) hK ?_ hc (fun x hx v hv hmin hlt ↦ ?_) hbdry
  · exact J.continuousOn_hermitianForm_apply (hFc.comp continuousOn_fst Set.mapsTo_fst_prod)
      continuousOn_snd continuousOn_snd
  · obtain ⟨w, hwx, hw, hwd, b, hb, hle⟩ := hsuper hx hv hmin hlt
    refine ⟨w, hwx, hw, ?_, b, hb, hle⟩
    exact J.contDiffAt_hermitianForm_apply (hFd hx hv hmin hlt) hwd hwd

/-- *The weak minimum principle for the Hermitian part of a field of two-forms, with a nonnegative
potential and a source.* Let {lean}`F` be continuous on a compact set {lean}`K` lying in the closed
ball of radius {lean}`R` about {lean}`y₀` in a nontrivial space {lean}`E` of dimension $`n`, with
Hermitian part $`B_x` given by {lean}`J.hermitianForm` applied to $`F(x)`. Suppose that
$`B_x(v, v) \ge m` for {lean}`x ∈ frontier K` and unit {lean}`v`, and that at each interior point
{lean}`x` and each unit {lean}`v` minimizing $`B_x(u, u)` over the unit sphere with
$`B_x(v, v) < \min m 0`, {lean}`F` is $`C^2` at {lean}`x`, {lean}`c x ≥ 0`, and there is a local
section $`w` of the unit sphere through {lean}`v`, $`C^2` at {lean}`x`, with
$`\Delta (B_\cdot(w(\cdot), w(\cdot)))(x) \le c(x) \cdot B_x(v, v) + k`, where $`k \ge 0`. Then
$`B_x(v, v) \ge (\min(m, 0) - k R^2 / (2 n)) \|v\|^2` for every $`x \in K` and every {lean}`v`. The
potential {lean}`c` may vanish, as at the zeros of the section in the barrier inequality of a forced
flat limit, where it cannot absorb the source {lean}`k`. -/
theorem min_sub_mul_norm_sq_le_hermitianForm_apply_self_of_laplacian_le_mul_add [Nontrivial E]
    (J : AlmostComplexStructure V) {K : Set E} (hK : IsCompact K) {y₀ : E} {R : ℝ}
    (hKR : K ⊆ closedBall y₀ R) {F : E → ⋀[ℝ]^2 V} {c : E → ℝ} {m k : ℝ} (hk : 0 ≤ k)
    (hFc : ContinuousOn F K)
    (hFd : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < min m 0 → ContDiffAt ℝ 2 F x)
    (hc : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < min m 0 → 0 ≤ c x)
    (hsuper : ∀ ⦃x⦄, x ∈ interior K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      IsMinOn (fun u ↦ J.hermitianForm (F x) u u) (sphere 0 1) v →
      J.hermitianForm (F x) v v < min m 0 →
      ∃ w : E → V, w x = v ∧ (∀ᶠ y in 𝓝 x, w y ∈ sphere (0 : V) 1) ∧ ContDiffAt ℝ 2 w x ∧
        Δ (fun y ↦ J.hermitianForm (F y) (w y) (w y)) x ≤
          c x * J.hermitianForm (F x) v v + k)
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → ∀ ⦃v⦄, v ∈ sphere (0 : V) 1 →
      m ≤ J.hermitianForm (F x) v v) :
    ∀ ⦃x⦄, x ∈ K → ∀ v,
      (min m 0 - k * R ^ 2 / (2 * Module.finrank ℝ E)) * ‖v‖ ^ 2 ≤
        J.hermitianForm (F x) v v := by
  refine min_sub_mul_norm_sq_le_of_laplacian_le_mul_add_of_isMinOn
    (B := fun x ↦ J.hermitianForm (F x)) hK hKR hk ?_ hc (fun x hx v hv hmin hlt ↦ ?_) hbdry
  · exact J.continuousOn_hermitianForm_apply (hFc.comp continuousOn_fst Set.mapsTo_fst_prod)
      continuousOn_snd continuousOn_snd
  · obtain ⟨w, hwx, hw, hwd, hle⟩ := hsuper hx hv hmin hlt
    refine ⟨w, hwx, hw, ?_, hle⟩
    exact J.contDiffAt_hermitianForm_apply (hFd hx hv hmin hlt) hwd hwd

end TauCeti.AlmostComplexStructure
