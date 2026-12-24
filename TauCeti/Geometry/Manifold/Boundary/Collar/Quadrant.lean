/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadrant charts and local collars at corners

Let $`F` be a metric space with a point $`0`. A space locally modelled on the _quadrant_
$`[0, \infty) \times [0, \infty) \times F` near a point has a _corner_ there: its boundary, the
points where one of the two first coordinates vanishes, is the union of the two faces
$`\{0\} \times [0, \infty) \times F` and $`[0, \infty) \times \{0\} \times F`, which meet in
$`\{0\} \times \{0\} \times F`. Topologically a corner is no different from a point of a face. The
map

$`(a, b, z) \mapsto (\min a b, a - b, z)`

is a homeomorphism of $`\mathbb{R} \times \mathbb{R} \times F`, with inverse
$`(u, v, z) \mapsto (u + \max v 0, u + \max (-v) 0, z)`, which carries the closed quadrant onto the
closed half-space $`[0, \infty) \times \mathbb{R} \times F`, its boundary onto the face
$`\{0\} \times \mathbb{R} \times F`, and the open quadrant onto the open half-space
({forward}`TauCeti.quadrantFoldHomeomorph`). This file uses it to transfer the two facts of
{module}`TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall` from half-balls to quadrants.

* *Charts from compactness at a corner.* Let $`L` be a topological space, $`w \in L` and
  $`\Xi : L \to \mathbb{R} \times \mathbb{R} \times F` a map that is continuous and injective on a
  compact neighbourhood of $`w`, with both of its first two coordinates nonnegative there. Suppose
  that the points $`s` of the open quadrant near $`0` are hit, $`\Xi(\Lambda(s)) = s`, by points
  $`\Lambda s` that converge to $`w` as $`s` tends to $`0`. Then an open neighbourhood of $`w` is
  homeomorphic to a half-ball $`[0, \delta) \times B(0, \delta)` of
  $`\mathbb{R} \times (\mathbb{R} \times F)`, by the folded map
  $`\rho \mapsto (\min(\Xi(\rho)_1, \Xi(\rho)_2), \Xi(\rho)_1 - \Xi(\rho)_2, \Xi(\rho)_3)`, whose
  first coordinate vanishes exactly where one of the first two coordinates of $`\Xi` does
  ({forward}`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn_quadrant`).
* *Collars at a corner.* If moreover a subset $`B` of $`L` is cut out near $`w` by the vanishing of
  one of the first two coordinates of $`\Xi`, as the boundary of a compactified space of
  trajectories is near a trajectory broken twice, then the points of $`B` near $`w` have a collar in
  $`L` whose points of positive depth lie outside $`B`
  ({forward}`TauCeti.exists_isCollar_of_injOn_quadrant`). This is the local collar of M. Brown's
  collaring theorem ({name}`TauCeti.IsLocallyCollared`) at a corner.

The two nonnegative coordinates are meant to be gluing parameters: near a trajectory broken twice,
a compactified space of Morse trajectories is read by the gluing parameters at the two breaks and
by coordinates on the twice-broken trajectories nearby.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

/-- *Folding the quadrant onto the half-space.* The homeomorphism
$`(a, b, z) \mapsto (\min a b, a - b, z)` of $`\mathbb{R} \times (\mathbb{R} \times E)`, with
inverse $`(u, v, z) \mapsto (u + \max v 0, u + \max (-v) 0, z)`. It carries the open quadrant
$`0 < a, 0 < b` onto the open half-space $`0 < u`
({forward}`TauCeti.preimage_quadrantFoldHomeomorph_setOf_pos`). -/
def quadrantFoldHomeomorph (E : Type*) [TopologicalSpace E] : ℝ × (ℝ × E) ≃ₜ ℝ × (ℝ × E) where
  toFun s := (min s.1 s.2.1, s.1 - s.2.1, s.2.2)
  invFun s := (s.1 + max s.2.1 0, s.1 + max (-s.2.1) 0, s.2.2)
  left_inv s := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> rcases le_total s.1 s.2.1 with h | h <;> simp [h]
  right_inv s := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> rcases le_total s.2.1 0 with h | h <;> simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- {name}`TauCeti.quadrantFoldHomeomorph` sends $`(a, b, z)` to $`(\min(a, b), a - b, z)`. -/
@[simp]
theorem quadrantFoldHomeomorph_apply {E : Type*} [TopologicalSpace E] (s : ℝ × (ℝ × E)) :
    quadrantFoldHomeomorph E s = (min s.1 s.2.1, s.1 - s.2.1, s.2.2) :=
  (rfl)

/-- The inverse of {name}`TauCeti.quadrantFoldHomeomorph` sends $`(u, v, z)` to
{forward_lean}`(u + max v 0, u + max (-v) 0, z)`. -/
@[simp]
theorem quadrantFoldHomeomorph_symm_apply {E : Type*} [TopologicalSpace E] (s : ℝ × (ℝ × E)) :
    (quadrantFoldHomeomorph E).symm s = (s.1 + max s.2.1 0, s.1 + max (-s.2.1) 0, s.2.2) :=
  (rfl)

/-- {name}`TauCeti.quadrantFoldHomeomorph` carries the open quadrant $`0 < a, 0 < b` onto the open
half-space $`0 < u`. -/
theorem preimage_quadrantFoldHomeomorph_setOf_pos {E : Type*} [TopologicalSpace E] :
    quadrantFoldHomeomorph E ⁻¹' {s | 0 < s.1} = {s | 0 < s.1 ∧ 0 < s.2.1} := by
  ext s
  simp [lt_min_iff]

variable {L F : Type*} [TopologicalSpace L] [MetricSpace F] [Zero F]

/-- *A half-ball chart at a corner, from a locally injective map.* Let
$`\Xi : L \to \mathbb{R} \times (\mathbb{R} \times F)` be continuous and injective on a compact
neighbourhood {lean}`N` of {lean}`w`, with nonnegative first two coordinates on {lean}`N`. If the
points $`s` of the open quadrant $`0 < s_1, 0 < s_2` near $`0` are values $`\Xi(\Lambda(s)) = s`,
where $`\Lambda s` tends to {lean}`w` as $`s` tends to $`0` (so that {lean}`Ξ w = 0`), then the
folded map

$`\rho \mapsto (\min(\Xi(\rho)_1, \Xi(\rho)_2), \Xi(\rho)_1 - \Xi(\rho)_2, \Xi(\rho)_3)`

maps an open neighbourhood of {lean}`w` inside {lean}`N` homeomorphically onto a half-ball
$`[0, \delta) \times B(0, \delta)`, and its first coordinate vanishes exactly where one of the first
two coordinates of {lean}`Ξ` does. -/
theorem exists_homeomorph_Ico_prod_ball_of_injOn_quadrant {Ξ : L → ℝ × (ℝ × F)} {w : L}
    {N : Set L} (hNw : N ∈ 𝓝 w) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N) (hinj : InjOn Ξ N)
    (hnonneg : ∀ ρ ∈ N, 0 ≤ (Ξ ρ).1 ∧ 0 ≤ (Ξ ρ).2.1)
    {Λ : ℝ × (ℝ × F) → L} (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : ℝ × F) δ : Set (ℝ × (ℝ × F)))),
      IsOpen O ∧ w ∈ O ∧ O ⊆ N ∧ 0 < δ ∧
      (∀ ρ, (χ ρ : ℝ × (ℝ × F)) = (min (Ξ ρ).1 (Ξ ρ).2.1, (Ξ ρ).1 - (Ξ ρ).2.1, (Ξ ρ).2.2)) ∧
      ∀ ρ, (χ ρ : ℝ × (ℝ × F)).1 = 0 ↔ (Ξ ρ).1 = 0 ∨ (Ξ ρ).2.1 = 0 := by
  -- Fold the quadrant onto the half-space, and read `Ξ` through the fold. The unfolding carries
  -- the open half-space near `0` into the open quadrant near `0`.
  have hU : Tendsto (quadrantFoldHomeomorph F).symm (𝓝[{s | 0 < s.1}] 0)
      (𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((quadrantFoldHomeomorph F).symm.continuous.tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs ↦ ?_⟩
    rw [← preimage_quadrantFoldHomeomorph_setOf_pos, mem_preimage, Homeomorph.apply_symm_apply]
    exact hs
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, hχ⟩ := exists_homeomorph_Ico_prod_ball_of_injOn
    (Ξ := quadrantFoldHomeomorph F ∘ Ξ) hNw hNc
    ((quadrantFoldHomeomorph F).continuous.comp_continuousOn hcont)
    ((quadrantFoldHomeomorph F).injective.comp_injOn hinj)
    (fun ρ hρ ↦ le_min (hnonneg ρ hρ).1 (hnonneg ρ hρ).2)
    (Λ := Λ ∘ (quadrantFoldHomeomorph F).symm) (hΛ.comp hU)
    ((hU.eventually hΞΛ).mono fun s hs ↦ by simp only [comp_apply, hs, Homeomorph.apply_symm_apply])
  refine ⟨O, δ, χ, hO, hwO, hON, hδ, hχ, fun ρ ↦ ?_⟩
  -- On the closed quadrant, `min a b` vanishes exactly on the two faces.
  obtain ⟨ha, hb⟩ := hnonneg ρ (hON ρ.property)
  rw [hχ]
  exact min_eq_iff.trans ⟨Or.imp And.left And.left,
    Or.imp (fun h ↦ ⟨h, h ▸ hb⟩) (fun h ↦ ⟨h, h ▸ ha⟩)⟩

/-- *Local collars at a corner.* Let $`B \subseteq L`, {lean}`w` a point of {lean}`B`, and
$`\Xi : L \to \mathbb{R} \times (\mathbb{R} \times F)` continuous and injective on a compact
neighbourhood {lean}`N` of {lean}`w`, with nonnegative first two coordinates on {lean}`N`, such that
a point of {lean}`N` lies in {lean}`B` exactly when one of the first two coordinates of {lean}`Ξ`
vanishes there. If the points $`s` of the open quadrant near $`0` are values $`\Xi(\Lambda(s)) = s`,
where $`\Lambda s` tends to {lean}`w` as $`s` tends to $`0`, then {lean}`w` has an open
neighbourhood $`U` in {lean}`B` with a collar $`U \times [0, 1) \to L`, in the sense of
{name}`TauCeti.IsCollar`, whose points of positive depth lie outside {lean}`B`. This is the
condition of M. Brown's local collars ({name}`TauCeti.IsLocallyCollared`) at {lean}`w`. -/
theorem exists_isCollar_of_injOn_quadrant {B : Set L} {Ξ : L → ℝ × (ℝ × F)} {w : B}
    {N : Set L} (hNw : N ∈ 𝓝 (w : L)) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N)
    (hinj : InjOn Ξ N) (hnonneg : ∀ ρ ∈ N, 0 ≤ (Ξ ρ).1 ∧ 0 ≤ (Ξ ρ).2.1)
    (hB : ∀ ρ ∈ N, ρ ∈ B ↔ (Ξ ρ).1 = 0 ∨ (Ξ ρ).2.1 = 0)
    {Λ : ℝ × (ℝ × F) → L} (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0, Ξ (Λ s) = s) :
    ∃ U : Set B, IsOpen U ∧ w ∈ U ∧
      ∃ col : U × Ico (0 : ℝ) 1 → L, IsCollar (Subtype.val ∘ ((↑) : U → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 := by
  obtain ⟨O, δ, χ, hO, hwO, hON, -, -, hface⟩ :=
    exists_homeomorph_Ico_prod_ball_of_injOn_quadrant hNw hNc hcont hinj hnonneg hΛ hΞΛ
  obtain ⟨col, hcol, hpos⟩ := hO.exists_isCollar_of_homeomorph_Ico_prod_ball χ
    fun ρ ↦ (hB ρ (hON ρ.property)).trans (hface ρ).symm
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO, col, hcol, hpos⟩

end TauCeti
