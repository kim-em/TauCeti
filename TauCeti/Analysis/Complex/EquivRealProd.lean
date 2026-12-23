/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Topology.MetricSpace.Annulus
import scripts.DocRoles

set_option doc.verso true

/-!
# Vanishing order along the real coordinates of $`\mathbb{C}`

A statement about maps on $`\mathbb{R} \times \mathbb{R}` is often proved by reading the domain as
$`\mathbb{C}` through {name}`Complex.equivRealProdCLM`. Vanishing to order $`n` at $`z_0`, measured
by $`\|z - z_0\|^n`, is then vanishing to order $`n` at the corresponding point in the complex
coordinate ({forward}`TauCeti.isBigO_comp_equivRealProdCLM`). Translating by the real coordinates of
$`c` is subtracting $`c` ({forward}`TauCeti.norm_equivRealProdCLM_symm_sub_equivRealProdCLM`). The
discs $`\|w\| \le r`, read in the real coordinates, are compact
({forward}`TauCeti.isCompact_setOf_norm_equivRealProdCLM_symm_le`), the plane punctured at a point
is connected ({forward}`TauCeti.isConnected_setOf_equivRealProdCLM_symm_ne`), and so is the plane
minus finitely many points ({forward}`TauCeti.isConnected_setOf_forall_equivRealProdCLM_symm_ne`),
whose complement is finite ({forward}`TauCeti.finite_compl_setOf_forall_equivRealProdCLM_symm_ne`).
The Euclidean norm $`\|w\|` of the point $`w` with real coordinates $`z` has
$`\|w\|^2 = z_1^2 + z_2^2` ({forward}`TauCeti.sq_norm_equivRealProdCLM_symm`) and lies between the
sup norm $`\|z\|` ({forward}`TauCeti.norm_le_norm_equivRealProdCLM_symm`) and twice it
({forward}`TauCeti.norm_equivRealProdCLM_symm_le_two_mul`), so points in a sup-norm ball of radius
$`r` correspond to points of $`\mathbb{C}` less than $`2r` apart
({forward}`TauCeti.norm_equivRealProdCLM_symm_sub_lt_two_mul_of_mem_ball`), and the disc
$`\|w\| \le r` lies in the square $`\|z\| \le r`
({forward}`TauCeti.setOf_norm_equivRealProdCLM_symm_le_subset_closedBall`), and distances to a point
compare in the same way ({forward}`TauCeti.norm_equivRealProdCLM_sub_le`,
{forward}`TauCeti.norm_sub_equivRealProdCLM_symm_le_two_mul`), so discs and punctured discs map into
the corresponding sup-norm balls ({forward}`TauCeti.mapsTo_equivRealProdCLM_ball`,
{forward}`TauCeti.mapsTo_equivRealProdCLM_ball_diff_singleton`). Punctured neighbourhoods correspond
({forward}`TauCeti.map_equivRealProdCLM_nhdsNE`). The closed sup-norm ball of radius $`r` about the
real coordinates of $`w` lies in the annulus $`|w - w_0| - 2r \le |z - w_0| \le |w - w_0| + 2r`,
read in the real coordinates
({forward}`TauCeti.closedBall_equivRealProdCLM_subset_preimage_setOf_le_norm_sub_le`). Along a
filter, closed discs $`|w - p i| \le R i` with centres tending to $`z_1` and radii tending to $`0`
eventually lie in any closed ball about $`z_1` in the real coordinates
({forward}`TauCeti.eventually_forall_equivRealProdCLM_mem_closedBall`).

For a real normed space $`E`, {forward}`TauCeti.imReProdEquiv` applied to $`E` reads
$`\mathbb{C} \times E` in the real coordinates $`(\operatorname{im}(z), (\operatorname{re}(z), y))`,
with the imaginary part first, as used for half-space and graph-chart constructions over the complex
plane.
-/

public section

open Asymptotics Filter Function Set Topology

namespace TauCeti

/-- Vanishing to order {lean}`n` at {lean}`z₀` is vanishing to order {lean}`n` in the complex
coordinate {name}`Complex.equivRealProdCLM`. -/
theorem isBigO_comp_equivRealProdCLM {E : Type*} [Norm E] {ξ : ℝ × ℝ → E} {z₀ : ℝ × ℝ} {n : ℕ}
    (h₀ : ξ =O[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ n) :
    (ξ ∘ Complex.equivRealProdCLM) =O[𝓝 (Complex.equivRealProdCLM.symm z₀)]
      fun w ↦ (w - Complex.equivRealProdCLM.symm z₀) ^ n := by
  set e := Complex.equivRealProdCLM
  -- In the complex coordinate the vanishing order is measured by `‖e w - e w₀‖ ≤ ‖e‖ ‖w - w₀‖`.
  have h := h₀.comp_tendsto
    ((e.continuous.tendsto (e.symm z₀)).trans_eq (by rw [e.apply_symm_apply]))
  refine h.trans (IsBigO.of_bound (‖(e : ℂ →L[ℝ] ℝ × ℝ)‖ ^ n) (Eventually.of_forall fun w ↦ ?_))
  have hw : e w - z₀ = e (w - e.symm z₀) := by simp
  simp only [comp_apply, hw, norm_pow, norm_norm, ← mul_pow]
  gcongr
  exact (e : ℂ →L[ℝ] ℝ × ℝ).le_opNorm _

/-- Translating by the real coordinates of {lean}`c` is subtracting {lean}`c` in $`\mathbb{C}`, so
it moves the distance to {lean}`c` to the norm. -/
theorem norm_equivRealProdCLM_symm_sub_equivRealProdCLM (z : ℝ × ℝ) (c : ℂ) :
    ‖Complex.equivRealProdCLM.symm (z - Complex.equivRealProdCLM c)‖ =
      ‖Complex.equivRealProdCLM.symm z - c‖ := by
  rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]

/-- The discs $`\|w\| \le r` of the plane, read in the real coordinates
$`\mathbb{R} \times \mathbb{R}`, are compact. -/
theorem isCompact_setOf_norm_equivRealProdCLM_symm_le (r : ℝ) :
    IsCompact {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ r} := by
  simpa [Metric.closedBall] using (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage).2
    (isCompact_closedBall (0 : ℂ) r)

/-- The plane minus finitely many points $`c(i)`, read in the real coordinates
$`\mathbb{R} \times \mathbb{R}`, is connected. -/
theorem isConnected_setOf_forall_equivRealProdCLM_symm_ne {ι : Type*} [Finite ι] (c : ι → ℂ) :
    IsConnected {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  have hS : {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} =
      (range fun i ↦ Complex.equivRealProdCLM (c i))ᶜ := by
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, mem_range, not_exists]
    exact forall_congr' fun i ↦ not_congr (by rw [ContinuousLinearEquiv.symm_apply_eq, eq_comm])
  rw [hS]
  refine (finite_range _).countable.isConnected_compl_of_one_lt_rank ?_
  rw [rank_prod', Module.rank_self, one_add_one_eq_two]
  exact Cardinal.one_lt_two

/-- The plane punctured at a point {lean}`w`, read in the real coordinates
$`\mathbb{R} \times \mathbb{R}`, is connected. -/
theorem isConnected_setOf_equivRealProdCLM_symm_ne (w : ℂ) :
    IsConnected {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ w} := by
  simpa using isConnected_setOf_forall_equivRealProdCLM_symm_ne fun _ : Unit ↦ w

/-- The plane minus finitely many points $`c(i)`, read in the real coordinates
$`\mathbb{R} \times \mathbb{R}`, has finite complement. -/
theorem finite_compl_setOf_forall_equivRealProdCLM_symm_ne {ι : Type*} [Finite ι] (c : ι → ℂ) :
    {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}ᶜ.Finite := by
  refine (finite_range fun i ↦ Complex.equivRealProdCLM (c i)).subset fun z hz ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, Complex.equivRealProdCLM.symm z = c i := by simpa using hz
  exact ⟨i, (congrArg Complex.equivRealProdCLM hi.symm).trans
    (Complex.equivRealProdCLM.apply_symm_apply z)⟩

/-- The plane punctured at a point {lean}`w`, read in the real coordinates
$`\mathbb{R} \times \mathbb{R}`, has finite complement. -/
theorem finite_compl_setOf_equivRealProdCLM_symm_ne (w : ℂ) :
    {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ w}ᶜ.Finite := by
  simpa using finite_compl_setOf_forall_equivRealProdCLM_symm_ne fun _ : Unit ↦ w

/-- If the complex coordinates of points in {lean}`s` avoid every {lean}`c i`, then the real
coordinates of each {lean}`c i` lie outside {lean}`s`. -/
theorem equivRealProdCLM_notMem_of_subset {ι : Type*} {c : ι → ℂ} {s : Set (ℝ × ℝ)}
    (hs : s ⊆ {z | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) (i : ι) :
    Complex.equivRealProdCLM (c i) ∉ s :=
  fun hi ↦ mem_ofPred.mp (hs hi) i (Complex.equivRealProdCLM.symm_apply_apply _)

/-- The square of the Euclidean norm of the point of $`\mathbb{C}` with real coordinates {lean}`z`
is the sum of the squares of the coordinates. -/
theorem sq_norm_equivRealProdCLM_symm (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- The sup norm of the real coordinates {lean}`z` is at most the Euclidean norm of the
corresponding point of $`\mathbb{C}`. -/
theorem norm_le_norm_equivRealProdCLM_symm (z : ℝ × ℝ) :
    ‖z‖ ≤ ‖Complex.equivRealProdCLM.symm z‖ := by
  simpa using Complex.equivRealProd_apply_le (Complex.equivRealProdCLM.symm z)

/-- The Euclidean norm of the point of $`\mathbb{C}` with real coordinates {lean}`z` is at most
twice the sup norm of {lean}`z`. -/
theorem norm_equivRealProdCLM_symm_le_two_mul (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 * ‖z‖ := by
  have hre : ‖Complex.equivRealProdCLM.symm z‖ ≤ |z.1| + |z.2| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (Complex.equivRealProdCLM.symm z)
  have h₁ := norm_fst_le z
  have h₂ := norm_snd_le z
  rw [Real.norm_eq_abs] at h₁ h₂
  linarith

/-- If {lean}`y` lies in the sup-norm ball of radius {lean}`r` about {lean}`z`, then the
corresponding points of $`\mathbb{C}` are less than $`2r` apart. -/
theorem norm_equivRealProdCLM_symm_sub_lt_two_mul_of_mem_ball {y z : ℝ × ℝ} {r : ℝ}
    (h : y ∈ Metric.ball z r) :
    ‖Complex.equivRealProdCLM.symm y - Complex.equivRealProdCLM.symm z‖ < 2 * r := by
  rw [← map_sub]
  exact (norm_equivRealProdCLM_symm_le_two_mul _).trans_lt (by linarith [mem_ball_iff_norm.1 h])

/-- The disc $`\|w\| \le r` of the plane, read in the real coordinates, lies in the square
$`\|z\| \le r` of the sup norm. -/
theorem setOf_norm_equivRealProdCLM_symm_le_subset_closedBall (r : ℝ) :
    {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ r} ⊆ Metric.closedBall 0 r :=
  fun z (hz : _ ≤ r) ↦ mem_closedBall_zero_iff.2 ((norm_le_norm_equivRealProdCLM_symm z).trans hz)

/-- The sup distance from the real coordinates of {lean}`w` to {lean}`p` is at most the distance
from {lean}`w` to the point of $`\mathbb{C}` with real coordinates {lean}`p`. -/
theorem norm_equivRealProdCLM_sub_le (w : ℂ) (p : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM w - p‖ ≤ ‖w - Complex.equivRealProdCLM.symm p‖ := by
  simpa only [map_sub, ContinuousLinearEquiv.symm_apply_apply] using
    norm_le_norm_equivRealProdCLM_symm (Complex.equivRealProdCLM w - p)

/-- The distance from {lean}`w` to the point of $`\mathbb{C}` with real coordinates {lean}`p` is at
most twice the sup distance from the real coordinates of {lean}`w` to {lean}`p`. -/
theorem norm_sub_equivRealProdCLM_symm_le_two_mul (w : ℂ) (p : ℝ × ℝ) :
    ‖w - Complex.equivRealProdCLM.symm p‖ ≤ 2 * ‖Complex.equivRealProdCLM w - p‖ := by
  simpa only [map_sub, ContinuousLinearEquiv.symm_apply_apply] using
    norm_equivRealProdCLM_symm_le_two_mul (Complex.equivRealProdCLM w - p)

/-- The real coordinates map the disc of radius {lean}`R` about the point of $`\mathbb{C}` with real
coordinates {lean}`p` into the sup-norm ball of radius {lean}`R` about {lean}`p`. -/
theorem mapsTo_equivRealProdCLM_ball (p : ℝ × ℝ) (R : ℝ) :
    MapsTo Complex.equivRealProdCLM (Metric.ball (Complex.equivRealProdCLM.symm p) R)
      (Metric.ball p R) := fun w hw ↦
  mem_ball_iff_norm.2 ((norm_equivRealProdCLM_sub_le w p).trans_lt (mem_ball_iff_norm.1 hw))

/-- The real coordinates map the punctured disc of radius {lean}`R` about the point of $`\mathbb{C}`
with real coordinates {lean}`p` into the punctured sup-norm ball of radius {lean}`R` about
{lean}`p`. -/
theorem mapsTo_equivRealProdCLM_ball_diff_singleton (p : ℝ × ℝ) (R : ℝ) :
    MapsTo Complex.equivRealProdCLM
      (Metric.ball (Complex.equivRealProdCLM.symm p) R \ {Complex.equivRealProdCLM.symm p})
      (Metric.ball p R \ {p}) := fun _ hw ↦
  ⟨mapsTo_equivRealProdCLM_ball p R hw.1, fun h ↦
    hw.2 (Complex.equivRealProdCLM.symm_apply_eq.2 (mem_singleton_iff.1 h).symm).symm⟩

/-- The real coordinates map the punctured neighbourhoods of the point of $`\mathbb{C}` with real
coordinates {lean}`p` to the punctured neighbourhoods of {lean}`p`. -/
theorem map_equivRealProdCLM_nhdsNE (p : ℝ × ℝ) :
    map Complex.equivRealProdCLM (𝓝[≠] (Complex.equivRealProdCLM.symm p)) = 𝓝[≠] p := by
  simpa using
    Complex.equivRealProdCLM.toHomeomorph.map_punctured_nhds_eq (Complex.equivRealProdCLM.symm p)

/-- The closed sup-norm ball of radius {lean}`r` about the real coordinates of {lean}`w` lies in the
annulus $`|w - w_0| - 2r \le |z - w_0| \le |w - w_0| + 2r`, read in the real coordinates. -/
theorem closedBall_equivRealProdCLM_subset_preimage_setOf_le_norm_sub_le (w₀ w : ℂ) (r : ℝ) :
    Metric.closedBall (Complex.equivRealProdCLM w) r ⊆ Complex.equivRealProdCLM.symm ⁻¹'
      {z : ℂ | ‖w - w₀‖ - 2 * r ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ ‖w - w₀‖ + 2 * r} := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hz
  have hz' : Complex.equivRealProdCLM.symm z ∈ Metric.closedBall w (2 * r) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    linarith [norm_sub_equivRealProdCLM_symm_le_two_mul w z]
  exact closedBall_subset_setOf_le_norm_sub_le w₀ w _ hz'

/-- Along a filter, if the real coordinates of the points $`p(i)` tend to {lean}`z₁` and the radii
$`R(i)` tend to $`0`, then the closed discs $`|w - p i| \le R i`, read in the real coordinates,
eventually lie within any $`r > 0` of {lean}`z₁`. -/
theorem eventually_forall_equivRealProdCLM_mem_closedBall {ι : Type*} {l : Filter ι}
    {p : ι → ℂ} {R : ι → ℝ} {z₁ : ℝ × ℝ}
    (hp : Tendsto (fun i ↦ Complex.equivRealProdCLM (p i)) l (𝓝 z₁)) (hR : Tendsto R l (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, ∀ w : ℂ, ‖w - p i‖ ≤ R i → Complex.equivRealProdCLM w ∈ Metric.closedBall z₁ r := by
  filter_upwards [hp.eventually (Metric.ball_mem_nhds z₁ (half_pos hr)),
    hR.eventually (gt_mem_nhds (half_pos hr))] with i hpi hRi w hw
  -- `‖L w - L p‖ ≤ ‖w - p‖ ≤ R i`.
  have h₁ := norm_equivRealProdCLM_sub_le w (Complex.equivRealProdCLM (p i))
  rw [ContinuousLinearEquiv.symm_apply_apply] at h₁
  rw [Metric.mem_closedBall, dist_eq_norm]
  rw [dist_eq_norm] at hpi
  calc ‖Complex.equivRealProdCLM w - z₁‖
      ≤ ‖Complex.equivRealProdCLM w - Complex.equivRealProdCLM (p i)‖ +
        ‖Complex.equivRealProdCLM (p i) - z₁‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ r := by linarith

section ImReProd

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real coordinates $`(\operatorname{im}(z), (\operatorname{re}(z), y))` of
$`\mathbb{C} \times E`, with the imaginary part first. -/
noncomputable def imReProdEquiv : (ℂ × E) ≃L[ℝ] (ℝ × (ℝ × E)) :=
  ((Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).prodCongr
    (ContinuousLinearEquiv.refl ℝ E)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ E)

variable {E}

@[simp]
theorem imReProdEquiv_apply (q : ℂ × E) :
    imReProdEquiv E q = (q.1.im, (q.1.re, q.2)) := by
  simp [imReProdEquiv]

@[simp]
theorem imReProdEquiv_symm_apply (w : ℝ × (ℝ × E)) :
    (imReProdEquiv E).symm w = (⟨w.2.1, w.1⟩, w.2.2) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, imReProdEquiv_apply]

end ImReProd

end TauCeti
