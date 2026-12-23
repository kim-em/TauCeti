/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Order.IntermediateValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Exit times of a curve from small balls around a crossed point

For a continuous curve $`\gamma : \mathbb{R} \to E` starting at $`\gamma t_0` within distance
$`\varepsilon` of $`s` (for instance $`\gamma t_0 = s` and $`0 \le \varepsilon`), with distance
$`\varepsilon` reached at the window endpoint, the *first exit time at radius $`\varepsilon`* on the
right is the first parameter $`t \ge t_0` in $`[t_0, t_0 + \delta]` with
$`\|\gamma t - s\| = \varepsilon`; symmetrically on the left. This file constructs the exit times as
{name}`sInf`/{name}`sSup` of the closed set of outside-the-ball times and establishes the API the
principal-value excision consumes: the exit time lies in the window, sits at exact distance
$`\varepsilon` (for small $`\varepsilon`), and tends to $`t_0` one-sidedly as
$`\varepsilon \to 0^+`, and eventually has exact radius — the $`t_\varepsilon` hypotheses of
{name (scope := "TauCeti.Analysis.Contour.SectorCancellation")}`TauCeti.Contour.antiderivative_diff_across_crossing_tendsto_zero`.

## Main definitions

* {forward (full := TauCeti.Contour.firstExitTimeRight)}`Contour.firstExitTimeRight`
  $`\gamma\ t_0\ \delta\ s\ \varepsilon` —
  $`\operatorname{sInf} \{t \in [t_0, t_0+\delta] \mid \varepsilon \le \|\gamma(t) - s\|\}`.
* {forward (full := TauCeti.Contour.firstExitTimeLeft)}`Contour.firstExitTimeLeft`
  $`\gamma\ t_0\ \delta\ s\ \varepsilon` —
  $`\operatorname{sSup} \{t \in [t_0-\delta, t_0] \mid \varepsilon \le \|\gamma(t) - s\|\}` (the
  latest outside-the-ball time before $`t_0`, i.e. the first exit when moving left from $`t_0`).

## Main results

* {forward (full := TauCeti.Contour.firstExitTimeRight_mem_Icc)}`Contour.firstExitTimeRight_mem_Icc`
  / Left — the exit time lies in the window.
* {forward (full := TauCeti.Contour.norm_sub_firstExitTimeRight_eq)}`Contour.norm_sub_firstExitTimeRight_eq`
  / Left — the exit time is at exact distance $`\varepsilon`.
* {forward (full := TauCeti.Contour.tendsto_firstExitTimeRight)}`Contour.tendsto_firstExitTimeRight`
  / Left — the exit time tends to $`t_0` one-sidedly as $`\varepsilon \to 0^+`, provided $`\gamma`
  leaves $`s` on the window.
* {forward (full := TauCeti.Contour.eventually_norm_sub_firstExitTimeRight_eq)}`Contour.eventually_norm_sub_firstExitTimeRight_eq`
  / Left — eventual exact radius along $`\mathcal{N}[>] 0`.

The exit-time definitions and window bounds require only subtraction and a norm. The fixed-radius
estimates hold in a seminormed additive commutative group and assume only that $`\gamma t_0` lies in
the closed (for the strict bounds, open) ball of radius $`\varepsilon` about $`s`. The results as
$`\varepsilon \to 0^+` are stated in a normed additive commutative group: their hypothesis that
$`\gamma` leaves $`s` must give a positive distance from $`s`, which a seminorm does not guarantee.

## Provenance

Migrated from
{forward (full := TauCeti.Contour.firstExitTimeRight)}`firstExitTimeRight` and
{forward (full := TauCeti.Contour.firstExitTimeLeft)}`firstExitTimeLeft`
and their API in {module}`TauCeti.Analysis.Contour.ExitTime` of the AINTLIB LeanModularForms
development, restated for a curve into a seminormed group. See N. Hungerbühler, M. Wasem,
*Non-integer valued winding numbers and a generalized Residue Theorem*, arXiv:1808.00997, §3.
-/

public section

noncomputable section

namespace TauCeti.Contour

open Filter Set Topology

section Norm

variable {E : Type*} [Sub E] [Norm E]

/-- *First exit time at radius {lean}`ε` (right side)*: the {name}`sInf` of the times
$`t \in [t_0, t_0 + \delta]` with $`\varepsilon \le \|\gamma t - s\|`; the junk value is
{lean}`sInf (∅ : Set ℝ)` when the curve never reaches distance {lean}`ε` in the window. -/
def firstExitTimeRight (γ : ℝ → E) (t₀ δ : ℝ) (s : E) (ε : ℝ) : ℝ :=
  sInf {t ∈ Icc t₀ (t₀ + δ) | ε ≤ ‖γ t - s‖}

/-- The set defining {name}`firstExitTimeRight` contains the window endpoint when the curve is far
enough there. -/
private theorem right_endpoint_mem {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E}
    (hδ : 0 ≤ δ) (h_far : ε ≤ ‖γ (t₀ + δ) - s‖) :
    (t₀ + δ) ∈ {t ∈ Icc t₀ (t₀ + δ) | ε ≤ ‖γ t - s‖} :=
  ⟨⟨by linarith, le_rfl⟩, h_far⟩

/-- The set defining {name}`firstExitTimeRight` is bounded below by {lean}`t₀`. -/
private theorem right_set_bddBelow (γ : ℝ → E) (t₀ δ ε : ℝ) (s : E) :
    ∀ t ∈ {t ∈ Icc t₀ (t₀ + δ) | ε ≤ ‖γ t - s‖}, t₀ ≤ t :=
  fun _ ⟨hmem, _⟩ => hmem.1

/-- *The right exit time lies in the window* $`[t_0, t_0 + \delta]`. -/
theorem firstExitTimeRight_mem_Icc {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E} (hδ : 0 ≤ δ)
    (hε_le : ε ≤ ‖γ (t₀ + δ) - s‖) :
    firstExitTimeRight γ t₀ δ s ε ∈ Icc t₀ (t₀ + δ) :=
  ⟨le_csInf ⟨t₀ + δ, right_endpoint_mem hδ hε_le⟩ (right_set_bddBelow γ t₀ δ ε s),
    csInf_le ⟨t₀, right_set_bddBelow γ t₀ δ ε s⟩ (right_endpoint_mem hδ hε_le)⟩

/-- *Upper bound through any witness (right)*: the right exit time is at most any window
time whose displacement norm is at least {lean}`ε`. -/
theorem firstExitTimeRight_le_of_mem {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E}
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc t₀ (t₀ + δ)) (h_far : ε ≤ ‖γ t₁ - s‖) :
    firstExitTimeRight γ t₀ δ s ε ≤ t₁ :=
  csInf_le ⟨t₀, right_set_bddBelow γ t₀ δ ε s⟩ ⟨ht₁, h_far⟩

/-- *First exit time at radius {lean}`ε` (left side)*: the {name}`sSup` of the times
$`t \in [t_0 - \delta, t_0]` with $`\varepsilon \le \|\gamma t - s\|` — the latest outside-the-ball
time before {lean}`t₀`, which is the first exit when moving left from {lean}`t₀`. The junk value is
{lean}`sSup (∅ : Set ℝ)` when the defining set is empty. -/
def firstExitTimeLeft (γ : ℝ → E) (t₀ δ : ℝ) (s : E) (ε : ℝ) : ℝ :=
  sSup {t ∈ Icc (t₀ - δ) t₀ | ε ≤ ‖γ t - s‖}

/-- The set defining {name}`firstExitTimeLeft` contains the window endpoint when the curve is far
enough there. -/
private theorem left_endpoint_mem {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E}
    (hδ : 0 ≤ δ) (h_far : ε ≤ ‖γ (t₀ - δ) - s‖) :
    (t₀ - δ) ∈ {t ∈ Icc (t₀ - δ) t₀ | ε ≤ ‖γ t - s‖} :=
  ⟨⟨le_rfl, by linarith⟩, h_far⟩

/-- The set defining {name}`firstExitTimeLeft` is bounded above by {lean}`t₀`. -/
private theorem left_set_bddAbove (γ : ℝ → E) (t₀ δ ε : ℝ) (s : E) :
    ∀ t ∈ {t ∈ Icc (t₀ - δ) t₀ | ε ≤ ‖γ t - s‖}, t ≤ t₀ :=
  fun _ ⟨hmem, _⟩ => hmem.2

/-- *The left exit time lies in the window* $`[t_0 - \delta, t_0]`. -/
theorem firstExitTimeLeft_mem_Icc {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E} (hδ : 0 ≤ δ)
    (hε_le : ε ≤ ‖γ (t₀ - δ) - s‖) :
    firstExitTimeLeft γ t₀ δ s ε ∈ Icc (t₀ - δ) t₀ :=
  ⟨le_csSup ⟨t₀, left_set_bddAbove γ t₀ δ ε s⟩ (left_endpoint_mem hδ hε_le),
    csSup_le ⟨t₀ - δ, left_endpoint_mem hδ hε_le⟩ (left_set_bddAbove γ t₀ δ ε s)⟩

/-- *Lower bound through any witness (left)*: the left exit time is at least any window
time whose displacement norm is at least {lean}`ε`. -/
theorem le_firstExitTimeLeft_of_mem {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E}
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc (t₀ - δ) t₀) (h_far : ε ≤ ‖γ t₁ - s‖) :
    t₁ ≤ firstExitTimeLeft γ t₀ δ s ε :=
  le_csSup ⟨t₀, left_set_bddAbove γ t₀ δ ε s⟩ ⟨ht₁, h_far⟩

end Norm

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- *Radius lower bound at the right exit time*: the {name}`sInf` of the closed set of
outside-the-ball times is itself outside the open ball. -/
theorem le_norm_sub_firstExitTimeRight {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E}
    (hδ : 0 ≤ δ) (hγ_cont : ContinuousOn γ (Icc t₀ (t₀ + δ))) (hε_le : ε ≤ ‖γ (t₀ + δ) - s‖) :
    ε ≤ ‖γ (firstExitTimeRight γ t₀ δ s ε) - s‖ :=
  (((hγ_cont.sub continuousOn_const).norm.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csInf_mem
    ⟨t₀ + δ, right_endpoint_mem hδ hε_le⟩
    ⟨t₀, right_set_bddBelow γ t₀ δ ε s⟩).2

/-- *The right exit time is strictly after {lean}`t₀`* when the curve starts strictly inside the
ball of radius {lean}`ε` about {lean}`s`. -/
theorem lt_firstExitTimeRight {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E} (hδ : 0 ≤ δ)
    (hγ_cont : ContinuousOn γ (Icc t₀ (t₀ + δ)))
    (h_inside : ‖γ t₀ - s‖ < ε) (hε_le : ε ≤ ‖γ (t₀ + δ) - s‖) :
    t₀ < firstExitTimeRight γ t₀ δ s ε :=
  (firstExitTimeRight_mem_Icc hδ hε_le).1.lt_of_ne fun h =>
    (le_norm_sub_firstExitTimeRight hδ hγ_cont hε_le).not_gt (by rwa [← h])

/-- *Exact radius at the right exit time*: for
$`\|\gamma t_0 - s\| \le \varepsilon \le \|\gamma (t_0 + \delta) - s\|`, the curve is at distance
exactly {lean}`ε` at {lean}`firstExitTimeRight γ t₀ δ s ε`. -/
theorem norm_sub_firstExitTimeRight_eq {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E}
    (hδ : 0 ≤ δ) (hγ_cont : ContinuousOn γ (Icc t₀ (t₀ + δ)))
    (h_inside : ‖γ t₀ - s‖ ≤ ε) (hε_le : ε ≤ ‖γ (t₀ + δ) - s‖) :
    ‖γ (firstExitTimeRight γ t₀ δ s ε) - s‖ = ε := by
  refine le_antisymm ?_ (le_norm_sub_firstExitTimeRight hδ hγ_cont hε_le)
  by_contra! h
  have hτ := firstExitTimeRight_mem_Icc hδ hε_le
  have hcont : ContinuousOn (fun t => ‖γ t - s‖)
      (Icc t₀ (firstExitTimeRight γ t₀ δ s ε)) :=
    ((hγ_cont.mono (Icc_subset_Icc_right hτ.2)).sub continuousOn_const).norm
  obtain ⟨t, ht, hnorm⟩ := intermediate_value_Ico hτ.1 hcont ⟨h_inside, h⟩
  have hle := firstExitTimeRight_le_of_mem ⟨ht.1, ht.2.le.trans hτ.2⟩ hnorm.ge
  exact hle.not_gt ht.2

/-- *Radius lower bound at the left exit time*: the {name}`sSup` of the closed set of
outside-the-ball times is itself outside the open ball. -/
theorem le_norm_sub_firstExitTimeLeft {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E}
    (hδ : 0 ≤ δ) (hγ_cont : ContinuousOn γ (Icc (t₀ - δ) t₀)) (hε_le : ε ≤ ‖γ (t₀ - δ) - s‖) :
    ε ≤ ‖γ (firstExitTimeLeft γ t₀ δ s ε) - s‖ :=
  (((hγ_cont.sub continuousOn_const).norm.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csSup_mem
    ⟨t₀ - δ, left_endpoint_mem hδ hε_le⟩
    ⟨t₀, left_set_bddAbove γ t₀ δ ε s⟩).2

/-- *The left exit time is strictly before {lean}`t₀`*: the counterpart of
{name}`lt_firstExitTimeRight`. -/
theorem firstExitTimeLeft_lt {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E} (hδ : 0 ≤ δ)
    (hγ_cont : ContinuousOn γ (Icc (t₀ - δ) t₀))
    (h_inside : ‖γ t₀ - s‖ < ε) (hε_le : ε ≤ ‖γ (t₀ - δ) - s‖) :
    firstExitTimeLeft γ t₀ δ s ε < t₀ :=
  (firstExitTimeLeft_mem_Icc hδ hε_le).2.lt_of_ne fun h =>
    (le_norm_sub_firstExitTimeLeft hδ hγ_cont hε_le).not_gt (by rwa [h])

/-- *Exact radius at the left exit time*: the counterpart of
{name}`norm_sub_firstExitTimeRight_eq`. -/
theorem norm_sub_firstExitTimeLeft_eq {γ : ℝ → E} {t₀ δ ε : ℝ} {s : E}
    (hδ : 0 ≤ δ) (hγ_cont : ContinuousOn γ (Icc (t₀ - δ) t₀))
    (h_inside : ‖γ t₀ - s‖ ≤ ε) (hε_le : ε ≤ ‖γ (t₀ - δ) - s‖) :
    ‖γ (firstExitTimeLeft γ t₀ δ s ε) - s‖ = ε := by
  refine le_antisymm ?_ (le_norm_sub_firstExitTimeLeft hδ hγ_cont hε_le)
  by_contra! h
  have hτ := firstExitTimeLeft_mem_Icc hδ hε_le
  have hcont : ContinuousOn (fun t => ‖γ t - s‖)
      (Icc (firstExitTimeLeft γ t₀ δ s ε) t₀) :=
    ((hγ_cont.mono (Icc_subset_Icc_left hτ.1)).sub continuousOn_const).norm
  obtain ⟨t, ht, hnorm⟩ := intermediate_value_Ioc' hτ.2 hcont ⟨h_inside, h⟩
  have hle := le_firstExitTimeLeft_of_mem ⟨hτ.1.trans ht.1.le, ht.2⟩ hnorm.ge
  exact hle.not_gt ht.1

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- *The right exit time tends to {lean}`t₀` from above as $`\varepsilon \to 0^+`*, provided
{lean}`γ` leaves {lean}`s` on $`(t_0, t_0 + \delta]`. -/
theorem tendsto_firstExitTimeRight {γ : ℝ → E} {t₀ δ : ℝ} {s : E} (hδ : 0 < δ)
    (hγ_cont : ContinuousOn γ (Icc t₀ (t₀ + δ)))
    (h_s : γ t₀ = s) (h_leave : ∀ t ∈ Ioc t₀ (t₀ + δ), γ t ≠ s) :
    Tendsto (fun ε => firstExitTimeRight γ t₀ δ s ε) (𝓝[>] 0) (𝓝[>] t₀) := by
  refine (nhdsGT_basis t₀).tendsto_right_iff.2 fun b hb => ?_
  obtain ⟨t₁, ht₀₁, ht₁b⟩ := exists_between (lt_min hb (lt_add_of_pos_right t₀ hδ))
  have ht₁ : t₁ ∈ Ioc t₀ (t₀ + δ) := ⟨ht₀₁, ht₁b.le.trans (min_le_right _ _)⟩
  filter_upwards [Ioo_mem_nhdsGT (norm_sub_pos_iff.2 (h_leave t₁ ht₁)),
    Ioo_mem_nhdsGT (norm_sub_pos_iff.2 (h_leave (t₀ + δ) ⟨by linarith, le_rfl⟩))] with ε h₁ hδε
  exact ⟨lt_firstExitTimeRight hδ.le hγ_cont (by simpa [h_s] using h₁.1) hδε.2.le,
    (firstExitTimeRight_le_of_mem (Ioc_subset_Icc_self ht₁) h₁.2.le).trans_lt
      (ht₁b.trans_le (min_le_left _ _))⟩

/-- *The left exit time tends to {lean}`t₀` from below as $`\varepsilon \to 0^+`*: the counterpart
of {name}`tendsto_firstExitTimeRight`. -/
theorem tendsto_firstExitTimeLeft {γ : ℝ → E} {t₀ δ : ℝ} {s : E} (hδ : 0 < δ)
    (hγ_cont : ContinuousOn γ (Icc (t₀ - δ) t₀))
    (h_s : γ t₀ = s) (h_leave : ∀ t ∈ Ico (t₀ - δ) t₀, γ t ≠ s) :
    Tendsto (fun ε => firstExitTimeLeft γ t₀ δ s ε) (𝓝[>] 0) (𝓝[<] t₀) := by
  refine (nhdsLT_basis t₀).tendsto_right_iff.2 fun a ha => ?_
  obtain ⟨t₁, hat₁, ht₁₀⟩ := exists_between (max_lt ha (sub_lt_self t₀ hδ))
  have ht₁ : t₁ ∈ Ico (t₀ - δ) t₀ := ⟨(le_max_right _ _).trans hat₁.le, ht₁₀⟩
  filter_upwards [Ioo_mem_nhdsGT (norm_sub_pos_iff.2 (h_leave t₁ ht₁)),
    Ioo_mem_nhdsGT (norm_sub_pos_iff.2 (h_leave (t₀ - δ) ⟨le_rfl, by linarith⟩))] with ε h₁ hδε
  exact ⟨((le_max_left _ _).trans_lt hat₁).trans_le
      (le_firstExitTimeLeft_of_mem (Ico_subset_Icc_self ht₁) h₁.2.le),
    firstExitTimeLeft_lt hδ.le hγ_cont (by simpa [h_s] using h₁.1) hδε.2.le⟩

/-- *Eventual exact radius (right)*: for all sufficiently small $`\varepsilon > 0`, the right exit
time is at distance exactly $`\varepsilon`, provided the window endpoint differs from {lean}`s`.
This is the radius hypothesis of
{name (scope := "TauCeti.Analysis.Contour.SectorCancellation")}`TauCeti.Contour.antiderivative_diff_across_crossing_tendsto_zero`.
-/
theorem eventually_norm_sub_firstExitTimeRight_eq {γ : ℝ → E} {t₀ δ : ℝ} {s : E} (hδ : 0 ≤ δ)
    (hγ_cont : ContinuousOn γ (Icc t₀ (t₀ + δ)))
    (h_s : γ t₀ = s) (h_leave : γ (t₀ + δ) ≠ s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖γ (firstExitTimeRight γ t₀ δ s ε) - s‖ = ε := by
  filter_upwards [Ioo_mem_nhdsGT (norm_sub_pos_iff.2 h_leave)] with ε hε
  exact norm_sub_firstExitTimeRight_eq hδ hγ_cont (by simpa [h_s] using hε.1.le) hε.2.le

/-- *Eventual exact radius (left)*: the counterpart of
{name}`eventually_norm_sub_firstExitTimeRight_eq`, assuming only that the left endpoint
differs from {lean}`s`. -/
theorem eventually_norm_sub_firstExitTimeLeft_eq {γ : ℝ → E} {t₀ δ : ℝ} {s : E} (hδ : 0 ≤ δ)
    (hγ_cont : ContinuousOn γ (Icc (t₀ - δ) t₀))
    (h_s : γ t₀ = s) (h_leave : γ (t₀ - δ) ≠ s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖γ (firstExitTimeLeft γ t₀ δ s ε) - s‖ = ε := by
  filter_upwards [Ioo_mem_nhdsGT (norm_sub_pos_iff.2 h_leave)] with ε hε
  exact norm_sub_firstExitTimeLeft_eq hδ hγ_cont (by simpa [h_s] using hε.1.le) hε.2.le

end Normed

end TauCeti.Contour

end
