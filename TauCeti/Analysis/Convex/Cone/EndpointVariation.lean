/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Geometry.Convex.Cone.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Endpoint variations of a curve inside a cone

Let $`\gamma : \mathbb{R} \to E` be a curve in a real normed space and $`\sigma : \mathbb{R} \to E`
a curve with $`\sigma 0 = \gamma a`. The family

$`G s t = \gamma t + ((b - t) / (b - a)) \cdot (\sigma s - \sigma 0)`

for $`a \ne b` is a variation of $`\gamma` whose curves pass through $`\sigma s` at $`a` and through
$`\gamma b` at $`b`, and it is $`C^n` along $`\{0\} \times \operatorname{uIcc}(a, b)` when $`\gamma`
and $`\sigma` are $`C^n`. Every point of $`G(s)` is a point of $`\gamma` translated by a nonnegative
multiple of the endpoint displacement $`\sigma s - \sigma 0`. Hence if $`\gamma` lies in a set $`S`
which is stable under translation by the vectors of a convex cone $`C`, and
$`\sigma s - \sigma 0 \in C`, then $`G(s)` lies in $`S` as well. If $`\gamma` lies in an open set
$`V`, so does $`G(s)` for $`s` close to $`0`, by compactness of $`\operatorname{uIcc}(a, b)`.

The two cases of interest are a translated convex cone $`\{y \mid y - \sigma 0 \in C\}` and a
halfspace $`\{y \mid 0 \le L(y)\}`: they describe, in a chart, a domain near a corner or near a
smooth boundary point. The resulting variations are the competitors of a curve that is constrained
to such a domain and whose initial point moves along a curve in the domain, for instance in the
first variation of length with a moving endpoint. The displacement condition is imposed only along a
filter $`l \le \mathcal{N} 0`, such as $`\mathcal{N}[\ge] 0`, for an endpoint curve that enters the
cone in one direction only.

## Main results

* {forward}`TauCeti.exists_contDiffAt_endpointVariation_of_add_mem`: the general statement, for a
  set $`S` stable under translation by a convex cone $`C`.
* {forward}`TauCeti.exists_contDiffAt_coneEndpointVariation`: the case of a translated convex cone.
* {forward}`TauCeti.exists_contDiffAt_halfspaceEndpointVariation`: the case of a halfspace.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {l : Filter ℝ}
  {γ σ : ℝ → E} {a b : ℝ} {V : Set E}

/-- *Endpoint variations inside a set stable under a cone.* Let {lean}`S` be stable under
translation by the vectors of a convex cone {lean}`C`. Let $`a \ne b` and let {lean}`γ` be $`C^n` on
{lean}`uIcc a b` with values in $`S \cap V`, where {lean}`V` is open, and let {lean}`σ` be $`C^n` at
$`0` with {lean}`σ 0 = γ a`. If $`\sigma s - \sigma 0 \in C` for $`s` along a filter
{lean}`l ≤ 𝓝 0`, there is a variation $`G` of {lean}`γ`, $`C^n` along
$`\{0\} \times \operatorname{uIcc}(a, b)`, such that $`G(s)` passes through $`\sigma s` at {lean}`a`
and through {lean}`γ b` at {lean}`b` for every $`s`, and maps {lean}`uIcc a b` into $`S \cap V` for
$`s` along {lean}`l`. -/
theorem exists_contDiffAt_endpointVariation_of_add_mem (hl : l ≤ 𝓝 0) (hab : a ≠ b) {S : Set E}
    {C : ConvexCone ℝ E} (hS : ∀ x ∈ S, ∀ v ∈ C, x + v ∈ S) (hV : IsOpen V)
    (hγ : ∀ t ∈ uIcc a b, ContDiffAt ℝ n γ t) (hσ : ContDiffAt ℝ n σ 0) (hγσ : γ a = σ 0)
    (hγSV : MapsTo γ (uIcc a b) (S ∩ V)) (hσC : ∀ᶠ s in l, σ s - σ 0 ∈ C) :
    ∃ G : ℝ → ℝ → E, G 0 = γ ∧
      (∀ t ∈ uIcc a b, ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ G z.1 z.2) (0, t)) ∧
      (∀ s, G s a = σ s) ∧ (∀ s, G s b = γ b) ∧
      ∀ᶠ s in l, MapsTo (G s) (uIcc a b) (S ∩ V) := by
  let G : ℝ → ℝ → E := fun s t ↦ γ t + ((b - t) / (b - a)) • (σ s - σ 0)
  have hzero : G 0 = γ := by
    funext t
    simp [G]
  have hG : ∀ t ∈ uIcc a b, ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ G z.1 z.2) (0, t) := fun t ht ↦
    ((hγ t ht).comp (0, t) contDiffAt_snd).add
      (((contDiffAt_const.sub contDiffAt_snd).div_const (b - a)).smul
        ((hσ.comp (0, t) contDiffAt_fst).sub contDiffAt_const))
  have hGV : ∀ᶠ s in 𝓝 0, ∀ t ∈ uIcc a b, G s t ∈ V :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun t ht ↦
      (hG t ht).continuousAt.preimage_mem_nhds
        (hV.mem_nhds (by simpa only [hzero] using (hγSV ht).2))
  refine ⟨G, hzero, hG, fun s ↦ ?_, fun s ↦ by simp [G], ?_⟩
  · simp only [G, div_self (sub_ne_zero.2 hab.symm), one_smul, hγσ, add_sub_cancel]
  · filter_upwards [hl hGV, hσC] with s hsV hsC t ht
    refine ⟨?_, hsV t ht⟩
    by_cases htb : t = b
    · simpa [G, htb] using (hγSV ht).1
    · have hpos : 0 < (b - t) / (b - a) := by
        rcases hab.lt_or_gt with hab | hab
        · rw [uIcc_of_le hab.le] at ht
          exact div_pos (sub_pos.2 (lt_of_le_of_ne ht.2 htb)) (sub_pos.2 hab)
        · rw [uIcc_of_ge hab.le] at ht
          exact div_pos_of_neg_of_neg (sub_neg.2 (lt_of_le_of_ne ht.1 (Ne.symm htb)))
            (sub_neg.2 hab)
      exact hS _ (hγSV ht).1 _ (C.smul_mem hpos hsC)

/-- *Endpoint variations inside a translated convex cone.* For $`a \ne b`, a $`C^n` curve {lean}`γ`
on {lean}`uIcc a b` with values in {lean}`{y | y - σ 0 ∈ C} ∩ V`, where {lean}`C` is a convex cone
and {lean}`V` is open, has a variation $`G`, $`C^n` along $`\{0\} \times \operatorname{uIcc}(a, b)`,
whose curves pass through $`\sigma s` at {lean}`a` and through {lean}`γ b` at {lean}`b`, and stay in
{lean}`{y | y - σ 0 ∈ C} ∩ V` for $`s` along any filter {lean}`l ≤ 𝓝 0` on which
$`\sigma s - \sigma 0 \in C`. -/
theorem exists_contDiffAt_coneEndpointVariation (hl : l ≤ 𝓝 0) (hab : a ≠ b)
    {C : ConvexCone ℝ E} (hV : IsOpen V) (hγ : ∀ t ∈ uIcc a b, ContDiffAt ℝ n γ t)
    (hσ : ContDiffAt ℝ n σ 0) (hγσ : γ a = σ 0)
    (hγCV : MapsTo γ (uIcc a b) ({y | y - σ 0 ∈ C} ∩ V)) (hσC : ∀ᶠ s in l, σ s - σ 0 ∈ C) :
    ∃ G : ℝ → ℝ → E, G 0 = γ ∧
      (∀ t ∈ uIcc a b, ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ G z.1 z.2) (0, t)) ∧
      (∀ s, G s a = σ s) ∧ (∀ s, G s b = γ b) ∧
      ∀ᶠ s in l, MapsTo (G s) (uIcc a b) ({y | y - σ 0 ∈ C} ∩ V) :=
  exists_contDiffAt_endpointVariation_of_add_mem hl hab
    (fun x hx v hv ↦ by simpa only [mem_ofPred_eq, add_sub_right_comm] using C.add_mem hx hv)
    hV hγ hσ hγσ hγCV hσC

/-- *Endpoint variations inside a halfspace.* For $`a \ne b`, a $`C^n` curve {lean}`γ` on
{lean}`uIcc a b` with values in {lean}`{y | 0 ≤ L y} ∩ V`, where {lean}`L` is a linear functional
and {lean}`V` is open, has a variation $`G`, $`C^n` along $`\{0\} \times \operatorname{uIcc}(a, b)`,
whose curves pass through $`\sigma s` at {lean}`a` and through {lean}`γ b` at {lean}`b`, and stay in
{lean}`{y | 0 ≤ L y} ∩ V` for $`s` along any filter {lean}`l ≤ 𝓝 0` on which
$`L(\sigma 0) \le L(\sigma s)`. This includes an endpoint curve {lean}`σ` moving in a level set of
{lean}`L`. -/
theorem exists_contDiffAt_halfspaceEndpointVariation (hl : l ≤ 𝓝 0) (hab : a ≠ b)
    (L : E →ₗ[ℝ] ℝ) (hV : IsOpen V) (hγ : ∀ t ∈ uIcc a b, ContDiffAt ℝ n γ t)
    (hσ : ContDiffAt ℝ n σ 0) (hγσ : γ a = σ 0)
    (hγLV : MapsTo γ (uIcc a b) ({y | 0 ≤ L y} ∩ V)) (hσL : ∀ᶠ s in l, L (σ 0) ≤ L (σ s)) :
    ∃ G : ℝ → ℝ → E, G 0 = γ ∧
      (∀ t ∈ uIcc a b, ContDiffAt ℝ n (fun z : ℝ × ℝ ↦ G z.1 z.2) (0, t)) ∧
      (∀ s, G s a = σ s) ∧ (∀ s, G s b = γ b) ∧
      ∀ᶠ s in l, MapsTo (G s) (uIcc a b) ({y | 0 ≤ L y} ∩ V) :=
  exists_contDiffAt_endpointVariation_of_add_mem hl hab
    (C := (ConvexCone.nonneg ℝ ℝ).comap L)
    (fun x hx v hv ↦ by
      simp only [mem_ofPred_eq, ConvexCone.mem_comap, ConvexCone.mem_nonneg] at hx hv ⊢
      rw [map_add]
      exact add_nonneg hx hv)
    hV hγ hσ hγσ hγLV (hσL.mono fun s hs ↦ by simpa [sub_nonneg] using hs)

end TauCeti
