/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Vertical-strip asymptotic combinators

Asymptotics on vertical strips in the complex plane are stated in two standard filter forms:

* in product coordinates $`(x, t) : \alpha \times \mathbb{R}` along the product filter
  $`\mathcal{P}(s) \times \operatorname{cocompact}(\mathbb{R})`, expressing uniformity in $`x \in s`
  as $`|t| \to \infty`;
* directly on $`z : \mathbb{C}` along
  $`\operatorname{cocompact}(\mathbb{C}) \sqcap \mathcal{P}(\operatorname{re}^{-1}(s))` for a
  bounded set {forward_lean (ns := Asymptotics)}`(s : Set ℝ)`, where bounded real part forces
  $`|\operatorname{im}(z)| \to \infty` along $`\operatorname{cocompact}(\mathbb{C})`.

This module packages explicit height-threshold inequalities $`\|g(p)\| \le C \cdot \|u(p)\|` (for
$`T \le |p_2|`) and $`\|f(z)\| \le C \cdot \|u(z)\|` (for $`T \le |\operatorname{im}(z)|`) into both
{name}`Asymptotics.IsBigO` forms and provides the $`O(1)` and $`O(|t|^{-1})` specializations.

## Main results

* {forward}`Asymptotics.isBigO_vertical_of_exists`,
  {forward}`Asymptotics.isBigO_vertical_strip_of_exists`: scale-polymorphic
  {name}`Asymptotics.IsBigO` packaging from explicit height thresholds.
* {forward}`Asymptotics.isBigO_one_vertical_of_exists`,
  {forward}`Asymptotics.isBigO_one_vertical_strip_of_exists`,
  {forward}`Asymptotics.isBigO_inv_vertical_of_exists`,
  {forward}`Asymptotics.isBigO_inv_vertical_strip_of_exists`: $`O(1)` and $`O(|t|^{-1})`
  specializations.
-/

public section

open Filter Set

namespace Asymptotics

/-- Package a uniform bound $`\|g(p)\| \le C \cdot \|u(p)\|` for $`p_1 \in s` and $`T \le |p_2|`
into {lean}`g =O[𝓟 s ×ˢ cocompact ℝ] u`. -/
theorem isBigO_vertical_of_exists {α E F : Type*} [Norm E] [Norm F] {s : Set α}
    {g : α × ℝ → E} {u : α × ℝ → F}
    (h : ∃ C T : ℝ, ∀ p : α × ℝ, p.1 ∈ s → T ≤ |p.2| → ‖g p‖ ≤ C * ‖u p‖) :
    g =O[𝓟 s ×ˢ cocompact ℝ] u := by
  obtain ⟨C, T, hCT⟩ := h
  refine IsBigO.of_bound C ?_
  have hT : ∀ᶠ t : ℝ in cocompact ℝ, T ≤ |t| := by
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop T] with t ht
    rwa [Real.norm_eq_abs] at ht
  filter_upwards [(eventually_principal.2 fun _ hσ ↦ hσ).prod_mk hT] with p hp
  exact hCT p hp.1 hp.2

/-- Package a uniform bound $`\|f(z)\| \le C \cdot \|u(z)\|` on a vertical strip
$`\operatorname{re}(z) \in s` (with bounded {lean}`s : Set ℝ`) for $`T \le |\operatorname{im}(z)|`
into {lean}`f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] u`. -/
theorem isBigO_vertical_strip_of_exists {E F : Type*} [Norm E] [Norm F] {s : Set ℝ}
    (hs : Bornology.IsBounded s) {f : ℂ → E} {u : ℂ → F}
    (h : ∃ C T : ℝ, ∀ z : ℂ, z.re ∈ s → T ≤ |z.im| → ‖f z‖ ≤ C * ‖u z‖) :
    f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] u := by
  obtain ⟨C, T, hCT⟩ := h
  obtain ⟨B, hB⟩ := hs.exists_norm_le
  refine IsBigO.of_bound C ?_
  have hT : ∀ᶠ z : ℂ in cocompact ℂ, T + B ≤ ‖z‖ :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_ge_atTop _
  filter_upwards [hT.filter_mono inf_le_left,
    (eventually_principal.2 fun _ hz ↦ hz).filter_mono inf_le_right] with z hz hre
  have hM : |z.re| ≤ B := by simpa [Real.norm_eq_abs] using hB z.re hre
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  exact hCT z hre (by linarith)

/-- Package a uniform bound $`\|g p\| \le C` for $`p_1 \in s` and $`T \le |p_2|` into
{lean}`g =O[𝓟 s ×ˢ cocompact ℝ] (1 : α × ℝ → ℝ)`. -/
theorem isBigO_one_vertical_of_exists {α E : Type*} [Norm E] {s : Set α} {g : α × ℝ → E}
    (h : ∃ C T : ℝ, ∀ p : α × ℝ, p.1 ∈ s → T ≤ |p.2| → ‖g p‖ ≤ C) :
    g =O[𝓟 s ×ˢ cocompact ℝ] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, T, hCT⟩ := h
  exact isBigO_vertical_of_exists ⟨C, T, fun p hp ht ↦ by simpa using hCT p hp ht⟩

/-- Package a uniform bound $`\|f z\| \le C` on a vertical strip $`\operatorname{re}(z) \in s` (with
bounded {lean}`s : Set ℝ`) for $`T \le |\operatorname{im}(z)|` into
{lean}`f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] (1 : ℂ → ℝ)`. -/
theorem isBigO_one_vertical_strip_of_exists {E : Type*} [Norm E] {s : Set ℝ}
    (hs : Bornology.IsBounded s) {f : ℂ → E}
    (h : ∃ C T : ℝ, ∀ z : ℂ, z.re ∈ s → T ≤ |z.im| → ‖f z‖ ≤ C) :
    f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, T, hCT⟩ := h
  exact isBigO_vertical_strip_of_exists hs ⟨C, T, fun z hre ht ↦ by simpa using hCT z hre ht⟩

/-- Package a uniform bound $`\|g(p)\| \le C / |p_2|` for $`p_1 \in s` and $`T \le |p_2|` into
{lean}`g =O[𝓟 s ×ˢ cocompact ℝ] fun p ↦ |p.2|⁻¹`. -/
theorem isBigO_inv_vertical_of_exists {α E : Type*} [Norm E] {s : Set α} {g : α × ℝ → E}
    (h : ∃ C T : ℝ, ∀ p : α × ℝ, p.1 ∈ s → T ≤ |p.2| → ‖g p‖ ≤ C / |p.2|) :
    g =O[𝓟 s ×ˢ cocompact ℝ] fun p ↦ |p.2|⁻¹ := by
  obtain ⟨C, T, hCT⟩ := h
  refine isBigO_vertical_of_exists ⟨C, T, fun p hp ht ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_inv, abs_abs, ← div_eq_mul_inv]
  exact hCT p hp ht

/-- Package a uniform bound $`\|f(z)\| \le C / |\operatorname{im}(z)|` on a vertical strip
$`\operatorname{re}(z) \in s` (with bounded {lean}`s : Set ℝ`) for $`T \le |\operatorname{im}(z)|`
into {lean}`f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] fun z ↦ |z.im|⁻¹`. -/
theorem isBigO_inv_vertical_strip_of_exists {E : Type*} [Norm E] {s : Set ℝ}
    (hs : Bornology.IsBounded s) {f : ℂ → E}
    (h : ∃ C T : ℝ, ∀ z : ℂ, z.re ∈ s → T ≤ |z.im| → ‖f z‖ ≤ C / |z.im|) :
    f =O[cocompact ℂ ⊓ 𝓟 (Complex.re ⁻¹' s)] fun z ↦ |z.im|⁻¹ := by
  obtain ⟨C, T, hCT⟩ := h
  refine isBigO_vertical_strip_of_exists hs ⟨C, T, fun z hre ht ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_inv, abs_abs, ← div_eq_mul_inv]
  exact hCT z hre ht

end Asymptotics
