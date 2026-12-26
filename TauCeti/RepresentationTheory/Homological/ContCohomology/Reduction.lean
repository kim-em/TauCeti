/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.LocallyConstant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduction of $`1`-cocycles modulo a scalar

This file provides ring-agnostic reduction lemmas for $`1`-cocycles of a representation
$`\rho`, an element of {name}`Representation` for $`R`, $`\Gamma` and $`T`:

* {forward}`Representation.isLocallyConstant_comp_of_eventually_smul` and
  {forward}`Representation.comp_mem_Z1_of_eventually_smul`: if a $`1`-cocycle $`c : \Gamma \to T` is
  eventually divisible by $`a : R` near $`1` and $`q`, an additive group homomorphism
  ({name}`AddMonoidHom`) from $`T` to $`V` kills $`a \cdot T`, then $`q \circ c` is locally constant
  (and lies in $`Z_1 \Gamma V` when $`q` is $`\Gamma`-equivariant).
* {forward}`TauCeti.ContCohomology.comp_eq_zero_iff_exists_smul` and
  {forward}`TauCeti.ContCohomology.comp_eq_zero_iff_exists_pow_smul`: on an $`a`-saturated
  $`R`-submodule $`Z \le (\Gamma \to T)`, the kernel of $`c \mapsto q \circ c` for
  $`\ker q = a \cdot T` (resp. $`a^m \cdot T`) is $`a \cdot Z` (resp. $`a^m \cdot Z`).
* {forward}`Representation.d0_mem_image_comp`: surjective $`\Gamma`-equivariant reduction hits every
  coboundary $`d_0 \Gamma V v`.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/BlochKato.lean][BlochKato] (the source's lemma on continuity of
composed crystalline cocycles, the source's lemma that composing a potentially crystalline cocycle
lands in $`Z_1`, the source's lemma on the kernel of the reduced cocycle map for potentially
crystalline representations).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[BlochKato]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/BlochKato.lean
-/

public section

open Topology Filter

namespace Representation

open TauCeti.ContCohomology

variable {R Γ T V : Type*} [AddCommGroup T] [AddCommGroup V]

/-- If $`c : \Gamma \to T` is a $`1`-cocycle eventually divisible by $`a : R` near $`1` and
{lean}`q : T →+ V` kills $`a \cdot T`, then $`q \circ c` is locally constant. -/
theorem isLocallyConstant_comp_of_eventually_smul
    [Semiring R] [Module R T] [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
    (ρ : Representation R Γ T) {c : Γ → T} (hc : ∀ g h : Γ, c (g * h) = c g + ρ g (c h))
    (a : R) (hdiv : ∀ᶠ g in 𝓝 (1 : Γ), ∃ y : T, c g = a • y)
    (q : T →+ V) (hq : ∀ y : T, q (a • y) = 0) :
    IsLocallyConstant (q ∘ c) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hmul : Filter.Tendsto (fun h : Γ ↦ g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa using ((continuous_const_mul g⁻¹).continuousAt (x := g)).tendsto
  filter_upwards [hmul.eventually hdiv] with h ⟨y, hy⟩
  have hgh : h = g * (g⁻¹ * h) := by simp
  rw [Function.comp_apply, Function.comp_apply, hgh, hc, hy, map_add, map_smul, hq, add_zero]

/-- An equivariant reduction killing $`a \cdot T` sends an eventually {lean}`a`-divisible
$`1`-cocycle into {lean}`TauCeti.ContCohomology.Z1 Γ V`. -/
theorem comp_mem_Z1_of_eventually_smul
    [Semiring R] [Module R T] [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [DistribMulAction Γ V]
    (ρ : Representation R Γ T) {c : Γ → T} (hc : ∀ g h : Γ, c (g * h) = c g + ρ g (c h))
    (a : R) (hdiv : ∀ᶠ g in 𝓝 (1 : Γ), ∃ y : T, c g = a • y)
    (q : T →+ V) (hq_eq : ∀ (g : Γ) (x : T), q (ρ g x) = g • q x)
    (hq : ∀ y : T, q (a • y) = 0) :
    q ∘ c ∈ Z1 Γ V := by
  rw [mem_Z1_iff]
  exact ⟨(isLocallyConstant_comp_of_eventually_smul ρ hc a hdiv q hq).continuous,
    fun g h ↦ by simp [hc g h, hq_eq, add_comm]⟩

end Representation

namespace TauCeti.ContCohomology

variable {R Γ T V : Type*} [AddCommGroup T] [AddCommGroup V]

/-- On an {lean}`a`-saturated {lean}`R`-submodule $`Z \le (\Gamma \to T)`, a map $`c \in Z` is
killed by {lean}`q : T →+ V` with kernel $`a \cdot T` if and only if $`c \in a \cdot Z`. -/
theorem comp_eq_zero_iff_exists_smul
    [CommRing R] [Module R T]
    {Z : Submodule R (Γ → T)} {a : R} (hZ : ∀ c : Γ → T, a • c ∈ Z → c ∈ Z)
    {q : T →+ V} (hq : q.ker = (LinearMap.lsmul R T a).range.toAddSubgroup)
    {c : Γ → T} (hc : c ∈ Z) :
    q ∘ c = 0 ↔ ∃ b ∈ Z, a • b = c := by
  constructor
  · intro h0
    have hdiv : ∀ g : Γ, ∃ y : T, a • y = c g := fun g ↦ by
      have hg : c g ∈ q.ker := by
        rw [AddMonoidHom.mem_ker]
        simpa [Function.comp_apply, Pi.zero_apply] using congrFun h0 g
      rwa [hq] at hg
    choose b hb using hdiv
    have hbc : a • b = c := funext hb
    exact ⟨b, hZ b (hbc.symm ▸ hc), hbc⟩
  · rintro ⟨b, -, rfl⟩
    refine funext fun g ↦ ?_
    rw [Function.comp_apply, Pi.zero_apply, ← AddMonoidHom.mem_ker, hq]
    exact ⟨b g, rfl⟩

/-- On an {lean}`a`-saturated {lean}`R`-submodule $`Z \le (\Gamma \to T)`, a map $`c \in Z` is
killed by {lean}`q : T →+ V` with kernel $`a^m \cdot T` if and only if $`c \in a^m \cdot Z`. -/
theorem comp_eq_zero_iff_exists_pow_smul
    [CommRing R] [Module R T]
    {Z : Submodule R (Γ → T)} {a : R} (hZ : ∀ c : Γ → T, a • c ∈ Z → c ∈ Z)
    {m : ℕ} {q : T →+ V} (hq : q.ker = (LinearMap.lsmul R T (a ^ m)).range.toAddSubgroup)
    {c : Γ → T} (hc : c ∈ Z) :
    q ∘ c = 0 ↔ ∃ b ∈ Z, a ^ m • b = c := by
  have hsat : ∀ k : ℕ, ∀ b : Γ → T, a ^ k • b ∈ Z → b ∈ Z := by
    intro k; induction k with
    | zero => intro b hb; simpa using hb
    | succ k ih => intro b hb; rw [pow_succ', mul_smul] at hb; exact ih b (hZ _ hb)
  exact comp_eq_zero_iff_exists_smul (hsat m) hq hc

end TauCeti.ContCohomology

namespace Representation

open TauCeti.ContCohomology

variable {R Γ T V : Type*} [AddCommGroup T] [AddCommGroup V]

/-- Surjective {lean}`Γ`-equivariant reduction sends coboundaries of {lean}`ρ` onto all coboundaries
of {lean}`V`. -/
theorem d0_mem_image_comp [Semiring R] [Module R T] [Group Γ] [DistribMulAction Γ V]
    (ρ : Representation R Γ T) {Z : Set (Γ → T)}
    (hZ : ∀ x : T, (fun g : Γ ↦ ρ g x - x) ∈ Z)
    {q : T →+ V} (hq_eq : ∀ (g : Γ) (x : T), q (ρ g x) = g • q x)
    (hq_surj : Function.Surjective q) (v : V) :
    d0 Γ V v ∈ (fun c ↦ q ∘ c) '' Z := by
  obtain ⟨x, rfl⟩ := hq_surj v
  exact ⟨fun g ↦ ρ g x - x, hZ x, funext fun g ↦ by simp [d0_apply, hq_eq]⟩

end Representation
