/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
public import TauCeti.RepresentationTheory.Coboundary
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Coboundary injectivity and cyclotomic vanishing for Hodge–Tate representations

This file establishes general reduction lemmas for coboundary injectivity and cyclotomic-twist
vanishing of submodules of $`\Gamma \to T` for Hodge–Tate representations without jump $`0`,
building on {name}`Representation.coboundary` and
{name}`Representation.apply_eq_zero_of_coboundary_injective_of_rank_eq`.

## Main results

* {forward}`PadicComplex.coboundary_injective_of_hodgeTateJump_eq_zero`: when
  $`\operatorname{hodgeTateJump}(j, \rho, \gamma, 0) = 0` and a family of Hodge–Tate maps separates
  points of $`T`, the coboundary map {name}`Representation.coboundary` of $`\rho` is injective
  ($`T^{\Gamma} = 0`).
* {forward}`PadicComplex.coboundary_injective_of_hodgeTateJump_eq_zero_of_span`: finite-free
  specialization where the space of $`\gamma`-semilinear maps from $`T` to $`\mathbb{C}_p` is
  spanned by Hodge–Tate maps.
* {forward}`PadicComplex.coboundary_injective_of_eventually_twist`: when $`\Gamma` acts on $`T` near
  $`1` via $`\operatorname{twist}(-a)` with $`a \ne 0`, the coboundary map of $`\rho` is injective
  ($`T^{\Gamma} = 0`).
* {forward}`PadicComplex.apply_eq_zero_of_eventually_twist_of_rank_eq`: conditional vanishing for an
  arbitrary finite-rank full-rank submodule $`Z \le (\Gamma \to T)`
  ($`\operatorname{rank}_R(Z) = \operatorname{rank}_R(T)`) when $`\Gamma` acts via
  $`\operatorname{twist}(-a)` near $`1` with $`a \ne 0` (in the crystalline-cocycle application,
  this full-rank equality holds when $`a > 0`, i.e., when there are no negative Hodge–Tate jumps).

## Provenance

Adapted and generalized from [grh-lean](https://github.com/lsernau/grh-lean) (at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/BlochKato.lean][BlochKato] (the source's lemma that a coboundary of a
potentially crystalline representation is a scalar multiple, the source's lemma on the vanishing of
crystalline cocycles for the cyclotomic character).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[BlochKato]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/BlochKato.lean
-/

public section

open Filter Module Submodule LinearMap Function
open scoped Topology

namespace PadicComplex

section HodgeTateCoboundary

variable {p : ℕ} [Fact p.Prime] {Γ R T : Type*} [Monoid Γ] [CommRing R]
  [AddCommGroup T] [Module R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- If {lean}`Set.range j ∈ 𝓝 1`, {lean}`hodgeTateMaps j ρ γ 0` is finite over {lean}`PadicAlgCl p`,
{lean}`hodgeTateJump j ρ γ 0 = 0`, and {lean}`b` is a family of Hodge–Tate maps separating points of
{lean}`T`, then {lean}`ρ.coboundary` is injective (equivalently, $`T^{\Gamma} = 0`). -/
theorem coboundary_injective_of_hodgeTateJump_eq_zero
    [Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ 0)]
    {m : Type*} (hj : Set.range j ∈ 𝓝 1)
    {k : m → ℤ} {b : m → (T →ₛₗ[γ] ℂ_[p])} (hb : ∀ y, b y ∈ hodgeTateMaps j ρ γ (k y))
    (hb_sep : ∀ x : T, (∀ y : m, b y x = 0) → x = 0)
    (h0 : hodgeTateJump j ρ γ 0 = 0) :
    Injective ρ.coboundary := by
  have hbot : hodgeTateMaps j ρ γ 0 = ⊥ :=
    (hodgeTateJump_eq_zero_iff (j := j) (ρ := ρ) (γ := γ) 0).mp h0
  refine ρ.coboundary_injective_iff.mpr fun x hx_fix ↦ hb_sep x fun y ↦ ?_
  by_cases hky : k y = 0
  · have hmem : b y ∈ hodgeTateMaps j ρ γ 0 := hky ▸ hb y
    rw [hbot, Submodule.mem_bot] at hmem
    simp [hmem]
  · exact apply_eq_zero_of_mem_hodgeTateMaps_of_eventually_eq hj hky (hb y)
      (Eventually.of_forall fun g ↦ by rw [hx_fix g])

/-- If {lean}`T` is finite free over {lean}`R`, {lean}`Set.range j ∈ 𝓝 1`, {lean}`γ : R →+* ℂ_[p]`
is injective, {lean}`T →ₛₗ[γ] ℂ_[p]` is spanned by Hodge–Tate maps, and
{lean}`hodgeTateJump j ρ γ 0 = 0`, then {lean}`ρ.coboundary` is injective (equivalently,
$`T^{\Gamma} = 0`). -/
theorem coboundary_injective_of_hodgeTateJump_eq_zero_of_span [Module.Free R T] [Module.Finite R T]
    {m : Type*} (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    {k : m → ℤ} {b : m → (T →ₛₗ[γ] ℂ_[p])} (hb : ∀ y, b y ∈ hodgeTateMaps j ρ γ (k y))
    (hb_span : ⊤ ≤ Submodule.span ℂ_[p] (Set.range b))
    (h0 : hodgeTateJump j ρ γ 0 = 0) :
    Injective ρ.coboundary := by
  let e := Module.Free.chooseBasis R T
  have : Module.Finite ℂ_[p] (T →ₛₗ[γ] ℂ_[p]) :=
    Module.Finite.equiv (e.semilinearMapEquivFun ℂ_[p] γ).symm
  have : Module.Finite (PadicAlgCl p) (hodgeTateMaps j ρ γ 0) :=
    finite_hodgeTateMaps (ρ := ρ) (γ := γ) hj 0
  refine coboundary_injective_of_hodgeTateJump_eq_zero hj hb (fun x hb_zero ↦ ?_) h0
  have hall : ∀ f : T →ₛₗ[γ] ℂ_[p], f x = 0 := fun f ↦ by
    have hf : f ∈ Submodule.span ℂ_[p] (Set.range b) := hb_span trivial
    refine Submodule.span_induction (fun g hg ↦ ?_) (by simp)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c g _ h ↦ by simp [h]) hf
    obtain ⟨y, rfl⟩ := hg
    exact hb_zero y
  refine e.forall_coord_eq_zero_iff.mp fun i ↦ hγ ?_
  simpa [map_zero] using hall (γ.toSemilinearMap.comp (e.coord i))

/-- If {lean}`Set.range j ∈ 𝓝 1`, {lean}`γ : R →+* ℂ_[p]` is injective, {lean}`T` is torsion-free
over {lean}`R`, and {lean}`Γ` acts on {lean}`T` near $`1` through a scalar {lean}`a_char : Γ → R`
matching $`\operatorname{twist}(-a)` near $`1` with $`a \ne 0`, then {lean}`ρ.coboundary` is
injective (equivalently, $`T^{\Gamma} = 0`). -/
theorem coboundary_injective_of_eventually_twist [Module.IsTorsionFree R T]
    (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    (a_char : Γ → R) {a : ℤ} (ha : a ≠ 0)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a_char g) = twist (-a) (j g).toRingEquiv)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a_char g • x) :
    Injective ρ.coboundary := by
  have : IsDomain R := hγ.isDomain
  refine ρ.coboundary_injective_iff.mpr fun x hfix ↦ ?_
  by_contra hx_ne
  have htw_g : ∀ᶠ g in comap j (𝓝 1), twist (-a) (j g).toRingEquiv = 1 :=
    (h_char.and (h_act x)).mono fun g ⟨hg, hgx⟩ ↦ by
      have hsub : (a_char g - 1) • x = 0 := by
        rw [sub_smul, one_smul, ← hgx, hfix g, sub_self]
      have ha1 : a_char g = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx_ne)
      rw [← hg, ha1, map_one]
  have htw : ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      twist (-a) σ.toRingEquiv * σ • (1 : ℂ_[p]) = twist 0 σ.toRingEquiv * 1 := by
    rw [← map_comap_of_mem hj, eventually_map]
    filter_upwards [htw_g] with g h1
    simp [h1]
  exact one_ne_zero (eq_zero_of_eventually_twist_mul_smul_eq (neg_ne_zero.mpr ha) htw)

/-- Conditional cyclotomic-twist vanishing ($`a \ne 0`): if {lean}`Γ` acts on {lean}`T` near $`1`
through a scalar {lean}`a_char : Γ → R` matching $`\chi^{-a}` near $`1` ($`a \ne 0`), and
$`Z \le (\Gamma \to T)` is a finite-rank {lean}`R`-submodule containing all coboundaries with
{lean}`Module.rank R Z = Module.rank R T`, then every $`c \in Z` vanishes at every $`s : \Gamma`
with {lean}`ρ s = 1`. In the crystalline-cocycle application, the full-rank hypothesis {lean}`hrank`
holds when there are no negative Hodge–Tate jumps (i.e. $`a > 0`). -/
theorem apply_eq_zero_of_eventually_twist_of_rank_eq.{u} {p : ℕ} [Fact p.Prime] {Γ T : Type u}
    {R : Type*} [Monoid Γ] [CommRing R] [AddCommGroup T] [Module R T] [Module.IsTorsionFree R T]
    {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {ρ : Representation R Γ T} {γ : R →+* ℂ_[p]}
    (hj : Set.range j ∈ 𝓝 1) (hγ : Injective γ)
    (a_char : Γ → R) {a : ℤ} (ha : a ≠ 0)
    (h_char : ∀ᶠ g in comap j (𝓝 1), γ (a_char g) = twist (-a) (j g).toRingEquiv)
    (h_act : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ g x = a_char g • x)
    {Z : Submodule R (Γ → T)} (hcob : ∀ x : T, ρ.coboundary x ∈ Z)
    (h_lt : Module.rank R Z < Cardinal.aleph0)
    (hrank : Module.rank R Z = Module.rank R T)
    {c : Γ → T} (hc : c ∈ Z) {s : Γ} (hρs : ρ s = 1) :
    c s = 0 := by
  have : IsDomain R := hγ.isDomain
  exact ρ.apply_eq_zero_of_coboundary_injective_of_rank_eq
    (coboundary_injective_of_eventually_twist hj hγ a_char ha h_char h_act)
    hcob h_lt hrank hc hρs

end HodgeTateCoboundary

end PadicComplex
