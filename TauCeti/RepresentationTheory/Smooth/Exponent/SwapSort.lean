/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.GroupTheory.Perm.AdjacentSwap.Sort
import scripts.DocRoles

set_option doc.verso true

/-!
# Sorting smooth-representation exponents by adjacent swaps

Let $`\rho` be a smooth $`A`-linear representation of a topological group $`G` on an $`A`-module
$`V`, $`C` a compact subgroup with invertible pro-order $`hC` : {name}`TauCeti.HasUnitProOrder` $`A`
$`C`, and $`T` a submonoid of $`G`. Given a $`(T, \xi)`-exponent $`\ell : V \to_A W`, a linear map
$`S : V \to_A W'` satisfying the $`(T, \eta)`-exponent identity on $`\ker \mathcal{l}`, and
$`w \in T` whose $`U`-operator commutes with every $`U_t` ($`t \in T`) on $`V^C`, the kernel-shifted
map $`\ell' := S \circ (\rho(w) \circ e_C - \xi(w) \cdot \operatorname{id})` is a
$`(T, \eta)`-exponent by {name}`Representation.IsExponent.comp_sub_smul`.

This file separates the pure linear-algebraic nonvanishing criteria for
$`S \circ (\rho(w) \circ e_C - c \cdot \operatorname{id})` at a vector $`y : V` in both branches of
an adjacent-swap step — the eigen-action branch
({forward (full := Representation.comp_sub_smul_apply_ne_zero_of_eq_smul)}`comp_sub_smul_apply_ne_zero_of_eq_smul`)
and the quadratic-relation branch
({forward (full := Representation.comp_sub_smul_apply_ne_zero_of_quadratic)}`comp_sub_smul_apply_ne_zero_of_quadratic`)
— bundles them into the unified swap step
{forward (full := Representation.IsExponent.exists_isExponent_ne_zero_of_ker_or_quadratic)}`IsExponent.exists_isExponent_ne_zero_of_ker_or_quadratic`,
and combines it with {name}`TauCeti.exists_antitone_of_covBy_swap` to obtain
{forward}`Representation.exists_antitone_isExponent_ne_zero` over any finite partial order $`m`.

## Main results

* {forward}`Representation.comp_sub_smul_apply_ne_zero_of_eq_smul`: nonvanishing of
  $`S \circ (\rho(w) \circ e_C - c \cdot \operatorname{id})` at $`y` when
  $`S(\rho(w)(e_C(y))) = d \cdot S(y)` with $`(d - c) \cdot S y \ne 0`.
* {forward}`Representation.comp_sub_smul_apply_ne_zero_of_quadratic`: nonvanishing under a quadratic
  relation $`q \cdot S(\rho(w)(e_C(y))) = \alpha \cdot S(y) + (q - 1) \cdot (c \cdot S(y))` with
  $`(\alpha - c) \cdot S y \ne 0`.
* {forward}`Representation.IsExponent.exists_isExponent_ne_zero_of_ker_or_quadratic`: unified
  adjacent-swap step producing a nonzero $`(T, \eta)`-exponent from either branch.
* {forward}`Representation.exists_antitone_isExponent_ne_zero`: sorts a permutation-indexed family
  of exponents via {name}`TauCeti.exists_antitone_of_covBy_swap` so $`f \circ \sigma` is antitone.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups I_, Compositio Math. *40*
  (1980), 387–406.
* T. Haines, R. Kottwitz, and A. Prasad, _Iwahori–Hecke algebras_, arXiv:math/0309168, §1.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file
[src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
(the source's theorem New.IsExponent.exists\_sorted), generalized from pro-$`p` Iwahori exponents of
$`\operatorname{GL}_N(F)` over $`\mathbb{C}` to arbitrary commutative rings $`A`, compact subgroups
$`C` of invertible pro-order, submonoids $`T`, and finite partial orders $`m`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Representation

section SingleStep

variable {A G V W' : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W'] [Module A W']
  {ρ : Representation A G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder A C}

/-- *Eigen-action nonvanishing.* If $`S(\rho(w)(e_C(y))) = d \cdot S(y)` and
{lean}`(d - c) • S y ≠ 0`, then
$`(S \circ (\rho(w) \circ e_C - c \cdot \operatorname{id}))(y) \ne 0`. -/
theorem comp_sub_smul_apply_ne_zero_of_eq_smul (S : V →ₗ[A] W') (w : G) {c d : A} {y : V}
    (hSy : S (ρ w (smoothAverage (ρ.comp C.subtype) hC y)) = d • S y) (hne : (d - c) • S y ≠ 0) :
    (S ∘ₗ (ρ w ∘ₗ smoothAverage (ρ.comp C.subtype) hC - c • LinearMap.id)) y ≠ 0 := by
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul, hSy, ← sub_smul] using hne

/-- *Quadratic-relation nonvanishing.* If
$`q \cdot S(\rho(w)(e_C(y))) = \alpha \cdot S(y) + (q - 1) \cdot (c \cdot S(y))` and
{lean}`(α - c) • S y ≠ 0`, then
$`(S \circ (\rho(w) \circ e_C - c \cdot \operatorname{id}))(y) \ne 0`. -/
theorem comp_sub_smul_apply_ne_zero_of_quadratic (S : V →ₗ[A] W') (w : G) {c q α : A} {y : V}
    (hquad : q • S (ρ w (smoothAverage (ρ.comp C.subtype) hC y)) = α • S y + (q - 1) • (c • S y))
    (hne : (α - c) • S y ≠ 0) :
    (S ∘ₗ (ρ w ∘ₗ smoothAverage (ρ.comp C.subtype) hC - c • LinearMap.id)) y ≠ 0 := by
  intro hzero
  apply hne
  have hmul : q • S (ρ w (smoothAverage (ρ.comp C.subtype) hC y)) - q • (c • S y) = 0 := by
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, smul_sub, smul_zero] using congrArg (q • ·) hzero
  linear_combination (norm := module) hmul - hquad

/-- *Unified adjacent-swap step.* Either the kernel branch or the quadratic-relation branch at
{lean}`y` produces a $`(T, \eta)`-exponent not vanishing at {lean}`y`. -/
theorem IsExponent.exists_isExponent_ne_zero_of_ker_or_quadratic {W : Type*} [AddCommGroup W]
    [Module A W] {T : Submonoid G} {ξ η : T →* A} {ℓ : V →ₗ[A] W}
    (hℓ : IsExponent ρ C hC T ξ ℓ) {S : V →ₗ[A] W'}
    (hS : ∀ (t : T) (z : V), ℓ z = 0 →
      S (ρ t (smoothAverage (ρ.comp C.subtype) hC z)) = η t • S z)
    (w : T)
    (hcomm : ∀ (t : T) (v : V), v ∈ invariants (ρ.comp C.subtype) →
      ρ.uOperator C hC w (ρ.uOperator C hC t v) = ρ.uOperator C hC t (ρ.uOperator C hC w v))
    {y : V}
    (hbranch : (ℓ y = 0 ∧ (η w - ξ w) • S y ≠ 0) ∨
      ∃ q α : A, q • S (ρ w (smoothAverage (ρ.comp C.subtype) hC y)) =
        α • S y + (q - 1) • (ξ w • S y) ∧ (α - ξ w) • S y ≠ 0) :
    ∃ ℓ' : V →ₗ[A] W', IsExponent ρ C hC T η ℓ' ∧ ℓ' y ≠ 0 := by
  refine ⟨_, hℓ.comp_sub_smul hS w hcomm, ?_⟩
  rcases hbranch with ⟨hy, hne⟩ | ⟨q, α, hquad, hne⟩
  · exact comp_sub_smul_apply_ne_zero_of_eq_smul S w.val (hS w y hy) hne
  · exact comp_sub_smul_apply_ne_zero_of_quadratic S w.val hquad hne

end SingleStep

section SwapSort

variable {A G V W m α : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  [PartialOrder m] [DecidableEq m] [Finite m] [LinearOrder α]
  {ρ : Representation A G V} [IsSmooth ρ]
  {C : Subgroup G} [CompactSpace C] {hC : TauCeti.HasUnitProOrder A C} {T : Submonoid G}

/-- *Sorting exponents to an antitone order by adjacent swaps.* Let $`f : m \to \alpha` score a
finite partial order {lean}`m`, and let {lean}`ξ : Equiv.Perm m → (T →* A)` and
{lean}`v : Equiv.Perm m → V` be permutation-indexed families of characters and vectors. If some
permutation carries a nonzero exponent and every covering ascent $`i \lessdot j` with
$`f(\sigma(i)) < f(\sigma(j))` admits a kernel-intertwining map $`S` and $`w \in T` (whose
$`U`-operator commutes with all $`U_t` on $`V^C`) satisfying either the kernel or quadratic-relation
nonvanishing condition at $`v(\sigma \cdot \operatorname{swap}(i, j))`, then some $`\sigma` has
$`\operatorname{Antitone}(f \circ \sigma)` and carries a nonzero exponent at $`v \sigma`. -/
theorem exists_antitone_isExponent_ne_zero (f : m → α) (ξ : Equiv.Perm m → (T →* A))
    (v : Equiv.Perm m → V)
    (hstart : ∃ σ : Equiv.Perm m, ∃ ℓ : V →ₗ[A] W, IsExponent ρ C hC T (ξ σ) ℓ ∧ ℓ (v σ) ≠ 0)
    (hstep : ∀ (σ : Equiv.Perm m) (i j : m), i ⋖ j → f (σ i) < f (σ j) →
      ∀ (ℓ : V →ₗ[A] W), IsExponent ρ C hC T (ξ σ) ℓ → ℓ (v σ) ≠ 0 →
        ∃ (w : T) (S : V →ₗ[A] W),
          (∀ (t : T) (z : V), z ∈ invariants (ρ.comp C.subtype) →
            ρ.uOperator C hC w (ρ.uOperator C hC t z) =
              ρ.uOperator C hC t (ρ.uOperator C hC w z)) ∧
          (∀ (t : T) (z : V), ℓ z = 0 →
            S (ρ t (smoothAverage (ρ.comp C.subtype) hC z)) = ξ (σ * Equiv.swap i j) t • S z) ∧
          ((ℓ (v (σ * Equiv.swap i j)) = 0 ∧
              (ξ (σ * Equiv.swap i j) w - ξ σ w) • S (v (σ * Equiv.swap i j)) ≠ 0) ∨
            ∃ q c : A,
              q • S (ρ w (smoothAverage (ρ.comp C.subtype) hC (v (σ * Equiv.swap i j)))) =
                c • S (v (σ * Equiv.swap i j)) + (q - 1) • (ξ σ w • S (v (σ * Equiv.swap i j))) ∧
              (c - ξ σ w) • S (v (σ * Equiv.swap i j)) ≠ 0)) :
    ∃ σ : Equiv.Perm m, Antitone (f ∘ σ) ∧
      ∃ ℓ : V →ₗ[A] W, IsExponent ρ C hC T (ξ σ) ℓ ∧ ℓ (v σ) ≠ 0 := by
  obtain ⟨σ, hP, hanti⟩ := TauCeti.exists_antitone_of_covBy_swap f
    (fun σ ↦ ∃ ℓ : V →ₗ[A] W, IsExponent ρ C hC T (ξ σ) ℓ ∧ ℓ (v σ) ≠ 0) hstart
    fun σ i j hij hlt ⟨ℓ, hℓ, hℓv⟩ ↦ by
      obtain ⟨w, S, hcomm, hS, hbranch⟩ := hstep σ i j hij hlt ℓ hℓ hℓv
      exact hℓ.exists_isExponent_ne_zero_of_ker_or_quadratic hS w hcomm hbranch
  exact ⟨σ, hanti, hP⟩

end SwapSort

end Representation
