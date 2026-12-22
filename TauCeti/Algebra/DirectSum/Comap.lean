/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Order.Filter.Cofinite
public import TauCeti.Data.DFinsupp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling a direct sum back along a map with finite fibres

Let $`h : \kappa \to \iota` be a map of index types with finite fibres, phrased as
{forward_lean}`Filter.Tendsto h Filter.cofinite Filter.cofinite`, and for each $`k : \kappa` let
$`\varphi(k)` from $`\beta(h(k))` to $`\gamma(k)` be an additive map. Then
$`\operatorname{comap}(h, hh, \varphi)` is the additive map from $`\bigoplus_i \beta(i)` to
$`\bigoplus_k \gamma(k)` whose $`k`-coordinate is $`\varphi k` applied to the $`h(k)`-coordinate of
its input. The output has finite support because the support of the input is finite and its preimage
under $`h` is again finite.

Mathlib's {name}`DirectSum.map` is the case $`h = \operatorname{id}`, and
{name}`DFinsupp.comapDomain` is, up to the additive maps, the case of an injective $`h`. Allowing
several $`k` over the same $`i` is what a restriction map between residue direct sums of a finite
extension of Dedekind domains needs: each prime $`v` below has finitely many primes $`w` above it,
and every one of them receives a coordinate from $`v`.

## Main definitions

* {forward}`DirectSum.comap`: the pullback along $`h` of a direct sum, twisted by the maps
  $`\varphi k`.

## Main results

* {forward}`DirectSum.comap_apply`: the coordinate formula.
* {forward}`DirectSum.comap_of`, {forward}`DirectSum.comap_of_of_ne`: on a single summand at $`i`,
  the $`k`-coordinate is $`\varphi k` applied to it when $`h(k) = i`, and zero otherwise.
* {forward}`DirectSum.comap_unique`: an additive map with the same values on single summands is
  $`\operatorname{comap}(h, hh, \varphi)`.
* {forward}`DirectSum.support_comap_subset`: the support of the output lies over the support of the
  input.
* {forward}`DirectSum.comap_id_eq_map`, {forward}`DirectSum.comap_comp`: along the identity it is
  {name}`DirectSum.map`, and pullbacks compose along composites of index maps.
-/

public section

open Filter

namespace DirectSum

variable {ι κ μ : Type*} {β : ι → Type*} {γ : κ → Type*} {δ : μ → Type*}
  [∀ i, AddCommMonoid (β i)] [∀ k, AddCommMonoid (γ k)] [∀ m, AddCommMonoid (δ m)]

/-- The coordinates of {lean}`x` read along a map {lean}`h` with finite fibres are nonzero at only
finitely many indices. -/
private theorem finite_setOf_comap_ne_zero {h : κ → ι} (hh : Tendsto h cofinite cofinite)
    (φ : ∀ k, β (h k) →+ γ k) (x : ⨁ i, β i) : {k | φ k (x (h k)) ≠ 0}.Finite := by
  have hfin : (h ⁻¹' {i | x i ≠ 0}).Finite := by
    simpa [mem_cofinite, ← Set.preimage_compl] using
      hh (DFinsupp.finite_support x).compl_mem_cofinite
  exact hfin.subset fun k hk hx ↦ hk (by rw [hx, map_zero])

/-- *Pullback of a direct sum along a map with finite fibres.* For $`h : \kappa \to \iota` with
finite fibres and additive maps $`\varphi(k)` from $`\beta(h(k))` to $`\gamma(k)`, the additive map
{lean}`(⨁ i, β i) →+ ⨁ k, γ k` whose $`k`-coordinate is $`\varphi(k)(x(h(k)))`
({forward}`DirectSum.comap_apply`). -/
noncomputable def comap (h : κ → ι) (hh : Tendsto h cofinite cofinite)
    (φ : ∀ k, β (h k) →+ γ k) : (⨁ i, β i) →+ ⨁ k, γ k where
  toFun x := DFinsupp.ofSupportFinite (fun k ↦ φ k (x (h k))) (finite_setOf_comap_ne_zero hh φ x)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- The {lean}`k`-coordinate of {lean}`DirectSum.comap h hh φ x` is {lean}`φ k` applied to the
{lean}`h k`-coordinate of {lean}`x`. -/
@[simp]
theorem comap_apply (h : κ → ι) (hh : Tendsto h cofinite cofinite) (φ : ∀ k, β (h k) →+ γ k)
    (x : ⨁ i, β i) (k : κ) : comap h hh φ x k = φ k (x (h k)) :=
  DFinsupp.ofSupportFinite_apply _ _ k

/-- On a single summand {lean}`b` at {lean}`h k`, the {lean}`k`-coordinate of
{lean}`DirectSum.comap h hh φ` is {lean}`φ k b`. -/
theorem comap_of [DecidableEq ι] (h : κ → ι) (hh : Tendsto h cofinite cofinite)
    (φ : ∀ k, β (h k) →+ γ k) (k : κ) (b : β (h k)) : comap h hh φ (of β (h k) b) k = φ k b := by
  simp

/-- On a single summand at {lean}`i`, the coordinate of {lean}`DirectSum.comap h hh φ` at an index
{lean}`k` with {lean}`h k ≠ i` vanishes. -/
theorem comap_of_of_ne [DecidableEq ι] (h : κ → ι) (hh : Tendsto h cofinite cofinite)
    (φ : ∀ k, β (h k) →+ γ k) {i : ι} {k : κ} (hk : h k ≠ i) (b : β i) :
    comap h hh φ (of β i b) k = 0 := by
  simp [of_eq_of_ne _ _ _ hk]

/-- *Uniqueness of the pullback.* An additive map {lean}`(⨁ i, β i) →+ ⨁ k, γ k` sending a single
summand $`b` at $`h(k)` to a family with $`k`-coordinate $`\varphi k b`, and a single summand at
$`i` to a family vanishing at every $`k` with $`h k \ne i`, is {lean}`DirectSum.comap h hh φ`. -/
theorem comap_unique [DecidableEq ι] {h : κ → ι} (hh : Tendsto h cofinite cofinite)
    {φ : ∀ k, β (h k) →+ γ k} (G : (⨁ i, β i) →+ ⨁ k, γ k)
    (hG : ∀ k (b : β (h k)), G (of β (h k) b) k = φ k b)
    (hG' : ∀ i (b : β i) k, h k ≠ i → G (of β i b) k = 0) :
    G = comap h hh φ := by
  refine addHom_ext fun i b ↦ DFinsupp.ext fun k ↦ ?_
  by_cases hk : h k = i
  · subst hk
    rw [hG, comap_of]
  · rw [hG' i b k hk, comap_of_of_ne _ _ _ hk]

/-- The support of {lean}`DirectSum.comap h hh φ x` lies in the preimage under {lean}`h` of the
support of {lean}`x`. -/
theorem support_comap_subset [DecidableEq ι] [DecidableEq κ] [∀ i (b : β i), Decidable (b ≠ 0)]
    [∀ k (c : γ k), Decidable (c ≠ 0)]
    (h : κ → ι) (hh : Tendsto h cofinite cofinite) (φ : ∀ k, β (h k) →+ γ k) (x : ⨁ i, β i) :
    ↑(DFinsupp.support (comap h hh φ x)) ⊆ h ⁻¹' ↑(DFinsupp.support x) := by
  intro k hk
  simp only [Finset.mem_coe, DFinsupp.mem_support_iff, comap_apply, Set.mem_preimage] at hk ⊢
  exact fun hx ↦ hk (by rw [hx, map_zero])

/-- Along the identity of the index type, the pullback is {name}`DirectSum.map`. -/
@[simp]
theorem comap_id_eq_map (hh : Tendsto (id : ι → ι) cofinite cofinite) {γ : ι → Type*}
    [∀ i, AddCommMonoid (γ i)] (φ : ∀ i, β i →+ γ i) : comap id hh φ = map φ := by
  ext x i
  simp

/-- Pullbacks compose: pulling back along {lean}`h` and then along {lean}`g` is pulling back along
$`h \circ g`, with the composite maps on coordinates. -/
theorem comap_comp {h : κ → ι} (hh : Tendsto h cofinite cofinite) {g : μ → κ}
    (hg : Tendsto g cofinite cofinite) (φ : ∀ k, β (h k) →+ γ k) (ψ : ∀ m, γ (g m) →+ δ m) :
    (comap g hg ψ).comp (comap h hh φ) =
      comap (h ∘ g) (hh.comp hg) fun m ↦ (ψ m).comp (φ (g m)) := by
  ext x m
  simp

end DirectSum
