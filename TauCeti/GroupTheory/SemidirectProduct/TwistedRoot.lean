/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Algebra.Group.End
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.SemidirectProduct
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted roots in a coset of a semidirect product

Let a group $`Q` act on a group $`N` through a monoid homomorphism $`\varphi` from $`Q` to
$`\operatorname{MulAut}(N)`, and let $`\sigma : Q`. The elements of $`N \rtimes[\varphi] Q` over
$`\sigma` are the products $`\operatorname{inl}(a) \cdot \operatorname{inr}(\sigma)`, and the power
of $`\operatorname{inl}(a) \cdot \operatorname{inr}(\sigma)` with exponent the order $`d` of
$`\sigma` is {forward_lean (ns := MonoidHom.IsTwistedRoot)}`inl` of the twisted norm
$`a \cdot \varphi(\sigma)(a) \cdots (\varphi(\sigma))^{d - 1}(a)` ({name}`TauCeti.inl_mul_inr_pow`).
Conjugation by {forward_lean (ns := MonoidHom.IsTwistedRoot)}`inl x`, $`x : N`, carries
$`\operatorname{inl}(a) \cdot \operatorname{inr}(\sigma)` to
$`\operatorname{inl}(x \cdot a \cdot \varphi(\sigma)(x)^{-1}) \cdot \operatorname{inr}(\sigma)`
({name}`TauCeti.inl_mul_inl_mul_inr_mul_inv`), so functions on the coset of $`\sigma` invariant
under conjugation by $`N` are the functions of $`a : N` invariant under the twisted conjugation
$`a \mapsto x \cdot a \cdot \varphi(\sigma)(x)^{-1}`.

Write $`N^{\sigma}` for the subgroup of points of $`N` fixed by $`\varphi \sigma`. A _twisted root
function_ for $`\sigma` ({forward}`MonoidHom.IsTwistedRoot`) is a map $`\rho : N^{\sigma} \to N`,
equivariant under conjugation by elements of $`N` carrying one fixed point to another, whose twisted
norm is the identity. Then
$`r(\gamma) = \operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma)` is, for every
$`\gamma : N^{\sigma}`, an element over $`\sigma` whose $`d`-th power is
{forward_lean (ns := MonoidHom.IsTwistedRoot)}`inl γ`, and these roots are compatible with
conjugation. This file shows that, for finite $`N`, they parametrize the coset of $`\sigma` up to
conjugation by $`N`, more precisely that every $`g` over $`\sigma` with
$`g^{d} = \operatorname{inl}(\gamma)` is conjugate by $`N` to $`r \gamma`, and that they compute
sums over the coset of functions invariant under conjugation by $`N`. A function $`\Psi` on
$`N \rtimes[\varphi] Q` _descends_ over the coset of $`\sigma` to a function $`X` on $`N^{\sigma}`
({forward}`MonoidHom.DescendsOnCoset`) if $`\Psi g = X \gamma` whenever $`g` lies over $`\sigma` and
$`g^{d} = \operatorname{inl}(\gamma)`; for $`\Psi` invariant under conjugation by $`N` this says
$`X(\gamma) = \Psi(r(\gamma))`.

In Shintani descent $`N = \operatorname{GL}_n(k')` and $`Q = \operatorname{Gal}(k'/k)` for finite
fields $`k \subseteq k'`; the points fixed by $`\sigma` form $`\operatorname{GL}_n(k_0)`, $`k_0` the
fixed field of $`\sigma`. A twisted root function exists there
({name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedRoot")}`TauCeti.exists_isTwistedRoot_glMapMulAut`),
and the results below are the properties of the roots $`r \gamma` and the isometry between functions
on the coset of $`\sigma` in $`\operatorname{GL}_n(k') \rtimes \operatorname{Gal}(k'/k)` invariant
under conjugation by $`\operatorname{GL}_n(k')` and class functions on $`\operatorname{GL}_n(k_0)`.

## Main results

* {forward}`MonoidHom.IsTwistedRoot.inl_mul_inr_pow_orderOf`:
  $`r(\gamma)^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\gamma)` for every
  $`\gamma : N^{\sigma}`.
* {forward}`MonoidHom.IsTwistedRoot.inl_mul_mul_inv`: if a fixed point $`v` conjugates $`\gamma` to
  $`\delta`, then conjugation by {forward_lean (ns := MonoidHom.IsTwistedRoot)}`inl v` carries
  $`r \gamma` to $`r \delta`.
* {forward}`MonoidHom.IsTwistedRoot.map_eq_self_and_mul_mul_inv_eq`: if
  {forward_lean (ns := MonoidHom.IsTwistedRoot)}`inl x` conjugates $`r \delta` to $`r \gamma`, then
  $`x` is fixed by $`\varphi \sigma` and conjugates $`\delta` to $`\gamma`.
* {forward}`MonoidHom.IsTwistedRoot.exists_mul_mul_inv_eq_of_mem`: for finite $`N` and a subgroup
  $`B` of $`N` stable under $`\varphi \sigma` that contains $`\rho \gamma` for its fixed points
  $`\gamma`, every $`a \in B` is $`x \cdot \rho(\gamma) \cdot \varphi(\sigma)(x)^{-1}` with
  $`x \in B` and $`\gamma \in B`.
* {forward}`MonoidHom.IsTwistedRoot.exists_inl_mul_mul_inv_eq`: for finite $`N`, every element over
  $`\sigma` is conjugate by an element of $`N` to some $`r \gamma`.
* {forward}`MonoidHom.IsTwistedRoot.restrict`: a twisted root function restricts to a subgroup
  $`H \le N` carrying an action compatible with $`\varphi \sigma` whenever $`\rho` preserves $`H`.
* {forward}`MonoidHom.IsTwistedRoot.exists_inl_mul_mul_inv_eq_of_pow_orderOf`: for finite $`N`,
  every element over $`\sigma` whose $`\operatorname{orderOf}(\sigma)`-th power is
  {forward_lean (ns := MonoidHom.IsTwistedRoot)}`inl γ` is conjugate by an element of $`N` to
  $`r \gamma`.
* {forward}`MonoidHom.IsTwistedRoot.apply_eq_apply_of_pow_orderOf`: for finite $`N`, any
  $`N`-conjugation-invariant function on $`N \rtimes[\varphi] Q` descends on the coset of $`\sigma`
  to $`\gamma \mapsto f(r(\gamma))`.
* {forward}`MonoidHom.IsTwistedRoot.descendsOnCoset_iff`: for finite $`N`, a function invariant
  under conjugation by $`N` descends to $`X` exactly when $`X \gamma` is its value at $`r \gamma`.
* {forward}`MonoidHom.IsTwistedRoot.card_smul_sum_eq`: for finite $`N` and a function $`f` on $`N`
  invariant under $`a \mapsto x \cdot a \cdot \varphi(\sigma)(x)^{-1}`,
  $`\#N^{\sigma} \bullet \sum_{a} f(a) = \#N \bullet \sum_{\gamma : N^{\sigma}} f(\rho(\gamma))`.
* {forward}`MonoidHom.IsTwistedRoot.inv_card_mul_sum_star_mul_eq`: the isometry: for finite $`N` and
  functions $`\Psi, \Psi'` on the coset of $`\sigma`, invariant under conjugation by $`N`, that
  descend to functions $`X, X'` on $`N^{\sigma}`, the normalized pairing
  $`(\#N)^{-1} \cdot \sum_{a} \operatorname{star}(\Psi(a)) \cdot \Psi'(a)` over the coset equals the
  normalized pairing
  $`(\#N^{\sigma})^{-1} \cdot \sum_{\gamma} \operatorname{star}(X(\gamma)) \cdot X'(\gamma)` over
  $`N^{\sigma}`.

## Provenance

Adapted from [src/Lib/LocalGL/Shintani/CosetRootChoice.lean][CosetRootChoice] of
https://github.com/lsernau/grh-lean (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC): [New.IsRootChoice][CosetRootChoice-73],
[New.IsRootChoice.exists\_conj\_eq\_of\_map\_eq][CosetRootChoice-391],
[New.IsRootChoice.index\_mul\_finMean\_eq\_classInner][CosetRootChoice-400],
[New.IsRootChoice.restrict\_subgroup][CosetRootChoice-421], and
[New.IsRootChoice.descendsOnCoset\_comp][CosetRootChoice-434]; the descent predicate follows
[New.DescendsOnCoset][CosetDescent-57] there and in
[src/Lib/LocalGL/Shintani/CosetDescent.lean][CosetDescent].

## References

* T. Shintani, _Two remarks on irreducible characters of finite general linear groups_,
  J. Math. Soc. Japan 28 (1976), 396–414.

[CosetRootChoice]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetRootChoice.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[CosetDescent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetDescent.lean
[CosetRootChoice-73]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetRootChoice.lean#L73
[CosetRootChoice-391]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetRootChoice.lean#L391
[CosetRootChoice-400]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetRootChoice.lean#L400
[CosetRootChoice-421]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetRootChoice.lean#L421
[CosetRootChoice-434]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetRootChoice.lean#L434
[CosetDescent-57]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetDescent.lean#L57
-/

public section

open Finset SemidirectProduct

namespace MonoidHom

variable {N Q : Type*} [Group N] [Group Q]

/-- A *twisted root function* for $`\sigma : Q` acting on {lean}`N` through {lean}`φ` is a map
{lean}`ρ` from the subgroup $`N^{\sigma}` of points fixed by {lean}`φ σ` to {lean}`N` such that

* if $`x : N` conjugates $`\gamma : N^{\sigma}` to $`\delta : N^{\sigma}`, then it conjugates
  $`\rho \gamma` to $`\rho \delta`;
* for every $`\gamma : N^{\sigma}` the twisted norm
  $`\rho(\gamma) \cdot \varphi(\sigma)(\rho(\gamma)) \cdots (\varphi(\sigma))^{d - 1}(\rho(\gamma))`,
  $`d = \operatorname{orderOf}(\sigma)`, is $`\gamma`. -/
structure IsTwistedRoot (φ : Q →* MulAut N) (σ : Q)
    (ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N) : Prop where
  /-- If {lean}`x` conjugates the fixed point {lean}`γ` to the fixed point {lean}`δ`, it conjugates
  {lean}`ρ γ` to {lean}`ρ δ`. -/
  conj_eq {x : N} {γ δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (h : x * γ * x⁻¹ = δ) : ρ δ = x * ρ γ * x⁻¹
  /-- For a fixed point {lean}`γ`, the twisted norm of {lean}`ρ γ` over the order of {lean}`σ` is
  {lean}`γ`. -/
  twistedNorm_eq (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
    (φ σ).toMonoidHom.twistedNorm (orderOf σ) (ρ γ) = γ

/-- A function {lean}`Ψ` on $`N \rtimes[\varphi] Q` *descends* over the coset of {lean}`σ` to a
function {lean}`X` on the subgroup $`N^{\sigma}` of points fixed by {lean}`φ σ` if
$`\Psi g = X \gamma` for every $`g` over {lean}`σ` and every $`\gamma : N^{\sigma}` with
$`g^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\gamma)`. -/
def DescendsOnCoset {α : Type*} (φ : Q →* MulAut N) (σ : Q) (Ψ : N ⋊[φ] Q → α)
    (X : TauCeti.fixedSubgroup (φ σ).toMonoidHom → α) : Prop :=
  ∀ (g : N ⋊[φ] Q) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom), g.right = σ →
    g ^ orderOf σ = SemidirectProduct.inl (γ : N) → Ψ g = X γ

/-- Unfolding {name}`MonoidHom.DescendsOnCoset`: {lean}`Ψ` descends to {lean}`X` over the coset of
{lean}`σ` if and only if $`\Psi g = X \gamma` for every $`g` over {lean}`σ` and every
$`\gamma : N^{\sigma}` with $`g^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\gamma)`. -/
theorem descendsOnCoset_iff_forall {α : Type*} {φ : Q →* MulAut N} {σ : Q}
    {Ψ : N ⋊[φ] Q → α} {X : TauCeti.fixedSubgroup (φ σ).toMonoidHom → α} :
    φ.DescendsOnCoset σ Ψ X ↔ ∀ (g : N ⋊[φ] Q) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      g.right = σ → g ^ orderOf σ = SemidirectProduct.inl (γ : N) → Ψ g = X γ :=
  Iff.rfl

namespace IsTwistedRoot

variable {φ : Q →* MulAut N} {σ : Q} {ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N}

/-- For a fixed point {lean}`γ`, the root
$`\operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma)` is an {lean}`orderOf σ`-th root
of {forward_lean}`inl γ`. -/
theorem inl_mul_inr_pow_orderOf (h : φ.IsTwistedRoot σ ρ)
    (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
    (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ : N ⋊[φ] Q) ^ orderOf σ =
      SemidirectProduct.inl (γ : N) := by
  rw [TauCeti.inl_mul_inr_pow, h.twistedNorm_eq, pow_orderOf_eq_one, map_one, mul_one]

/-- If a point {lean}`v` fixed by {lean}`φ σ` conjugates the fixed point {lean}`γ` to {lean}`δ`,
then conjugation by {forward_lean}`inl v` carries the root of {lean}`γ` to the root of {lean}`δ`. -/
theorem inl_mul_mul_inv (h : φ.IsTwistedRoot σ ρ) {v : N}
    {γ δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom} (hv : φ σ v = v) (hγδ : v * γ * v⁻¹ = δ) :
    SemidirectProduct.inl v * (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) *
      (SemidirectProduct.inl v)⁻¹ =
      (SemidirectProduct.inl (ρ δ) * SemidirectProduct.inr σ : N ⋊[φ] Q) := by
  rw [TauCeti.inl_mul_inl_mul_inr_mul_inv, hv, h.conj_eq hγδ]

/-- If conjugation by {forward_lean}`inl x` carries the root of {lean}`δ` to the root of {lean}`γ`,
for fixed points $`\gamma, \delta`, then {lean}`x` is fixed by {lean}`φ σ` and
$`x \cdot \delta \cdot x^{-1} = \gamma`. -/
theorem map_eq_self_and_mul_mul_inv_eq (h : φ.IsTwistedRoot σ ρ) {x : N}
    {γ δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (hx : SemidirectProduct.inl x * (SemidirectProduct.inl (ρ δ) * SemidirectProduct.inr σ) *
      (SemidirectProduct.inl x)⁻¹ =
        (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ : N ⋊[φ] Q)) :
    φ σ x = x ∧ x * δ * x⁻¹ = γ := by
  have hconj : x * δ * x⁻¹ = γ := by
    refine SemidirectProduct.inl_injective (φ := φ) ?_
    calc SemidirectProduct.inl (x * δ * x⁻¹)
        = SemidirectProduct.inl x * SemidirectProduct.inl (δ : N) *
          (SemidirectProduct.inl x)⁻¹ := by
          simp only [map_mul, map_inv]
      _ = (SemidirectProduct.inl x * (SemidirectProduct.inl (ρ δ) * SemidirectProduct.inr σ) *
          (SemidirectProduct.inl x)⁻¹) ^ orderOf σ := by
        rw [conj_pow, h.inl_mul_inr_pow_orderOf]
      _ = SemidirectProduct.inl (γ : N) := by rw [hx, h.inl_mul_inr_pow_orderOf]
  refine ⟨?_, hconj⟩
  rw [TauCeti.inl_mul_inl_mul_inr_mul_inv, h.conj_eq hconj] at hx
  exact inv_injective (mul_left_cancel (SemidirectProduct.inl_injective (mul_right_cancel hx)))

/-- If {lean}`x` and {lean}`x₀` twist the roots of the fixed points {lean}`γ` and {lean}`γ₀` to the
same element, {lean}`x * ρ γ * (φ σ x)⁻¹ = x₀ * ρ γ₀ * (φ σ x₀)⁻¹`, then $`x^{-1} \cdot x_0` is
fixed by {lean}`φ σ` and conjugates {lean}`γ₀` to {lean}`γ`. -/
private theorem inv_mul_of_twist_eq (h : φ.IsTwistedRoot σ ρ) {x x₀ : N}
    {γ γ₀ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (hP : x * ρ γ * (φ σ x)⁻¹ = x₀ * ρ γ₀ * (φ σ x₀)⁻¹) :
    φ σ (x⁻¹ * x₀) = x⁻¹ * x₀ ∧ x⁻¹ * x₀ * γ₀ * (x⁻¹ * x₀)⁻¹ = γ := by
  refine h.map_eq_self_and_mul_mul_inv_eq ?_
  rw [TauCeti.inl_mul_inl_mul_inr_mul_inv]
  congr 2
  rw [map_mul, map_inv]
  calc x⁻¹ * x₀ * ρ γ₀ * ((φ σ x)⁻¹ * φ σ x₀)⁻¹
      = x⁻¹ * (x₀ * ρ γ₀ * (φ σ x₀)⁻¹) * φ σ x := by group
    _ = ρ γ := by rw [← hP]; group

section Finite

variable [Fintype N] [Fintype (TauCeti.fixedSubgroup (φ σ).toMonoidHom)]

/-- For a subgroup {lean}`B` of {lean}`N`, the fibres of
$`(x, \gamma) \mapsto x \cdot \rho(\gamma) \cdot \varphi(\sigma)(x)^{-1}` on the pairs with
$`x \in B` and $`\gamma \in B` have $`\#(B \cap N^{\sigma})` elements: the fibre through
$`(x_0, \gamma_0)` consists of the $`(x_0 \cdot v^{-1}, v \cdot \gamma_0 \cdot v^{-1})` with
$`v \in B \cap N^{\sigma}`. -/
private theorem card_filter_twist_eq [DecidableEq N] (h : φ.IsTwistedRoot σ ρ) (B : Subgroup N)
    [DecidablePred (· ∈ B)] {x₀ : N} {γ₀ : TauCeti.fixedSubgroup (φ σ).toMonoidHom}
    (hx₀ : x₀ ∈ B) (hγ₀ : (γ₀ : N) ∈ B) :
    #{t ∈ ({x | x ∈ B} : Finset N) ×ˢ
      ({γ | (γ : N) ∈ B} : Finset (TauCeti.fixedSubgroup (φ σ).toMonoidHom)) |
        t.1 * ρ t.2 * (φ σ t.1)⁻¹ = x₀ * ρ γ₀ * (φ σ x₀)⁻¹} =
      #{v : TauCeti.fixedSubgroup (φ σ).toMonoidHom | (v : N) ∈ B} := by
  symm
  refine card_bij' (fun v _ ↦ (x₀ * (v : N)⁻¹, v * γ₀ * v⁻¹))
    (fun t ht ↦ ⟨t.1⁻¹ * x₀, (h.inv_mul_of_twist_eq (mem_filter.mp ht).2).1⟩) ?_ ?_ ?_ ?_
  · intro v hv
    have hvB : (v : N) ∈ B := (mem_filter.mp hv).2
    have hv' : φ σ v = v := v.property
    have hρ := h.conj_eq (x := v) (γ := γ₀) (δ := v * γ₀ * v⁻¹)
      (by simp only [Subgroup.coe_mul, Subgroup.coe_inv])
    simp only [mem_filter, mem_product, mem_univ, true_and, map_mul, map_inv, hv', hρ,
      Subgroup.coe_mul, Subgroup.coe_inv]
    refine ⟨⟨B.mul_mem hx₀ (B.inv_mem hvB), B.mul_mem (B.mul_mem hvB hγ₀) (B.inv_mem hvB)⟩, ?_⟩
    group
  · intro t ht
    simp only [mem_filter, mem_product, mem_univ, true_and] at ht ⊢
    exact B.mul_mem (B.inv_mem ht.1.1) hx₀
  · intro v _
    ext
    simp
  · rintro ⟨x, γ⟩ ht
    refine Prod.ext (by simp) (Subtype.ext ?_)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    exact (h.inv_mul_of_twist_eq (mem_filter.mp ht).2).2

/-- For a subgroup {lean}`B` of {lean}`N` stable under {lean}`φ σ` and containing $`\rho \gamma` for
every fixed point $`\gamma \in B`, the elements
$`x \cdot \rho(\gamma) \cdot \varphi(\sigma)(x)^{-1}` with $`x \in B` and $`\gamma \in B` fill
{lean}`B`: their number of fibres is $`\#B \cdot \#(B \cap N^{\sigma}) / \#(B \cap N^{\sigma})`. -/
private theorem image_twist_eq [DecidableEq N] (h : φ.IsTwistedRoot σ ρ) (B : Subgroup N)
    [DecidablePred (· ∈ B)] (hB : ∀ b ∈ B, φ σ b ∈ B)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B) :
    (({x | x ∈ B} : Finset N) ×ˢ
      ({γ | (γ : N) ∈ B} : Finset (TauCeti.fixedSubgroup (φ σ).toMonoidHom))).image
      (fun t ↦ t.1 * ρ t.2 * (φ σ t.1)⁻¹) = ({x | x ∈ B} : Finset N) := by
  set D : Finset (N × TauCeti.fixedSubgroup (φ σ).toMonoidHom) :=
    ({x | x ∈ B} : Finset N) ×ˢ
      ({γ | (γ : N) ∈ B} : Finset (TauCeti.fixedSubgroup (φ σ).toMonoidHom))
  set T : N × TauCeti.fixedSubgroup (φ σ).toMonoidHom → N := fun t ↦ t.1 * ρ t.2 * (φ σ t.1)⁻¹
  have hsub : D.image T ⊆ ({x | x ∈ B} : Finset N) := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    simp only [D, mem_product, mem_filter, mem_univ, true_and] at ht
    simpa [T] using B.mul_mem (B.mul_mem ht.1 (hρ _ ht.2)) (B.inv_mem (hB _ ht.1))
  have hfib (b : N) (hb : b ∈ D.image T) :
      #{t ∈ D | T t = b} = #{v : TauCeti.fixedSubgroup (φ σ).toMonoidHom | (v : N) ∈ B} := by
    obtain ⟨⟨x₀, γ₀⟩, ht, rfl⟩ := mem_image.mp hb
    simp only [D, mem_product, mem_filter, mem_univ, true_and] at ht
    exact h.card_filter_twist_eq B ht.1 ht.2
  have hcard := card_eq_sum_card_image T D
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_product] at hcard
  have hpos : 0 < #{v : TauCeti.fixedSubgroup (φ σ).toMonoidHom | (v : N) ∈ B} :=
    card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _, B.one_mem⟩⟩
  exact eq_of_subset_of_card_le hsub (Nat.eq_of_mul_eq_mul_right hpos hcard).le

/-- *Sums over the coset of {lean}`σ`.* For finite {lean}`N` and a function {lean}`f` on {lean}`N`,
invariant under the twisted conjugation $`a \mapsto x \cdot a \cdot \varphi(\sigma)(x)^{-1}`
(equivalently, $`\operatorname{inl}(a) \cdot \operatorname{inr}(\sigma) \mapsto f(a)` is a function
on the coset of {lean}`σ` invariant under conjugation by {forward_lean}`inl x`, $`x : N`),
$`\#N^{\sigma} \bullet \sum_{a} f(a) = \#N \bullet \sum_{\gamma : N^{\sigma}} f(\rho(\gamma))`. -/
theorem card_smul_sum_eq (h : φ.IsTwistedRoot σ ρ) {M : Type*} [AddCommMonoid M] (f : N → M)
    (hf : ∀ x a : N, f (x * a * (φ σ x)⁻¹) = f a) :
    Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) • ∑ a, f a =
      Fintype.card N • ∑ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, f (ρ γ) := by
  classical
  set P : N × TauCeti.fixedSubgroup (φ σ).toMonoidHom → N := fun t ↦ t.1 * ρ t.2 * (φ σ t.1)⁻¹
  have himage : univ.image P = univ := by
    have h' := h.image_twist_eq ⊤ (fun _ _ ↦ Subgroup.mem_top _) fun _ _ ↦ Subgroup.mem_top _
    simpa only [Subgroup.mem_top, filter_true, univ_product_univ] using h'
  have hfib (x₀ : N) (γ₀ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
      #{t | P t = P (x₀, γ₀)} = Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) := by
    have h' := h.card_filter_twist_eq ⊤ (Subgroup.mem_top x₀) (Subgroup.mem_top (γ₀ : N))
    simpa only [Subgroup.mem_top, filter_true, card_univ, univ_product_univ] using h'
  calc Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) • ∑ a, f a
      = ∑ b ∈ univ.image P, #{t | P t = b} • f b := by
        rw [himage, ← sum_nsmul]
        refine sum_congr rfl fun b _ ↦ ?_
        obtain ⟨⟨x₀, γ₀⟩, -, rfl⟩ := mem_image.mp (himage ▸ mem_univ b)
        rw [hfib]
    _ = ∑ t, f (P t) := (sum_comp f P).symm
    _ = Fintype.card N • ∑ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, f (ρ γ) := by
        rw [Fintype.sum_prod_type, ← card_univ, ← sum_const]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun γ _ ↦ hf x (ρ γ)

/-- *Shintani's isometry.* Let {lean}`N` be finite with {forward_lean}`#N ≠ 0` in {lean}`K`, and let
$`\Psi, \Psi'` be functions on the coset of {lean}`σ`, given as functions of
$`a \mapsto \operatorname{inl}(a) \cdot \operatorname{inr}(\sigma)` and invariant under conjugation
by {lean}`N`, that descend to functions $`X, X'` on $`N^{\sigma}`: whenever
$`(\operatorname{inl}(a) \cdot \operatorname{inr}(\sigma))^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\gamma)`,
$`\Psi a = X \gamma` and $`\Psi' a = X' \gamma`. Then the normalized pairing of {lean}`Ψ` and
{lean}`Ψ'` over the coset equals the normalized pairing of {lean}`X` and {lean}`X'` over
$`N^{\sigma}`. -/
theorem inv_card_mul_sum_star_mul_eq (h : φ.IsTwistedRoot σ ρ) {K : Type*} [DivisionSemiring K]
    [Star K] (hN : (Fintype.card N : K) ≠ 0) (Ψ Ψ' : N → K)
    (X X' : TauCeti.fixedSubgroup (φ σ).toMonoidHom → K)
    (hΨ : ∀ x a : N, Ψ (x * a * (φ σ x)⁻¹) = Ψ a) (hΨ' : ∀ x a : N, Ψ' (x * a * (φ σ x)⁻¹) = Ψ' a)
    (hX : ∀ (a : N) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      (SemidirectProduct.inl a * SemidirectProduct.inr σ : N ⋊[φ] Q) ^ orderOf σ =
        SemidirectProduct.inl (γ : N) → Ψ a = X γ)
    (hX' : ∀ (a : N) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      (SemidirectProduct.inl a * SemidirectProduct.inr σ : N ⋊[φ] Q) ^ orderOf σ =
        SemidirectProduct.inl (γ : N) → Ψ' a = X' γ) :
    (Fintype.card N : K)⁻¹ * ∑ a, star (Ψ a) * Ψ' a =
      (Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) : K)⁻¹ *
        ∑ γ, star (X γ) * X' γ := by
  have hsum := h.card_smul_sum_eq (fun a ↦ star (Ψ a) * Ψ' a) fun x a ↦ by rw [hΨ, hΨ']
  have hroot (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
      star (Ψ (ρ γ)) * Ψ' (ρ γ) = star (X γ) * X' γ := by
    rw [hX _ _ (h.inl_mul_inr_pow_orderOf γ), hX' _ _ (h.inl_mul_inr_pow_orderOf γ)]
  rw [sum_congr rfl fun γ _ ↦ hroot γ, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hH : (Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) : K) ≠ 0 := by
    obtain ⟨m, hm⟩ := (TauCeti.fixedSubgroup (φ σ).toMonoidHom).card_subgroup_dvd_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hm
    exact fun h0 ↦ hN (by rw [hm, Nat.cast_mul, h0, zero_mul])
  have hcomm := (Nat.cast_commute (Fintype.card N) ((Fintype.card
    (TauCeti.fixedSubgroup (φ σ).toMonoidHom) : K))).inv_left₀.inv_right₀
  set a : K := (Fintype.card N : K)
  set b : K := (Fintype.card (TauCeti.fixedSubgroup (φ σ).toMonoidHom) : K)
  calc a⁻¹ * ∑ x, star (Ψ x) * Ψ' x = a⁻¹ * (b⁻¹ * (b * ∑ x, star (Ψ x) * Ψ' x)) := by
        rw [inv_mul_cancel_left₀ hH]
    _ = b⁻¹ * (a⁻¹ * (a * ∑ γ, star (X γ) * X' γ)) := by
        rw [hsum]
        exact hcomm.left_comm _
    _ = b⁻¹ * ∑ γ, star (X γ) * X' γ := by
        rw [inv_mul_cancel_left₀ hN]

end Finite

/-- *Twisted conjugacy in a subgroup.* Let {lean}`N` be finite and let {lean}`B` be a subgroup of
{lean}`N`, stable under {lean}`φ σ`, that contains $`\rho \gamma` for every fixed point
$`\gamma \in B`. Then every $`a \in B` is $`x \cdot \rho(\gamma) \cdot \varphi(\sigma)(x)^{-1}` for
some $`x \in B` and some fixed point $`\gamma \in B`. -/
theorem exists_mul_mul_inv_eq_of_mem [Finite N] (h : φ.IsTwistedRoot σ ρ) {B : Subgroup N}
    (hB : ∀ b ∈ B, φ σ b ∈ B)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B) {a : N}
    (ha : a ∈ B) :
    ∃ x ∈ B, ∃ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom,
      (γ : N) ∈ B ∧ x * ρ γ * (φ σ x)⁻¹ = a := by
  classical
  have := Fintype.ofFinite N
  have := Fintype.ofFinite (TauCeti.fixedSubgroup (φ σ).toMonoidHom)
  have hmem : a ∈ ({x | x ∈ B} : Finset N) := mem_filter.mpr ⟨mem_univ a, ha⟩
  rw [← h.image_twist_eq B hB hρ] at hmem
  obtain ⟨⟨x, γ⟩, ht, hxγ⟩ := mem_image.mp hmem
  simp only [mem_product, mem_filter, mem_univ, true_and] at ht
  exact ⟨x, ht.1, γ, ht.2, hxγ⟩

/-- For finite {lean}`N`, *every element over {lean}`σ` is conjugate by an element of {lean}`N` to a
root*: if {lean}`g.right = σ`, then
$`\operatorname{inl}(x) \cdot (\operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma)) \cdot \operatorname{inl}(x)^{-1} = g`
for some $`x : N` and some $`\gamma : N^{\sigma}`. -/
theorem exists_inl_mul_mul_inv_eq [Finite N] (h : φ.IsTwistedRoot σ ρ) (g : N ⋊[φ] Q)
    (hg : g.right = σ) :
    ∃ (x : N) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom),
      SemidirectProduct.inl x * (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) *
        (SemidirectProduct.inl x)⁻¹ = g := by
  obtain ⟨x, -, γ, -, hxγ⟩ := h.exists_mul_mul_inv_eq_of_mem (B := ⊤)
    (fun _ _ ↦ Subgroup.mem_top _) (fun _ _ ↦ Subgroup.mem_top _) (Subgroup.mem_top g.left)
  exact ⟨x, γ, TauCeti.inl_mul_inl_mul_inr_mul_inv_eq_of_eq hg hxγ⟩

/-- A twisted root function restricts to a subgroup $`H \le N` with an action
{lean}`ψ : Q' →* MulAut H` compatible with {lean}`φ σ` at an element $`\sigma' : Q'` of the same
order, whenever {lean}`ρ` maps $`H \cap N^{\sigma}` into {lean}`H`. -/
theorem restrict (h : φ.IsTwistedRoot σ ρ) {Q' : Type*} [Group Q'] {H : Subgroup N}
    {ψ : Q' →* MulAut H} {σ' : Q'} (hord : orderOf σ' = orderOf σ)
    (hact : ∀ x : H, (ψ σ' x : N) = φ σ x)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ H → ρ γ ∈ H) :
    ψ.IsTwistedRoot σ' fun γ : TauCeti.fixedSubgroup (ψ σ').toMonoidHom ↦
      ⟨ρ ⟨(γ : H), TauCeti.mem_fixedSubgroup.2
        ((hact (γ : H)).symm.trans (congrArg Subtype.val γ.property))⟩,
        hρ _ (γ : H).property⟩ where
  conj_eq {x γ δ} hconj := by
    apply Subtype.ext
    exact h.conj_eq (by simpa [Subgroup.coe_mul, Subgroup.coe_inv] using congrArg Subtype.val hconj)
  twistedNorm_eq γ := by
    apply Subtype.ext
    rw [hord]
    exact (H.subtype.map_twistedNorm (τ := (ψ σ').toMonoidHom) (τ' := (φ σ).toMonoidHom)
      (fun x ↦ hact x) _ _).trans (h.twistedNorm_eq _)

/-- For finite {lean}`H`, an element over {lean}`σ` with left component in {lean}`H` is conjugate,
by an element of {lean}`H`, to a chosen root of a fixed point in {lean}`H`, provided {lean}`H` is
stable under the powers of {lean}`σ` and {lean}`ρ` preserves {lean}`H`. -/
theorem exists_inl_mul_mul_inv_eq_of_mem (h : φ.IsTwistedRoot σ ρ)
    {H : Subgroup N} [Finite H]
    (hH : ∀ (q : Subgroup.zpowers σ) {x : N}, x ∈ H → φ q x ∈ H)
    (hρ : ∀ δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (δ : N) ∈ H → ρ δ ∈ H)
    (g : N ⋊[φ] Q) (hg : g.right = σ) (hgH : g.left ∈ H) :
    ∃ (y : H) (δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom), (δ : N) ∈ H ∧
      SemidirectProduct.inl (y : N) * (SemidirectProduct.inl (ρ δ) * SemidirectProduct.inr σ) *
        (SemidirectProduct.inl (y : N))⁻¹ = g := by
  let ψ := (φ.comp (Subgroup.zpowers σ).subtype).restrictMulAut H hH
  let σ' : Subgroup.zpowers σ := ⟨σ, Subgroup.mem_zpowers σ⟩
  have hact (x : H) : (ψ σ' x : N) = φ σ x :=
    MonoidHom.restrictMulAut_apply_coe _ H hH σ' x
  obtain ⟨y, δ, hyδ⟩ :=
    (h.restrict (Subgroup.orderOf_coe σ').symm hact hρ).exists_inl_mul_mul_inv_eq
    (SemidirectProduct.inl ⟨g.left, hgH⟩ * SemidirectProduct.inr σ') (by simp)
  let δ' : TauCeti.fixedSubgroup (φ σ).toMonoidHom :=
    ⟨(δ : H), (hact (δ : H)).symm.trans (congrArg Subtype.val δ.property)⟩
  refine ⟨y, δ', (δ : H).property, ?_⟩
  have hL := congrArg (fun z ↦ (z.left : N)) hyδ
  rw [TauCeti.inl_mul_inl_mul_inr_mul_inv] at hL ⊢
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr,
    SemidirectProduct.right_inl, map_one, mul_one, Subgroup.coe_mul, Subgroup.coe_inv] at hL
  simp only [hact] at hL
  rw [hL, ← hg, inl_left_mul_inr_right]

/-- For finite {lean}`N`, every element {lean}`g` over {lean}`σ` whose {lean}`orderOf σ`-th power is
{forward_lean}`inl γ` is conjugate by an element of {lean}`N` to the chosen root
$`\operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma)`. -/
theorem exists_inl_mul_mul_inv_eq_of_pow_orderOf [Finite N] (h : φ.IsTwistedRoot σ ρ)
    (g : N ⋊[φ] Q) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) (hg : g.right = σ)
    (hpow : g ^ orderOf σ = SemidirectProduct.inl (γ : N)) :
    ∃ x : N,
      SemidirectProduct.inl x * (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) *
        (SemidirectProduct.inl x)⁻¹ = g := by
  let C : Subgroup N := Subgroup.centralizer {(γ : N)}
  have hγ_fix : φ σ γ = γ := γ.property
  have hγ_zpow (k : ℤ) : φ (σ ^ k) γ = γ := by
    -- `IsFixedPt` is the equality `f x = x`, and `MulAut.toPerm` preserves the action;
    -- the type annotation selects the permutation API for integer powers.
    have hfix := (show Function.IsFixedPt (MulAut.toPerm N (φ σ)) (γ : N)
      from hγ_fix).perm_zpow k
    rw [← map_zpow, ← map_zpow] at hfix
    exact hfix
  have hC_stab : ∀ (q : Subgroup.zpowers σ) {x : N}, x ∈ C → φ q x ∈ C := fun q _ hx ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp q.property
    rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    simpa only [← hk, hγ_zpow k] using hx.map (φ (σ ^ k))
  have hρC : ∀ δ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (δ : N) ∈ C → ρ δ ∈ C := fun δ hδ ↦ by
    rw [Subgroup.mem_centralizer_singleton_iff] at hδ ⊢
    exact eq_mul_inv_iff_mul_eq.mp (h.conj_eq (x := (γ : N)) (γ := δ) (δ := δ)
      (by rw [hδ.symm.eq, mul_inv_cancel_right]))
  have hgC : g.left ∈ C := by
    have hcomm : g * SemidirectProduct.inl (γ : N) * g⁻¹ = SemidirectProduct.inl (γ : N) := by
      rw [← hpow, ← pow_succ', pow_succ, mul_inv_cancel_right]
    rw [SemidirectProduct.mul_inl_mul_inv, hg, hγ_fix] at hcomm
    exact Subgroup.mem_centralizer_singleton_iff.2
      (mul_inv_eq_iff_eq_mul.mp (SemidirectProduct.inl_injective hcomm))
  obtain ⟨x, δ', _, hx_eq⟩ := h.exists_inl_mul_mul_inv_eq_of_mem hC_stab hρC g hg hgC
  have hδ_eq : δ' = γ := Subtype.ext <| by
    have hconj : (x : N) * δ' * (x : N)⁻¹ = γ := SemidirectProduct.inl_injective (φ := φ) <| by
      rw [map_mul, map_mul, map_inv, ← h.inl_mul_inr_pow_orderOf, ← conj_pow, hx_eq, hpow]
    have hxγ := (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm.eq
    exact mul_left_cancel (hxγ ▸ mul_inv_eq_iff_eq_mul.mp hconj)
  rw [hδ_eq] at hx_eq
  exact ⟨x, hx_eq⟩

/-- For finite {lean}`N`, any {lean}`N`-conjugation-invariant function on $`N \rtimes[\varphi] Q`
descends on the coset of {lean}`σ` to
$`\gamma \mapsto f(\operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma))`. -/
theorem apply_eq_apply_of_pow_orderOf [Finite N] (h : φ.IsTwistedRoot σ ρ) {α : Type*}
    {f : N ⋊[φ] Q → α} (hf : ∀ (x : N) (g : N ⋊[φ] Q),
      f (SemidirectProduct.inl x * g * (SemidirectProduct.inl x)⁻¹) = f g)
    {g : N ⋊[φ] Q} {γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom} (hg : g.right = σ)
    (hpow : g ^ orderOf σ = SemidirectProduct.inl (γ : N)) :
    f g = f (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) := by
  obtain ⟨x, rfl⟩ := h.exists_inl_mul_mul_inv_eq_of_pow_orderOf g γ hg hpow
  exact hf x _

/-- *Descent through the roots.* For finite {lean}`N`, a function {lean}`Ψ` on
$`N \rtimes[\varphi] Q` invariant under conjugation by the elements {forward_lean}`inl x`, $`x : N`,
descends over the coset of {lean}`σ` to {lean}`X` if and only if $`X \gamma` is the value of
{lean}`Ψ` at the root $`\operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma)` of
$`\gamma` for every $`\gamma : N^{\sigma}`. -/
theorem descendsOnCoset_iff [Finite N] (h : φ.IsTwistedRoot σ ρ) {α : Type*}
    {Ψ : N ⋊[φ] Q → α}
    (hΨ : ∀ (x : N) (g : N ⋊[φ] Q),
      Ψ (SemidirectProduct.inl x * g * (SemidirectProduct.inl x)⁻¹) = Ψ g)
    {X : TauCeti.fixedSubgroup (φ σ).toMonoidHom → α} :
    φ.DescendsOnCoset σ Ψ X ↔
      ∀ γ, Ψ (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) = X γ := by
  refine ⟨fun hX γ ↦ hX _ γ (by simp) (h.inl_mul_inr_pow_orderOf γ), fun hX g γ hg hγ ↦ ?_⟩
  rw [h.apply_eq_apply_of_pow_orderOf hΨ hg hγ, hX]

end IsTwistedRoot

end MonoidHom

namespace SemidirectProduct

open TauCeti

/-- *Coset-descent pairing identity on a semidirect product.* If $`\Psi, \Psi'` on
$`N \rtimes[\varphi] Q` are invariant under conjugation by {lean}`N`, and on every non-identity
coset $`\sigma \ne 1` the fixed subgroup of $`\varphi \sigma` equals {lean}`H`, a twisted root
exists, and $`\Psi, \Psi'` descend ({name}`MonoidHom.DescendsOnCoset`) to $`X, X'` on {lean}`H`,
then
$`|Q| \cdot \langle\Psi, \Psi'\rangle_{N \rtimes Q} = \langle\Psi|_N, \Psi'|_N\rangle_N + (|Q| - 1) \cdot \langle X, X'\rangle_H`.
-/
theorem card_mul_inv_card_mul_sum_star_mul_eq_add_sub_one_mul {N Q K : Type*} [Group N] [Group Q]
    [Fintype N] [Fintype Q] [DivisionRing K] [Star K] {φ : Q →* MulAut N} [Fintype (N ⋊[φ] Q)]
    (hN : (Fintype.card N : K) ≠ 0) (hQ : (Fintype.card Q : K) ≠ 0)
    {H : Subgroup N} [Fintype H] (X X' : H → K) (Ψ Ψ' : N ⋊[φ] Q → K)
    (hΨ : ∀ (x : N) (g : N ⋊[φ] Q), Ψ (inl x * g * (inl x)⁻¹) = Ψ g)
    (hΨ' : ∀ (x : N) (g : N ⋊[φ] Q), Ψ' (inl x * g * (inl x)⁻¹) = Ψ' g)
    (hfix : ∀ σ : Q, σ ≠ 1 → fixedSubgroup (φ σ).toMonoidHom = H)
    (hroot : ∀ σ : Q, σ ≠ 1 → ∃ ρ, φ.IsTwistedRoot σ ρ)
    (hX : ∀ (σ : Q) (hσ : σ ≠ 1),
      φ.DescendsOnCoset σ Ψ (X ∘ MulEquiv.subgroupCongr (hfix σ hσ)))
    (hX' : ∀ (σ : Q) (hσ : σ ≠ 1),
      φ.DescendsOnCoset σ Ψ' (X' ∘ MulEquiv.subgroupCongr (hfix σ hσ))) :
    (Fintype.card Q : K) * ((Fintype.card (N ⋊[φ] Q) : K)⁻¹ * ∑ g, star (Ψ g) * Ψ' g) =
      (Fintype.card N : K)⁻¹ * ∑ a : N, star (Ψ (inl a)) * Ψ' (inl a) +
        ((Fintype.card Q : K) - 1) * ((Fintype.card H : K)⁻¹ * ∑ γ : H, star (X γ) * X' γ) := by
  classical
  rw [card_mul_inv_card_mul_sum_star_mul hQ]
  congr 1
  have hcoset (σ : Q) (hσ : σ ∈ Finset.univ.erase (1 : Q)) :
      (Fintype.card N : K)⁻¹ * ∑ a : N, star (Ψ (inl a * inr σ)) * Ψ' (inl a * inr σ) =
        (Fintype.card H : K)⁻¹ * ∑ γ : H, star (X γ) * X' γ := by
    have hσ1 : σ ≠ 1 := Finset.ne_of_mem_erase hσ
    obtain ⟨ρ, hρ⟩ := hroot σ hσ1
    have hinv (F : N ⋊[φ] Q → K) (hF : ∀ (x : N) (g : N ⋊[φ] Q), F (inl x * g * (inl x)⁻¹) = F g)
        (x a : N) : F (inl (x * a * (φ σ x)⁻¹) * inr σ) = F (inl a * inr σ) := by
      rw [← inl_mul_inl_mul_inr_mul_inv, hF]
    let eH : fixedSubgroup (φ σ).toMonoidHom ≃ H := (MulEquiv.subgroupCongr (hfix σ hσ1)).toEquiv
    rw [hρ.inv_card_mul_sum_star_mul_eq hN (fun a ↦ Ψ (inl a * inr σ))
      (fun a ↦ Ψ' (inl a * inr σ)) (fun γ ↦ X (eH γ)) (fun γ ↦ X' (eH γ))
      (hinv Ψ hΨ) (hinv Ψ' hΨ')
      (fun a γ hpow ↦ (MonoidHom.descendsOnCoset_iff_forall.mp (hX σ hσ1)) _ γ (by simp) hpow)
      (fun a γ hpow ↦ (MonoidHom.descendsOnCoset_iff_forall.mp (hX' σ hσ1)) _ γ (by simp) hpow),
      Fintype.card_congr eH]
    congr 1
    exact Fintype.sum_equiv eH (fun γ ↦ star (X (eH γ)) * X' (eH γ))
      (fun γ ↦ star (X γ) * X' γ) fun _ ↦ rfl
  simp [Finset.sum_congr rfl hcoset, Finset.card_univ, Nat.cast_sub Fintype.card_pos]

end SemidirectProduct
