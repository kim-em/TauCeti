/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm homomorphisms on semidirect products

Let a finite group $`Q` act on a group $`N` via $`\varphi`, a monoid homomorphism from $`Q` to
$`\operatorname{MulAut}(N)`, and let $`\nu`, a monoid homomorphism from $`N` to $`A` be a monoid
homomorphism into a commutative monoid $`A`. The *norm homomorphism*
{forward}`MonoidHom.normHom`, a monoid homomorphism $`N \rtimes_{\varphi} Q \to A`, sends $`s` to
$`\prod_{\tau \in Q} \nu(\varphi(\tau)(\operatorname{left}(s)))`.

Because the twist by {name}`SemidirectProduct.right` of $`a` in
$`\operatorname{left}(a b) = \operatorname{left}(a) \cdot \varphi(\operatorname{right}(a))(\operatorname{left}(b))`
permutes $`Q`, $`\operatorname{normHom}(\varphi, \nu)` is a monoid homomorphism. When $`\sigma : Q`
generates $`Q` ($`\operatorname{zpowers}(\sigma) = \top`), the orbit product coincides with the
product over $`0 \le i < \operatorname{orderOf}(\sigma)`, so
$`\operatorname{normHom}(\varphi, \nu)(s) = \nu(\operatorname{left}(s^{\operatorname{orderOf}(\sigma)}))`
on the coset $`\operatorname{right}(s) = \sigma`. In particular,
$`\operatorname{normHom}(\varphi, \nu)` descends on the coset of $`\sigma`
({name}`MonoidHom.DescendsOnCoset`) to $`\nu` restricted to $`N^{\sigma}`.

## Main results

* {forward}`MonoidHom.normHom`: the norm homomorphism
  $`s \mapsto \prod_{\tau \in Q} \nu(\varphi(\tau)(\operatorname{left}(s)))`.
* {forward}`MonoidHom.normHom_apply`, {forward}`MonoidHom.normHom_inl`,
  {forward}`MonoidHom.normHom_inr`, {forward}`MonoidHom.normHom_eq_pow_card`: evaluation formulas.
* {forward}`MonoidHom.comp_normHom`, {forward}`MonoidHom.normHom_one`,
  {forward}`MonoidHom.normHom_mul`: functoriality and pointwise multiplicativity in $`\nu`.
* {forward}`MonoidHom.normHom_eq_map_left_pow_orderOf`: when
  $`\operatorname{zpowers}(\sigma) = \top` and $`\operatorname{right}(s) = \sigma`,
  $`\operatorname{normHom}(\varphi, \nu)(s) = \nu(\operatorname{left}(s^{\operatorname{orderOf}(\sigma)}))`.
* {forward}`MonoidHom.descendsOnCoset_normHom` and
  {forward}`MonoidHom.normHom_inl_mul_inr_of_isTwistedRoot`: coset descent to $`N^{\sigma}` and
  evaluation on twisted roots $`\operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma)`.

## References

* Adapted from the source's norm-character lemma for semidirect products in
  [src/Lib/LocalGL/Shintani/CosetDescent.lean][CosetDescent] of grh-lean
  (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), generalized from Galois actions on unit groups $`S^x \rtimes \operatorname{Gal}(k'/k)` with
  complex characters to arbitrary finite-group actions $`\varphi`, a monoid homomorphism from $`Q`
  to $`\operatorname{MulAut}(N)` and monoid homomorphisms into any commutative monoid $`A`.

[CosetDescent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetDescent.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace MonoidHom

open SemidirectProduct

variable {N Q A : Type*} [Group N] [Group Q] [Fintype Q] [CommMonoid A]

/-- Given a finite group {lean}`Q` acting on a group {lean}`N` via {lean}`φ : Q →* MulAut N` and a
monoid homomorphism {lean}`ν : N →* A` into a commutative monoid {lean}`A`, the *norm homomorphism*
{lean}`N ⋊[φ] Q →* A` sends $`s` to
$`\prod_{\tau \in Q} \nu(\varphi(\tau)(\operatorname{left}(s)))`. -/
def normHom (φ : Q →* MulAut N) (ν : N →* A) : N ⋊[φ] Q →* A where
  toFun s := ∏ τ : Q, ν (φ τ s.left)
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_left, map_mul, Finset.prod_mul_distrib]
    congr 1
    rw [← Equiv.prod_comp (Equiv.mulRight a.right) fun τ : Q ↦ ν (φ τ b.left)]
    simp [map_mul]

/-- Evaluation of {name}`MonoidHom.normHom` at $`s : N \rtimes[\varphi] Q`. -/
@[simp]
theorem normHom_apply (φ : Q →* MulAut N) (ν : N →* A) (s : N ⋊[φ] Q) :
    normHom φ ν s = ∏ τ : Q, ν (φ τ s.left) := by rfl

/-- On {forward_lean}`inl x`, {name}`MonoidHom.normHom` is the product of {lean}`ν` over the
{lean}`Q`-orbit of {lean}`x`. -/
theorem normHom_inl (φ : Q →* MulAut N) (ν : N →* A) (x : N) :
    normHom φ ν (SemidirectProduct.inl x) = ∏ τ : Q, ν (φ τ x) := by rfl

/-- {name}`MonoidHom.normHom` is trivial on the acting group {lean}`Q`. -/
theorem normHom_inr (φ : Q →* MulAut N) (ν : N →* A) (q : Q) :
    normHom φ ν (SemidirectProduct.inr q) = 1 := by simp [normHom_apply]

/-- Post-composition with a monoid homomorphism {lean}`f : A →* B` commutes with
{name}`MonoidHom.normHom`. -/
theorem comp_normHom {B : Type*} [CommMonoid B] (φ : Q →* MulAut N) (ν : N →* A) (f : A →* B) :
    f.comp (normHom φ ν) = normHom φ (f.comp ν) := by ext s; simp [map_prod]

/-- The norm homomorphism of the trivial homomorphism is trivial. -/
@[simp]
theorem normHom_one (φ : Q →* MulAut N) : normHom φ (1 : N →* A) = 1 := by ext s; simp

/-- {name}`MonoidHom.normHom` is multiplicative in $`\nu`. -/
@[simp]
theorem normHom_mul (φ : Q →* MulAut N) (ν₁ ν₂ : N →* A) :
    normHom φ (ν₁ * ν₂) = normHom φ ν₁ * normHom φ ν₂ := by ext s; simp [Finset.prod_mul_distrib]

/-- If {lean}`ν` is constant on the {lean}`Q`-orbit of {lean}`s.left`, then
{lean}`normHom φ ν s = ν s.left ^ Fintype.card Q`. -/
theorem normHom_eq_pow_card (φ : Q →* MulAut N) (ν : N →* A) (s : N ⋊[φ] Q)
    (hν : ∀ τ : Q, ν (φ τ s.left) = ν s.left) :
    normHom φ ν s = ν s.left ^ Fintype.card Q := by simp [hν]

/-- If $`\sigma : Q` generates the finite group {lean}`Q` and {lean}`s` lies over {lean}`σ`, then
{lean}`normHom φ ν s` equals {lean}`ν (s ^ orderOf σ).left`. -/
theorem normHom_eq_map_left_pow_orderOf {φ : Q →* MulAut N} (ν : N →* A) {σ : Q}
    (hσ : Subgroup.zpowers σ = ⊤) {s : N ⋊[φ] Q} (hs : s.right = σ) :
    normHom φ ν s = ν (s ^ orderOf σ).left := by
  have hgen : ∀ τ : Q, τ ∈ Subgroup.zpowers σ := fun τ ↦ hσ.symm ▸ Subgroup.mem_top τ
  rw [normHom_apply, map_left_pow ν, hs]
  simpa only [map_pow] using
    (TauCeti.prod_range_orderOf_eq_prod σ hgen (fun τ ↦ ν (φ τ s.left))).symm

/-- If $`\sigma : Q` generates the finite group {lean}`Q`, then {lean}`normHom φ ν` descends on the
coset of {lean}`σ` to the restriction of {lean}`ν` to the fixed subgroup $`N^{\sigma}`. -/
theorem descendsOnCoset_normHom {φ : Q →* MulAut N} (ν : N →* A) {σ : Q}
    (hσ : Subgroup.zpowers σ = ⊤) :
    φ.DescendsOnCoset σ (normHom φ ν) (fun γ ↦ ν γ.val) := by
  rw [descendsOnCoset_iff_forall]
  intro s γ hs hγ
  rw [normHom_eq_map_left_pow_orderOf ν hσ hs, hγ, left_inl]

/-- If $`\sigma : Q` generates the finite group {lean}`Q` and {lean}`ρ` is a twisted root function
for {lean}`σ`, then {lean}`normHom φ ν` evaluates at the root
$`\operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma)` to {lean}`ν γ`. -/
theorem normHom_inl_mul_inr_of_isTwistedRoot {φ : Q →* MulAut N} (ν : N →* A) {σ : Q}
    (hσ : Subgroup.zpowers σ = ⊤) {ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N}
    (hρ : φ.IsTwistedRoot σ ρ) (γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) :
    normHom φ ν (SemidirectProduct.inl (ρ γ) * SemidirectProduct.inr σ) = ν γ :=
  descendsOnCoset_iff_forall.mp (descendsOnCoset_normHom ν hσ) _ γ (by simp)
    (hρ.inl_mul_inr_pow_orderOf γ)

end MonoidHom
