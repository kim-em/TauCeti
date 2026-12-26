/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import TauCeti.RepresentationTheory.Induction.TwistedRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# Shintani descent commutes with induction

Let a group $`Q` act on a finite group $`N` through a monoid homomorphism $`\varphi` from $`Q` to
$`\operatorname{MulAut}(N)`, let $`\sigma : Q`, and let $`\rho` be a twisted root function for
$`\sigma` ({name}`MonoidHom.IsTwistedRoot`), so that the roots
$`\operatorname{inl}(\rho(\gamma)) \cdot \operatorname{inr}(\sigma)` of the points $`\gamma` fixed
by $`\varphi \sigma` parametrize the coset of $`\sigma` in $`N \rtimes[\varphi] Q` up to conjugation
by $`N`. A function on $`N \rtimes[\varphi] Q` descends to a function on the fixed points
$`N^{\sigma}` when its value at every $`g` over $`\sigma` is the value at $`\gamma` with
$`g^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\gamma)`
({name}`MonoidHom.DescendsOnCoset`).

Let $`B` be a subgroup of $`N` stable under the action of $`Q` that contains the root $`\rho \gamma`
of each of its fixed points $`\gamma`, and let $`P = B \rtimes Q` be the finite-index subgroup of
$`N \rtimes[\varphi] Q` consisting of the elements $`g` with left component in $`B`. This file
proves that descent commutes with induction: if a class function $`\Psi` on $`P` descends over the
coset of $`\sigma` to $`X` on the fixed points $`B^{\sigma} = B \cap N^{\sigma}`, then the class
function induced from $`\Psi` on $`N \rtimes[\varphi] Q` descends to the class function induced from
$`X` on $`N^{\sigma}`.

In Shintani descent $`N = \operatorname{GL}_n(k')`, $`Q = \operatorname{Gal}(k'/k)` for finite
fields $`k \subseteq k'`, $`N^{\sigma} = \operatorname{GL}_n(k_0)` for the fixed field $`k_0` of
$`\sigma`, and $`B` is a group of block upper triangular matrices, whose roots are block upper
triangular as they are polynomials in the matrix; the theorem says that parabolic induction commutes
with descent.

## Main results

* {forward}`MonoidHom.IsTwistedRoot.descendsOnCoset_indClassFun`: induction from $`P` to
  $`N \rtimes[\varphi] Q` and from $`B^{\sigma}` to $`N^{\sigma}` commutes with descent over the
  coset of $`\sigma`.

## Implementation notes

The theorem is {name}`MonoidHom.IsTwistedRoot.indClassFun_eq` (in
{module}`TauCeti.RepresentationTheory.Induction.TwistedRoot`), which compares the two coset sums
directly over any additive commutative monoid, applied at every element over $`\sigma`; the
hypothesis that $`\Psi` descends to $`X` supplies its value at the chosen roots.

## References

* T. Shintani, _Two remarks on irreducible characters of finite general linear groups_,
  J. Math. Soc. Japan 28 (1976), 396–414.
* The statement follows the source's lemma on inducing a function that descends on a coset, its
  lemma composing coset descent with a root choice and its lemma on descent of parabolically induced
  class functions in [src/Lib/LocalGL/Shintani/CosetRootChoice.lean][CosetRootChoice] and
  [src/Lib/LocalGL/Shintani/CosetDescent.lean][CosetDescent] of https://github.com/lsernau/grh-lean
  at commit 72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC);
  the theorem it is proved from, {name}`MonoidHom.IsTwistedRoot.indClassFun_eq`, is adapted from the
  first of them.

[CosetRootChoice]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetRootChoice.lean
[CosetDescent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/CosetDescent.lean
-/

public section

namespace MonoidHom.IsTwistedRoot

variable {N Q : Type*} [Group N] [Group Q] {φ : Q →* MulAut N} {σ : Q}
  {ρ : TauCeti.fixedSubgroup (φ σ).toMonoidHom → N} {k : Type*} [AddCommMonoid k]
  {B : Subgroup N} {P : Subgroup (N ⋊[φ] Q)} {Ψ : P → k}
  {X : B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom) → k}

/-- *Shintani descent commutes with induction.* Let {lean}`N` be finite, {lean}`ρ` a twisted root
function for {lean}`σ`, {lean}`B` a subgroup of {lean}`N` that contains {lean}`ρ γ` for every fixed
point $`\gamma \in B`, and {lean}`P` a finite-index subgroup of $`N \rtimes[\varphi] Q` whose
elements are the {lean}`g` with {lean}`g.left ∈ B` (so $`P = B \rtimes Q`). Let {lean}`Ψ` be a class
function on {lean}`P` that descends over the coset of {lean}`σ` to {lean}`X` on
$`B \cap N^{\sigma}`: $`\Psi g = X \gamma` whenever {lean}`g` lies over {lean}`σ` and
$`g^{\operatorname{orderOf}(\sigma)} = \operatorname{inl}(\gamma)`. Then the class function induced
from {lean}`Ψ` on $`N \rtimes[\varphi] Q` descends over the coset of {lean}`σ` to the class function
induced from {lean}`X` on $`N^{\sigma}`.
-/
theorem descendsOnCoset_indClassFun [Finite N] [P.FiniteIndex]
    (h : φ.IsTwistedRoot σ ρ)
    (hρ : ∀ γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom, (γ : N) ∈ B → ρ γ ∈ B)
    (hP : ∀ g, g ∈ P ↔ g.left ∈ B) (hΨ : ∀ y c : P, Ψ (c * y * c⁻¹) = Ψ y)
    (hX : ∀ (g : P) (γ : B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)),
      (g : N ⋊[φ] Q).right = σ →
        (g : N ⋊[φ] Q) ^ orderOf σ =
          SemidirectProduct.inl ((γ : TauCeti.fixedSubgroup (φ σ).toMonoidHom) : N) →
          Ψ g = X γ) :
    φ.DescendsOnCoset σ (P.indClassFun Ψ)
      ((B.subgroupOf (TauCeti.fixedSubgroup (φ σ).toMonoidHom)).indClassFun X) :=
  MonoidHom.descendsOnCoset_iff_forall.2 fun _ _ hs hpow ↦ h.indClassFun_eq hP hρ hΨ
    (fun δ ↦ hX _ δ (by simp) (h.inl_mul_inr_pow_orderOf _)) hs hpow

end MonoidHom.IsTwistedRoot
