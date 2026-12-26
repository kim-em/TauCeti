/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coset.Basic
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
public import TauCeti.RepresentationTheory.FreeOfBasis
public import TauCeti.RepresentationTheory.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# The regular representation restricted along a homomorphism

Let a monoid homomorphism $`p` from $`M` to $`N` be a homomorphism of monoids and $`T : I \to N` a
transversal of the image of $`p`, in the sense that every element of $`N` is uniquely
$`p(m) \cdot T(i)`. Restricting the left regular representation of $`N` on $`k[N]` along $`p` gives
a representation of $`M` that is free on $`I`: $`N` is the disjoint union of the sets
$`p(M)\, T(i)`, on each of which $`M` acts simply transitively by left multiplication through $`p`
({forward}`Representation.freeEquivLeftRegularCompOfBijective`). The generator $`i` corresponds to
the monomial at $`T(i)` ({forward}`Representation.freeEquivLeftRegularCompOfBijective_single`).
Consequently an $`M`-equivariant linear map out of $`k[N]` is the same as a family of vectors
indexed by $`I`, its values at the monomials $`T(i)`
({forward}`Representation.leftRegularCompMapEquivOfBijective`):
$`\operatorname{Hom}_{k[M]}(k[N], V) \simeq (I \to V)`.

Two transversals are used:

* *Cosets.* For an injective homomorphism of groups $`p`, the inverses $`\operatorname{out}(q)^{-1}`
  of the chosen representatives of the cosets $`q` of $`N ⧸ \operatorname{range}(p)`
  ({name}`MonoidHom.bijective_mul_out_inv`), so the left regular representation over $`k` of $`N`
  restricted along $`p` is the free representation of $`M` on $`N ⧸ \operatorname{range}(p)`
  ({forward}`Representation.freeEquivLeftRegularComp`). This is the representation-theoretic form of
  {name (scope := "TauCeti.Algebra.MonoidAlgebra.CosetBasis")}`TauCeti.MonoidAlgebra.basisCosets`.
* *Powers.* For $`M \cong \mathbb{Z} \cong N` and $`p` multiplying the integers by $`d \ne 0`, the
  powers $`t^i`, $`0 \le i < |d|`, of the generator $`t` of $`N`
  ({name}`MonoidHom.bijective_mul_symm_ofAdd`): every integer is uniquely $`d k + i`. So
  $`k[t, t^{-1}]` over itself through $`t \mapsto t^d` is free with basis
  $`1, t, \ldots, t^{|d| - 1}` ({forward}`Representation.freeEquivLeftRegularCompOfZPowers`).

## Main definitions

* {forward}`Representation.freeEquivLeftRegularCompOfBijective`: the regular representation of $`N`
  restricted along a monoid homomorphism $`p` from $`M` to $`N` is free on any transversal of the
  image of $`p`.
* {forward}`Representation.leftRegularCompMapEquivOfBijective`: an equivariant map out of the
  restricted regular representation is the family of its values on a transversal.
* {forward}`Representation.freeEquivLeftRegularComp`: the regular representation of $`N` restricted
  along an injective a monoid homomorphism $`p` from $`M` to $`N` is the free representation of $`M`
  on the cosets of $`\operatorname{range}(p)`.
* {forward}`Representation.freeEquivLeftRegularCompOfZPowers`: the regular representation of
  $`\mathbb{Z}` restricted along multiplication by $`d \ne 0` is free on {name}`Fin` $`|d|`.
-/

public section

noncomputable section

open MonoidAlgebra

namespace Representation

variable (k : Type*) {M N I : Type*} [CommSemiring k]

section Monoid

variable [Monoid M] [Monoid N]

/-- *The regular representation restricted along a homomorphism is free on a transversal of its
image.* For {lean}`p : M →* N` and $`T : I \to N` such that every element of {lean}`N` is uniquely
$`p(m) \cdot T(i)`, the left regular representation of {lean}`N` restricted to {lean}`M` along
{lean}`p` is the free representation of {lean}`M` on {lean}`I`. The generator
$`\operatorname{single}(i, \operatorname{single}(m, r))` corresponds to the monomial
$`\operatorname{single}(p(m) \cdot T(i), r)`
({forward}`Representation.freeEquivLeftRegularCompOfBijective_single`). -/
def freeEquivLeftRegularCompOfBijective (p : M →* N) (T : I → N)
    (hT : Function.Bijective fun im : Σ _ : I, M ↦ p im.2 * T im.1) :
    (free k M I).Equiv ((leftRegular k N).comp p) :=
  freeEquivOfBasis ((leftRegular k N).comp p) (MonoidAlgebra.basis N k) (.ofBijective _ hT)
    fun g h i ↦ by simp [mul_assoc]

/-- The generator {lean}`single i (single m r)` of the free representation corresponds to the
monomial {lean}`single (p m * T i) r`. -/
@[simp]
theorem freeEquivLeftRegularCompOfBijective_single (p : M →* N) (T : I → N)
    (hT : Function.Bijective fun im : Σ _ : I, M ↦ p im.2 * T im.1) (i : I) (m : M) (r : k) :
    freeEquivLeftRegularCompOfBijective k p T hT (Finsupp.single i (single m r)) =
      single (p m * T i) r := by
  rw [freeEquivLeftRegularCompOfBijective, freeEquivOfBasis_single, Equiv.ofBijective_apply,
    basis_apply, smul_single, smul_eq_mul, mul_one]

/-- *$`k[t, t^{-1}]` over itself through $`t \mapsto t^d` is free with basis
$`1, t, \ldots, t^{|d| - 1}`*: for {lean}`ψ : M →* N` multiplying the integers by $`d \ne 0` under
$`M \cong \mathbb{Z} \cong N`, the regular representation of {lean}`N` restricted along {lean}`ψ` is
the free representation of {lean}`M` on {lean}`Fin d.natAbs`, the generator $`i` corresponding to
the monomial at $`t^i`, for $`t` the element of {lean}`N` corresponding to $`1`
({forward}`Representation.freeEquivLeftRegularCompOfZPowers_single`). -/
def freeEquivLeftRegularCompOfZPowers (ψ : M →* N) (WM : M ≃* Multiplicative ℤ)
    (WN : N ≃* Multiplicative ℤ) {d : ℤ} (hd : d ≠ 0)
    (hψ : ∀ g, (WN (ψ g)).toAdd = d * (WM g).toAdd) :
    (free k M (Fin d.natAbs)).Equiv ((leftRegular k N).comp ψ) :=
  freeEquivLeftRegularCompOfBijective k ψ (fun i ↦ WN.symm (.ofAdd (i : ℤ)))
    (ψ.bijective_mul_symm_ofAdd WM WN hd hψ)

/-- The generator {lean}`single i (single m r)` of the free representation on {lean}`Fin d.natAbs`
corresponds to the monomial $`\operatorname{single}(\psi(m) \cdot t^i, r)`, for $`t` the element of
{lean}`N` corresponding to $`1`. -/
@[simp]
theorem freeEquivLeftRegularCompOfZPowers_single (ψ : M →* N) (WM : M ≃* Multiplicative ℤ)
    (WN : N ≃* Multiplicative ℤ) {d : ℤ} (hd : d ≠ 0)
    (hψ : ∀ g, (WN (ψ g)).toAdd = d * (WM g).toAdd) (i : Fin d.natAbs) (m : M) (r : k) :
    freeEquivLeftRegularCompOfZPowers k ψ WM WN hd hψ (Finsupp.single i (single m r)) =
      single (ψ m * WN.symm (.ofAdd (i : ℤ))) r :=
  freeEquivLeftRegularCompOfBijective_single k ψ _ _ i m r

section Hom

variable {V : Type*} [AddCommMonoid V] [Module k V] (σ : Representation k M V)

/-- *Equivariant maps out of the restricted regular representation are families on a transversal.*
For {lean}`p : M →* N` and $`T : I \to N` such that every element of {lean}`N` is uniquely
$`p(m) \cdot T(i)`, an {lean}`M`-equivariant linear map $`F : k[N] \to V` is determined by its
values $`F([T(i)])`, and these values are arbitrary: $`F \mapsto (F [T i])_i` is a linear
equivalence $`\operatorname{Hom}_{k[M]}(k[N], V) \simeq (I \to V)`
({forward}`Representation.leftRegularCompMapEquivOfBijective_apply`). The inverse sends $`v` to the
map with $`[p(m) \cdot T(i)] \mapsto \sigma(m)(v(i))`
({forward}`Representation.leftRegularCompMapEquivOfBijective_symm_single`). It is the free
description {name}`Representation.freeEquivLeftRegularCompOfBijective` followed by the universal
property of the free representation, {name}`Representation.freeLiftLEquiv`. -/
def leftRegularCompMapEquivOfBijective (p : M →* N) (T : I → N)
    (hT : Function.Bijective fun im : Σ _ : I, M ↦ p im.2 * T im.1) :
    IntertwiningMap ((leftRegular k N).comp p) σ ≃ₗ[k] (I → V) :=
  (freeEquivLeftRegularCompOfBijective k p T hT).symm.intertwiningMapCongr (.refl σ) ≪≫ₗ
    freeLiftLEquiv σ I

@[simp]
theorem leftRegularCompMapEquivOfBijective_apply (p : M →* N) (T : I → N)
    (hT : Function.Bijective fun im : Σ _ : I, M ↦ p im.2 * T im.1)
    (F : IntertwiningMap ((leftRegular k N).comp p) σ) (i : I) :
    leftRegularCompMapEquivOfBijective k σ p T hT F i = F (single (T i) 1) := by
  have h := freeEquivLeftRegularCompOfBijective_single k p T hT i 1 (1 : k)
  rw [map_one, one_mul] at h
  simp only [leftRegularCompMapEquivOfBijective, LinearEquiv.trans_apply, freeLiftLEquiv_apply,
    Equiv.intertwiningMapCongr_apply, Representation.Equiv.refl_apply]
  exact congrArg F h

/-- The equivariant map with values {lean}`v` at the monomials {lean}`T i` sends {lean}`[p m * T i]`
to {lean}`σ m (v i)`. -/
@[simp]
theorem leftRegularCompMapEquivOfBijective_symm_single (p : M →* N) (T : I → N)
    (hT : Function.Bijective fun im : Σ _ : I, M ↦ p im.2 * T im.1) (v : I → V) (i : I) (m : M)
    (r : k) :
    (leftRegularCompMapEquivOfBijective k σ p T hT).symm v (single (p m * T i) r) =
      r • σ m (v i) := by
  have h := (freeEquivLeftRegularCompOfBijective k p T hT).symm_apply_apply
    (Finsupp.single i (single m r))
  rw [freeEquivLeftRegularCompOfBijective_single] at h
  simp [leftRegularCompMapEquivOfBijective, h]

end Hom

end Monoid

variable [Group M] [Group N]

/-- *The regular representation restricted along an injective homomorphism is free on the cosets.*
For an injective {lean}`p : M →* N`, the left regular representation of {lean}`N` restricted to
{lean}`M` along {lean}`p` is the free representation of {lean}`M` on {lean}`N ⧸ p.range`, for the
transversal of the inverses {lean}`fun q : N ⧸ p.range => q.out⁻¹` of the chosen representatives.
The generator $`\operatorname{single}(q, \operatorname{single}(m, r))` corresponds to the monomial
$`\operatorname{single}(p(m) \cdot \operatorname{out}(q)^{-1}, r)`
({forward}`Representation.freeEquivLeftRegularComp_single`). -/
def freeEquivLeftRegularComp (p : M →* N) (hp : Function.Injective p) :
    (free k M (N ⧸ p.range)).Equiv ((leftRegular k N).comp p) :=
  freeEquivLeftRegularCompOfBijective k p (fun q ↦ q.out⁻¹) (p.bijective_mul_out_inv hp)

/-- The generator {lean}`single q (single m r)` of the free representation on the cosets corresponds
to the monomial {lean}`single (p m * q.out⁻¹) r`. -/
@[simp]
theorem freeEquivLeftRegularComp_single (p : M →* N) (hp : Function.Injective p)
    (q : N ⧸ p.range) (m : M) (r : k) :
    freeEquivLeftRegularComp k p hp (Finsupp.single q (single m r)) = single (p m * q.out⁻¹) r :=
  freeEquivLeftRegularCompOfBijective_single k p _ _ q m r

end Representation
