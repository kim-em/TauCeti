/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.BrauerClass
public import TauCeti.Algebra.SymbolAlgebra.CentralSimple
import TauCeti.Algebra.BrauerGroup.Splitting
import TauCeti.Algebra.CrossedProduct.Cyclic
import TauCeti.Algebra.SymbolAlgebra.Split
import TauCeti.FieldTheory.Kummer.Cyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclic algebras as crossed products

Let $`L` be a commutative $`K`-algebra, and let $`s \in L` and an automorphism $`g` of $`L/K`
satisfy $`s^d = c` and $`g s = \zeta s` for some $`c, \zeta \in K`. If $`z` is a $`2`-cocycle of
$`\operatorname{Aut}_K(L)` whose crossed product $`(L, \operatorname{Aut}_K(L), z)` has $`u_g^d = b`
for some $`b \in K`, then $`s` and $`u_g` satisfy $`s^d = c`, $`u_g^d = b` and
$`u_g s = g(s) u_g = \zeta s u_g`, the relations of the symbol algebra $`(c, b)_{\zeta}`. So
$`x \mapsto s`, $`y \mapsto u_g` defines an algebra map
$`(c, b)_{\zeta} \to (L, \operatorname{Aut}_K(L), z)`
({forward}`TauCeti.SymbolAlgebra.toCrossedProduct`).

Now let $`L/K` be a field extension of degree $`d > 0`, let $`\zeta \in K` be a primitive $`d`-th
root of unity, and let $`c \ne 0`. Then $`L/K` is finite, and Galois
({name}`TauCeti.isGalois_of_apply_eq_mul`), $`b \ne 0` because $`u_g` is invertible, and since
$`(c, b)_{\zeta}` is simple and both algebras have dimension $`d^2`, the map is an isomorphism
({forward}`TauCeti.SymbolAlgebra.algEquivCrossedProduct`).

As $`g^d = 1`, the relation $`u_g^d = b` holds for $`d > 1` when $`z` has the carry values of $`b`
at $`g` ({name}`TauCeti.CrossedProduct.basis_pow_eq_algebraMap`). Since $`g` generates
$`\operatorname{Gal}(L/K)` ({name}`TauCeti.forall_mem_zpowers_of_apply_eq_mul`), the cyclic cocycle
{name}`TauCeti.TwoCocycle.cyclic` of $`b` at $`g` is such a cocycle:

$`z(g^i, g^j) = b` if $`i + j \ge d`, and $`1` otherwise, for $`0 \le i, j < d`.

Then the cyclic algebra $`(c, b)_{\zeta}` is the cyclic crossed product $`(L/K, g, b)`, and in the
Brauer group the class of $`(c, b)_{\zeta}` is the class of the crossed product of $`z`
({forward}`TauCeti.SymbolAlgebra.brauerClass_eq_crossedProductClass`); for $`d = 1` both algebras
have dimension one, so both classes are trivial. For $`K` and $`L` of type {lean}`Type`, the class
of $`z`, viewed as a 2-cocycle, in Mathlib's group cohomology is then the class
{name}`TauCeti.cyclicClass` of $`b` at $`g` ({name}`TauCeti.H2π_eq_cyclicClass`), which is how a
cyclic algebra meets Galois cohomology.

## Main definitions

* {forward}`TauCeti.SymbolAlgebra.toCrossedProduct`: the algebra map
  $`(c, b)_{\zeta} \to (L, \operatorname{Aut}_K(L), z)`, $`x \mapsto s`, $`y \mapsto u_g`.
* {forward}`TauCeti.SymbolAlgebra.algEquivCrossedProduct`: the same map as an algebra equivalence.

## Main results

* {forward}`TauCeti.SymbolAlgebra.bijective_toCrossedProduct`: the map is bijective.
* {forward}`TauCeti.SymbolAlgebra.brauerClass_eq_crossedProductClass`: the Brauer class of
  $`(c, b)_{\zeta}` is the class of the crossed product of the carry cocycle of $`b` at $`g`.

## References

* P. Gille and T. Szamuely, _Central Simple Algebras and Galois Cohomology_ (2006), §2.5 and §4.7.
* C. A. Weibel, _The K-book_, III.6.9.
-/

public section

open Module TauCeti.CrossedProduct

universe u v

namespace TauCeti.SymbolAlgebra

section CrossedProduct

variable {K : Type u} [CommSemiring K] {L : Type v} [CommRing L] [Algebra K L] {d : ℕ}
  {ζ c b : K} {s : L} {g : L ≃ₐ[K] L} {z : TwoCocycle K L}
  (hs : s ^ d = algebraMap K L c) (hgs : g s = algebraMap K L ζ * s)
  (hb : CrossedProduct.basis z g ^ d = algebraMap K (CrossedProduct z) b)

/-- *The symbol algebra $`(c, b)_{\zeta}` maps to a crossed product.* If $`s \in L` has $`s^d = c`
and $`g s = \zeta s`, and $`u_g^d = b` in the crossed product of {lean}`z`, then $`x \mapsto s`,
$`y \mapsto u_g` defines an algebra map $`(c, b)_{\zeta} \to (L, \operatorname{Aut}_K(L), z)`. -/
noncomputable def toCrossedProduct : SymbolAlgebra d ζ c b →ₐ[K] CrossedProduct z :=
  lift (inc z s) (CrossedProduct.basis z g) (by rw [← map_pow, hs, AlgHom.commutes]) hb
    (by rw [basis_mul_inc, hgs, map_mul, AlgHom.commutes, Algebra.smul_def, mul_assoc])

/-- {name}`toCrossedProduct` sends {name}`x` to {lean}`s`. -/
@[simp]
theorem toCrossedProduct_x : toCrossedProduct hs hgs hb x = inc z s := by
  rw [toCrossedProduct, lift_x]

/-- {name}`toCrossedProduct` sends {name}`y` to $`u_g`. -/
@[simp]
theorem toCrossedProduct_y : toCrossedProduct hs hgs hb y = CrossedProduct.basis z g := by
  rw [toCrossedProduct, lift_y]

end CrossedProduct

section Field

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] {d : ℕ} {ζ c b : K}
  {s : L} {g : L ≃ₐ[K] L} {z : TwoCocycle K L}
  (hs : s ^ d = algebraMap K L c) (hgs : g s = algebraMap K L ζ * s)
  (hb : CrossedProduct.basis z g ^ d = algebraMap K (CrossedProduct z) b)

/-- {name}`toCrossedProduct` is bijective when {lean}`ζ` is a primitive {lean}`d`-th root of unity,
$`c \ne 0` and $`[L : K] = d \ne 0`: then $`L/K` is Galois, $`b \ne 0` because $`u_g` is invertible,
the cyclic algebra $`(c, b)_{\zeta}` is simple, and both algebras have dimension $`d^2`. -/
theorem bijective_toCrossedProduct [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : Function.Bijective (toCrossedProduct hs hgs hb) := by
  have hs0 : s ≠ 0 := ne_zero_pow (NeZero.ne d) (hs ▸ (map_ne_zero _).2 hc)
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hL ▸ NeZero.pos d)
  have := isGalois_of_apply_eq_mul (hL ▸ hζ) hs0 hgs
  -- `u_g` is a unit, so `b = u_g ^ d` is not `0`
  have hb0 : b ≠ 0 := by
    rintro rfl
    simpa [hb] using (isUnit_basis z g).pow d
  have := isSimpleRing hζ hc hb0
  have := finite (a := c) (b := b) hζ.pow_eq_one
  exact AlgHom.bijective_of_finrank_eq _ (by
    rw [finrank_eq hζ.pow_eq_one, CrossedProduct.finrank_eq_finrank_sq, hL])

/-- *The cyclic algebra $`(c, b)_{\zeta}` is a crossed product*: for $`s \in L` with
$`s^d = c \ne 0` and $`g s = \zeta s`, where {lean}`ζ` is a primitive {lean}`d`-th root of unity and
$`0 < d = [L : K]`, and a cocycle {lean}`z` with $`u_g^d = b`, the map {name}`toCrossedProduct`,
$`x \mapsto s`, $`y \mapsto u_g`, is an algebra isomorphism. -/
noncomputable def algEquivCrossedProduct [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : SymbolAlgebra d ζ c b ≃ₐ[K] CrossedProduct z :=
  AlgEquiv.ofBijective _ (bijective_toCrossedProduct hs hgs hb hζ hc hL)

/-- The algebra homomorphism underlying {name}`algEquivCrossedProduct` is {name}`toCrossedProduct`.
-/
@[simp]
theorem algEquivCrossedProduct_toAlgHom [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) :
    (algEquivCrossedProduct hs hgs hb hζ hc hL).toAlgHom = toCrossedProduct hs hgs hb := by
  rw [algEquivCrossedProduct, AlgEquiv.toAlgHom_ofBijective]

/-- {name}`algEquivCrossedProduct` sends {name}`x` to {lean}`s`. -/
@[simp]
theorem algEquivCrossedProduct_x [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : algEquivCrossedProduct hs hgs hb hζ hc hL x = inc z s := by
  rw [algEquivCrossedProduct, AlgEquiv.ofBijective_apply, toCrossedProduct_x]

/-- {name}`algEquivCrossedProduct` sends {name}`y` to $`u_g`. -/
@[simp]
theorem algEquivCrossedProduct_y [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) :
    algEquivCrossedProduct hs hgs hb hζ hc hL y = CrossedProduct.basis z g := by
  rw [algEquivCrossedProduct, AlgEquiv.ofBijective_apply, toCrossedProduct_y]

end Field

/-- *The Brauer class of the cyclic algebra $`(c, b)_{\zeta}` is the class of the carry cocycle of
{lean}`b` at {lean}`g`*, for $`s \in L` with $`s^d = c \ne 0` and $`g s = \zeta s`, where {lean}`ζ`
is a primitive {lean}`d`-th root of unity and $`d = [L : K]`. For $`d > 1` the two algebras are
isomorphic ({name}`algEquivCrossedProduct`, with $`u_g^d = b` by
{name}`TauCeti.CrossedProduct.basis_pow_eq_algebraMap`); for $`d = 1` both algebras are
one-dimensional, so both classes are trivial. -/
theorem brauerClass_eq_crossedProductClass {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {d : ℕ} [NeZero d] {ζ c : K} {b : Kˣ} {s : L}
    {g : L ≃ₐ[K] L} {z : TwoCocycle K L} (hs : s ^ d = algebraMap K L c)
    (hgs : g s = algebraMap K L ζ * s)
    (hz : ∀ i j, i < d → j < d → z.toFun (g ^ i) (g ^ j) =
      if d ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1)
    (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0) (hL : finrank K L = d) :
    brauerClass hζ hc b.ne_zero = BrauerGroup.crossedProductClass z := by
  obtain rfl | hd := (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)).eq_or_lt
  · -- `d = 1`: both algebras are one-dimensional, so both classes are trivial
    rw [brauerClass_eq_one_of_pow_eq hζ (pow_one c) hc b.ne_zero,
      BrauerGroup.crossedProductClass_def, BrauerGroup.mk_eq_one_of_finrank_eq_one]
    exact (CrossedProduct.finrank_eq_finrank_sq z).trans (by rw [hL, one_pow])
  have hgd : g ^ d = 1 := by rw [← hL, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have := isCentral hζ hc b.ne_zero
  have := isSimpleRing hζ hc b.ne_zero
  have := finite (a := c) (b := (b : K)) hζ.pow_eq_one
  rw [brauerClass_eq_mk, BrauerGroup.crossedProductClass_def]
  exact BrauerGroup.mk_eq_mk_of_algEquiv (A := CSA.of K (SymbolAlgebra d ζ c b))
    (B := CSA.of K (CrossedProduct z))
    (algEquivCrossedProduct hs hgs (basis_pow_eq_algebraMap hz hd hgd) hζ hc hL)

end TauCeti.SymbolAlgebra
