/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.RingTheory.Nilpotent.BaseChangeAction
import TauCeti.RingTheory.Nilpotent.RootString.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Doubly-laced Chevalley commutator relations for enveloping-algebra exponentials

Let $`L` be a Lie algebra over a commutative ring $`K`, $`\rho` a ring homomorphism from $`U_K(L)`
into a $`\mathbb{Q}`-algebra $`A`, and $`M` an additive subgroup of an $`A`-module $`V` preserved by
the divided powers of the relevant root-vector images. Over any commutative ring $`R`,
{name}`TauCeti.baseChangeExp` and {name}`TauCeti.baseChangeExpHom` attach to each nilpotent
$`\rho(\iota K e)` an integral divided-power exponential and a one-parameter subgroup (a monoid
homomorphism from $`\operatorname{Multiplicative}(R)` to the group of $`R`-linear automorphisms of
$`R \otimes_{\mathbb{Z}} M`).

This file transports {name}`TauCeti.baseChangeExp_mul_baseChangeExp_of_commutator_eq_two_nsmul`,
{name}`TauCeti.commutatorElement_baseChangeExpHom_of_commutator_eq_two_nsmul`, and
{name}`TauCeti.commutatorElement_baseChangeExpHom_of_commutator_eq_two_nsmul_rev` to $`U_K(L)` with
integer structure constants absorbed into the parameters, proving Steinberg's doubly-laced
element-commutator identities in the normalization $`[g, h] = g h g^{-1} h^{-1}` for both root
orders:
* $`\{\alpha + \beta, 2\alpha + \beta\}`: $`[E_x(t), E_y(u)] = E_z(c t u) E_w(d t^2 u)` under
  $`[x, y] = c \cdot z`, $`[x, [x, y]] = (2 d) \cdot w`, and $`[x, w] = [y, z] = 0`;
* $`\{\alpha + \beta, \alpha + 2\beta\}`: $`[E_x(t), E_y(u)] = E_z(c t u) E_w(-d t u^2)` under
  $`[x, y] = c \cdot z`, $`[y, [y, x]] = (2 d) \cdot w`, and $`[y, w] = [x, z] = 0`.

No extra vanishing-bracket hypothesis on $`[y, w]` (or $`[x, w]` in the reversed order) is needed,
because $`\rho(\iota K y)` commutes with $`d \cdot \rho(\iota K w)` (respectively $`\rho(\iota K x)`
commutes with $`d \cdot \rho(\iota K w)`) in the $`\mathbb{Q}`-algebra $`A`. These identities feed
the Kostant and pinned Chevalley root-subgroup commutator relations.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.baseChangeExp_mul_baseChangeExp_of_lie_lie_eq`:
  doubly-laced exponential product relation along $`\{\alpha + \beta, 2\alpha + \beta\}`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.commutatorElement_baseChangeExpHom_of_lie_lie_eq`:
  doubly-laced commutator relation for $`\{\alpha + \beta, 2\alpha + \beta\}`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.commutatorElement_baseChangeExpHom_of_lie_lie_rev_eq`:
  doubly-laced commutator relation for $`\{\alpha + \beta, \alpha + 2\beta\}`.

## References

* R. Steinberg, _Lectures on Chevalley Groups_, Chapter 3, Lemma 15.
* R. W. Carter, _Simple Groups of Lie Type_, §4.2 and Theorem 5.2.2.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §§25--27.
-/

public section

open Multiplicative (ofAdd toAdd)
open TensorProduct
open UniversalEnvelopingAlgebra (ι)
open scoped commutatorElement

namespace TauCeti.UniversalEnvelopingAlgebra

open Associative (dividedPower)

section DividedPowerCommutator

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L] {A : Type*} [Ring A]
variable {F : Type*} [FunLike F (UniversalEnvelopingAlgebra K L) A]
  [NonUnitalRingHomClass F (UniversalEnvelopingAlgebra K L) A]
variable [Algebra ℚ A] {V : Type*} [AddCommGroup V] [Module A V]
variable {S : Type*} [SetLike S V] [AddSubgroupClass S V]

attribute [local instance high] Algebra.toModule

variable {R : Type*} [CommRing R] [Algebra ℤ R]

/-- The two-factor integral exponential product relation along
$`\{\alpha + \beta, 2\alpha + \beta\}`, with integer structure constants {lean}`c` and {lean}`d`
absorbed into the parameters. Neither input needs a nilpotent image. If either image fails to be
nilpotent, both products vanish. -/
theorem baseChangeExp_mul_baseChangeExp_of_lie_lie_eq (ρ : F) (M : S) {x y z w : L} {c d : ℤ}
    (hxy : ⁅x, y⁆ = c • z) (hxxy : ⁅x, ⁅x, y⁆⁆ = (2 * d) • w) (hxw : ⁅x, w⁆ = 0)
    (hyz : ⁅y, z⁆ = 0)
    (hz : IsNilpotent (ρ (ι K z))) (hw : IsNilpotent (ρ (ι K w)))
    (hMx : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K x)) • v ∈ M)
    (hMy : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K y)) • v ∈ M)
    (hMz : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K z)) • v ∈ M)
    (hMw : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K w)) • v ∈ M)
    (t u : R) :
    baseChangeExp (ρ (ι K x)) M hMx t * baseChangeExp (ρ (ι K y)) M hMy u =
      baseChangeExp (ρ (ι K y)) M hMy u *
        baseChangeExp (ρ (ι K z)) M hMz ((c : R) * (t * u)) *
        baseChangeExp (ρ (ι K w)) M hMw ((d : R) * (t ^ 2 * u)) *
        baseChangeExp (ρ (ι K x)) M hMx t := by
  have hxz : c • ⁅x, z⁆ = ((2 : ℕ) * d) • w := by
    simpa only [Nat.cast_ofNat, ← lie_zsmul, ← hxy] using hxxy
  have hMcz := fun n => Associative.dividedPower_zsmul_smul_mem c _ M (hMz n)
  have hMdw := fun n => Associative.dividedPower_zsmul_smul_mem d _ M (hMw n)
  rw [← baseChangeExp_zsmul c M hMz (fun _ => hz), ← baseChangeExp_zsmul d M hMw (fun _ => hw)]
  exact baseChangeExp_mul_baseChangeExp_of_commutator_eq_two_nsmul M
    (mul_eq_mul_add_zsmul_of_lie_eq ρ hxy) (mul_zsmul_eq_add_nsmul_of_zsmul_lie_eq ρ hxz)
    ((commute_of_lie_eq_zero ρ hxw).smul_right d) ((commute_of_lie_eq_zero ρ hyz).smul_right c)
    hMx hMy hMcz hMdw t u

/-- *Steinberg's Chevalley commutator relation for the chain $`\alpha + \beta, 2\alpha + \beta`.* If
{lean}`⁅x, y⁆ = c • z` and {lean}`⁅x, ⁅x, y⁆⁆ = (2 * d) • w` with $`[x, w] = [y, z] = 0`, then
$`[E_x(t), E_y(u)] = E_z(c t u) E_w(d t^2 u)`. -/
theorem commutatorElement_baseChangeExpHom_of_lie_lie_eq (ρ : F) (M : S) {x y z w : L} {c d : ℤ}
    (hxy : ⁅x, y⁆ = c • z) (hxxy : ⁅x, ⁅x, y⁆⁆ = (2 * d) • w) (hxw : ⁅x, w⁆ = 0) (hyz : ⁅y, z⁆ = 0)
    (hMx : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K x)) • v ∈ M)
    (hMy : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K y)) • v ∈ M)
    (hMz : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K z)) • v ∈ M)
    (hMw : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K w)) • v ∈ M)
    (hx : IsNilpotent (ρ (ι K x))) (hy : IsNilpotent (ρ (ι K y)))
    (hz : IsNilpotent (ρ (ι K z))) (hw : IsNilpotent (ρ (ι K w))) (t u : Multiplicative R) :
    ⁅baseChangeExpHom (ρ (ι K x)) M hMx hx t, baseChangeExpHom (ρ (ι K y)) M hMy hy u⁆ =
      baseChangeExpHom (ρ (ι K z)) M hMz hz (ofAdd ((c : R) * (toAdd t * toAdd u))) *
        baseChangeExpHom (ρ (ι K w)) M hMw hw (ofAdd ((d : R) * (toAdd t ^ 2 * toAdd u))) := by
  have hxz : c • ⁅x, z⁆ = ((2 : ℕ) * d) • w := by
    simpa only [Nat.cast_ofNat, ← lie_zsmul, ← hxy] using hxxy
  have hMcz := fun n => Associative.dividedPower_zsmul_smul_mem c _ M (hMz n)
  have hMdw := fun n => Associative.dividedPower_zsmul_smul_mem d _ M (hMw n)
  simpa only [baseChangeExpHom_zsmul c M hMz hMcz hz, baseChangeExpHom_zsmul d M hMw hMdw hw,
    toAdd_ofAdd] using
    commutatorElement_baseChangeExpHom_of_commutator_eq_two_nsmul M
      (mul_eq_mul_add_zsmul_of_lie_eq ρ hxy) (mul_zsmul_eq_add_nsmul_of_zsmul_lie_eq ρ hxz)
      ((commute_of_lie_eq_zero ρ hxw).smul_right d) ((commute_of_lie_eq_zero ρ hyz).smul_right c)
      hx hy hMx hMy hMcz hMdw t u

/-- *Steinberg's Chevalley commutator relation for the reversed chain
$`\alpha + \beta, \alpha + 2\beta`.* If {lean}`⁅x, y⁆ = c • z` and {lean}`⁅y, ⁅y, x⁆⁆ = (2 * d) • w`
with $`[y, w] = [x, z] = 0`, then $`[E_x(t), E_y(u)] = E_z(c t u) E_w(-d t u^2)`. -/
theorem commutatorElement_baseChangeExpHom_of_lie_lie_rev_eq (ρ : F) (M : S) {x y z w : L}
    {c d : ℤ} (hxy : ⁅x, y⁆ = c • z) (hyyx : ⁅y, ⁅y, x⁆⁆ = (2 * d) • w) (hyw : ⁅y, w⁆ = 0)
    (hxz : ⁅x, z⁆ = 0) (hMx : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K x)) • v ∈ M)
    (hMy : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K y)) • v ∈ M)
    (hMz : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K z)) • v ∈ M)
    (hMw : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι K w)) • v ∈ M)
    (hx : IsNilpotent (ρ (ι K x))) (hy : IsNilpotent (ρ (ι K y)))
    (hz : IsNilpotent (ρ (ι K z))) (hw : IsNilpotent (ρ (ι K w))) (t u : Multiplicative R) :
    ⁅baseChangeExpHom (ρ (ι K x)) M hMx hx t, baseChangeExpHom (ρ (ι K y)) M hMy hy u⁆ =
      baseChangeExpHom (ρ (ι K z)) M hMz hz (ofAdd ((c : R) * (toAdd t * toAdd u))) *
        baseChangeExpHom (ρ (ι K w)) M hMw hw (ofAdd ((-d : R) * (toAdd t * toAdd u ^ 2))) := by
  have hzy : (c * 1) • ⁅z, y⁆ = ((2 : ℕ) * d) • w := by
    rw [mul_one, ← lie_skew z y, smul_neg, ← lie_zsmul, ← hxy, ← lie_neg, lie_skew y x]
    simpa only [Nat.cast_ofNat] using hyyx
  have hzy' : (c • ρ (ι K z)) * ρ (ι K y) = ρ (ι K y) * (c • ρ (ι K z)) + 2 • (d • ρ (ι K w)) := by
    simpa only [one_zsmul] using zsmul_mul_zsmul_eq_add_nsmul_of_zsmul_lie_eq ρ hzy
  have hMcz := fun n => Associative.dividedPower_zsmul_smul_mem c _ M (hMz n)
  have hMdw := fun n => Associative.dividedPower_zsmul_smul_mem d _ M (hMw n)
  simpa only [baseChangeExpHom_zsmul c M hMz hMcz hz, baseChangeExpHom_zsmul d M hMw hMdw hw,
    toAdd_ofAdd, mul_neg, neg_mul] using
    commutatorElement_baseChangeExpHom_of_commutator_eq_two_nsmul_rev M
      (mul_eq_mul_add_zsmul_of_lie_eq ρ hxy) hzy'
      ((commute_of_lie_eq_zero ρ hyw).smul_right d) ((commute_of_lie_eq_zero ρ hxz).smul_right c)
      hx hy hMx hMy hMcz hMdw t u

end DividedPowerCommutator

end TauCeti.UniversalEnvelopingAlgebra
