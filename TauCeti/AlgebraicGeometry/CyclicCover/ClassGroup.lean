/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.CyclicCover.CoordinateRing
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Group.End
import TauCeti.NumberTheory.ClassGroup.Equiv
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The relation $`1 + \zeta + \cdots + \zeta^{n - 1} = 0` on the class group of a cyclic cover

Let $`K` be a field containing a primitive $`n`-th root of unity $`\zeta`, let $`f \in K[x]` be
nonzero, and suppose the affine ring $`R = K[x][y] / (y^n - f(x))` of the cyclic cover $`y^n = f(x)`
is a Dedekind domain. The automorphism $`\sigma : y \mapsto \zeta y` of $`R` over $`K[x]` acts on
the ideal class group $`\operatorname{Cl}(R)`, and this action satisfies
$`1 + \sigma + \cdots + \sigma^{n - 1} = 0`: the sum of the conjugates of an ideal class is the
class of an ideal extended from the principal ideal domain $`K[x]`.

When $`n = p` is an odd prime not dividing $`\deg f`, $`f` is separable and $`K` has characteristic
zero, $`\operatorname{Cl}(R)` is the group of rational points of the Jacobian of the smooth
projective curve $`y^p = f(x)`, and $`\sigma` corresponds to the automorphism
$`(x, y) \mapsto (x, \zeta^{-1} y)` of the curve. The relation says that $`\zeta` satisfies
$`1 + t + \cdots + t^{p - 1}` on the Jacobian, which is what makes the Jacobian a module over
$`\mathbb{Z}[\zeta]` and $`1 - \zeta` an endomorphism with $`(1 - \zeta)^{p - 1}` equal to $`p`
times a unit (Schaefer).

The automorphism $`\sigma` exists: it is {name}`TauCeti.standardTameCoverAut` at $`f`, applied to
$`\zeta`, viewed as a root of unity of $`K[x]`.

## Main results

* {forward}`TauCeti.CyclicCover.sum_pow_classGroupMulEquiv_eq_zero`: in the endomorphisms of
  $`\operatorname{Cl}(R)`, written additively, {forward_lean}`∑ i < n, σ ^ i = 0`.

## References

* E. F. Schaefer, _Computing a Selmer group of a Jacobian using functions on the curve_,
  Math. Ann. 310 (1998), 447–471, Section 3.
-/

public section

open Polynomial

namespace TauCeti

namespace CyclicCover

variable {K : Type*} [Field K] {n : ℕ} {f : K[X]}

/-- *$`1 + \sigma + \cdots + \sigma^{n - 1} = 0` on the class group of the cyclic cover
$`y^n = f(x)`.* If {lean}`ζ` is a primitive {lean}`n`-th root of unity in {lean}`K`, $`f \ne 0`, the
affine ring $`R` of $`y^n = f(x)` is a Dedekind domain and {lean}`σ` is the automorphism
$`y \mapsto \zeta y` of $`R` over $`K[x]`, then the endomorphism $`\sum_{i < n} \sigma^i` of the
additively written class group of $`R` vanishes. -/
theorem sum_pow_classGroupMulEquiv_eq_zero [NeZero n] [IsDedekindDomain (CoordinateRing K n f)]
    (hf : f ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (σ : CoordinateRing K n f ≃ₐ[K[X]] CoordinateRing K n f)
    (hσ : σ (AdjoinRoot.root _) = algebraMap K _ ζ * AdjoinRoot.root _) :
    ∑ i ∈ Finset.range n,
      (ClassGroup.mulEquiv σ.toRingEquiv).toAdditive.toIntLinearEquiv.toLinearMap ^ i = 0 := by
  ext c
  obtain ⟨c, rfl⟩ := Additive.ofMul.surjective c
  have hσ' : σ (AdjoinRoot.root _) = algebraMap K[X] _ (C ζ) * AdjoinRoot.root _ := by
    rw [hσ, IsScalarTower.algebraMap_apply K K[X] (CoordinateRing K n f), algebraMap_eq]
  -- the `i`-th power of the additive endomorphism induced by `σ` acts as `σ ^ i` on classes
  have hpow (i : ℕ) :
      ((ClassGroup.mulEquiv σ.toRingEquiv).toAdditive.toIntLinearEquiv.toLinearMap ^ i)
        (Additive.ofMul c) = Additive.ofMul (ClassGroup.mulEquiv (σ ^ i).toRingEquiv c) := by
    -- both powers are iterates, and `Additive.ofMul` semiconjugates `σ` to its additive form
    rw [AlgEquiv.toRingEquiv_pow, ClassGroup.mulEquiv_pow, pow_apply_eq_iterate,
      pow_apply_eq_iterate]
    exact (Function.Semiconj.iterate_right (f := Additive.ofMul) (fun _ ↦ by simp) i c).symm
  rw [LinearMap.sum_apply]
  simp only [hpow]
  rw [← ofMul_prod, prod_classGroupMulEquiv_standardTameCover_eq_one
    (hζ.map_of_injective C_injective) hf hσ']
  simp

end CyclicCover

end TauCeti
