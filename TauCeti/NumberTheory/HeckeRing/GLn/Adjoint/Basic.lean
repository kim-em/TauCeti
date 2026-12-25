/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Inv
public import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoints of spherical Hecke operators over $`\mathbb{C}`

Let $`O \colon \operatorname{ValuationSubring}(F)` (see {name}`ValuationSubring`) be a valuation
subring of a field $`F`, and let $`K = \operatorname{integralGL}(O, F, n)` (see
{name}`HeckeRing.GLn.integralGL`) be the subgroup of $`O`-integral matrices in
$`\operatorname{GL}(n, F)`. For a complex-valued function $`f` on $`\operatorname{GL}(n, F)`, its
adjoint function is $`f^*(g) = \operatorname{conj}(f(g^{-1}))` ({forward}`HeckeRing.GLn.heckeStar`).
We establish:

* {forward}`Subgroup.IsHeckeFunction.heckeStar_integralGL`: the adjoint of a Hecke function for
  $`\operatorname{integralGL}(O, F, n)` is again a Hecke function; this is the case
  $`\sigma = \operatorname{conj}` of the dual of {name}`Subgroup.IsHeckeFunction.dual_integralGL`.
* {forward}`HeckeRing.GLn.heckeStar_heckeStar`: the adjoint is an involution, $`(f^*)^* = f`.
* {forward}`HeckeRing.GLn.heckeStar_indicator_doubleCoset`: the adjoint of the indicator function of
  the double coset $`K g K` is the indicator function of $`K g^{-1} K`. This is the specialization
  to $`K = \operatorname{integralGL}(O, F, n)` of {name}`DoubleCoset.indicator_doubleCoset_star_inv`
  (in {module}`TauCeti.GroupTheory.DoubleCoset.Inv`), the same identity for a subgroup of an
  arbitrary group.
* {forward}`Subgroup.IsHeckeFunction.heckeOp_adjoint_heckeStar_integralGL`: for a representation
  $`\pi` of $`\operatorname{GL}(n, F)` over $`\mathbb{C}` and a $`\pi`-invariant sesquilinear form
  $`B` on its space, conjugate-linear in the first variable, the Hecke operator of $`f^*` is the
  adjoint of the Hecke operator of $`f` on $`K`-fixed vectors:
  $`B(\operatorname{heckeOp}_\pi(K, f, v), v') = B(v, \operatorname{heckeOp}_\pi(K, f^*, v'))`. For
  $`B` hermitian this is the adjoint formula for spherical Hecke operators on fixed vectors.

## References

* J. Tits, _Reductive groups over local fields_, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
* T. Tamagawa, _On the ζ-functions of a division algebra_, Ann. of Math. *77* (1963),
  387–405.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup HeckeRing.GLn

universe u

/-- The adjoint function $`f^*` of a complex-valued function {lean}`f` on {lean}`GL n F`:
$`f^*(g) = \operatorname{conj}(f(g^{-1}))`. -/
def HeckeRing.GLn.heckeStar {n : Type u} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (f : GL n F → ℂ) : GL n F → ℂ :=
  fun g ↦ star (f g⁻¹)

@[simp]
theorem HeckeRing.GLn.heckeStar_apply {n : Type u} [Fintype n] [DecidableEq n] {F : Type*}
    [Field F] (f : GL n F → ℂ) (g : GL n F) :
    HeckeRing.GLn.heckeStar f g = star (f g⁻¹) := by
  simp only [HeckeRing.GLn.heckeStar]

/-- The adjoint is an involution: $`(f^*)^* = f`. -/
@[simp]
theorem HeckeRing.GLn.heckeStar_heckeStar {n : Type u} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (f : GL n F → ℂ) :
    HeckeRing.GLn.heckeStar (HeckeRing.GLn.heckeStar f) = f := by
  funext g
  simp [HeckeRing.GLn.heckeStar]

section GLnValuation

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The adjoint function of a Hecke function, as a function, is the dual of
{name}`Subgroup.IsHeckeFunction.dual_integralGL` at $`\sigma = \operatorname{conj}`. -/
theorem HeckeRing.GLn.heckeStar_eq_dual {F : Type*} [Field F] (f : GL n F → ℂ) :
    HeckeRing.GLn.heckeStar f = fun g ↦ (starRingEnd ℂ) (f g⁻¹) :=
  funext fun g ↦ by simp [HeckeRing.GLn.heckeStar]

/-- The adjoint $`f^*` of a Hecke function for {lean}`(GL n F, integralGL O F n)` over $`\mathbb{C}`
is again a Hecke function. -/
theorem Subgroup.IsHeckeFunction.heckeStar_integralGL {F : Type*} [Field F]
    (O : ValuationSubring F) {f : GL n F → ℂ}
    (hf : (integralGL O F n).IsHeckeFunction f) :
    (integralGL O F n).IsHeckeFunction (HeckeRing.GLn.heckeStar f) := by
  rw [HeckeRing.GLn.heckeStar_eq_dual]
  exact hf.dual_integralGL O (starRingEnd ℂ)

/-- *Adjointness of spherical Hecke operators over $`\mathbb{C}`.* Let {lean}`O` be a valuation
subring of the field {lean}`F`, {lean}`π` a representation of {lean}`GL n F` over $`\mathbb{C}` on
{lean}`W`, and {lean}`B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ` a {lean}`π`-invariant sesquilinear form,
conjugate-linear in the first variable. For a Hecke function {lean}`f` for {lean}`integralGL O F n`
and {lean}`integralGL O F n`-fixed vectors $`v, v'`, the Hecke operator of the adjoint function
$`f^*(g) = \operatorname{conj}(f(g^{-1}))` is the adjoint of the Hecke operator of {lean}`f`:
$`B(\operatorname{heckeOp}_\pi(K, f, v), v') = B(v, \operatorname{heckeOp}_\pi(K, f^*, v'))`. -/
theorem Subgroup.IsHeckeFunction.heckeOp_adjoint_heckeStar_integralGL {W F : Type*}
    [AddCommMonoid W] [Module ℂ W] [Field F] (O : ValuationSubring F) {f : GL n F → ℂ}
    (hf : (integralGL O F n).IsHeckeFunction f)
    {π : Representation ℂ (GL n F) W}
    (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) {v v' : W}
    (hv : ∀ k ∈ integralGL O F n, π k v = v)
    (hv' : ∀ k ∈ integralGL O F n, π k v' = v')
    (hB : ∀ (g : GL n F) (x y : W), B (π g x) (π g y) = B x y) :
    B (π.heckeOp (integralGL O F n) f v) v' =
      B v (π.heckeOp (integralGL O F n) (HeckeRing.GLn.heckeStar f) v') := by
  rw [HeckeRing.GLn.heckeStar_eq_dual]
  exact hf.heckeOp_adjoint_integralGL O B hv hv' hB

/-- The adjoint of the indicator function of the double coset $`K g K`, for
$`K = \operatorname{integralGL}(O, F, n)`, is the indicator function of the double coset
$`K g^{-1} K`. -/
theorem HeckeRing.GLn.heckeStar_indicator_doubleCoset {F : Type*} [Field F]
    (O : ValuationSubring F) (g : GL n F) :
    HeckeRing.GLn.heckeStar
        ((DoubleCoset.doubleCoset g ((integralGL O F n : Subgroup (GL n F)) : Set (GL n F))
          (integralGL O F n)).indicator (1 : GL n F → ℂ)) =
      (DoubleCoset.doubleCoset g⁻¹ ((integralGL O F n : Subgroup (GL n F)) : Set (GL n F))
        (integralGL O F n)).indicator (1 : GL n F → ℂ) := by
  funext x
  rw [HeckeRing.GLn.heckeStar_apply]
  exact congrFun
    (DoubleCoset.indicator_doubleCoset_star_inv (integralGL O F n) (integralGL O F n) g) x

end GLnValuation

end
