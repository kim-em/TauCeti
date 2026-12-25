/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.CatalanConstant
public import TauCeti.NumberTheory.NumberField.Cyclotomic.DedekindZeta
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dedekind zeta function of $`\mathbb{Q}(\sqrt{-}3)`

Let $`K` be a third cyclotomic field over $`\mathbb{Q}`, that is, a copy of the Eisenstein field
$`\mathbb{Q}(\omega) = \mathbb{Q}(\sqrt{-}3)`. The only nonprincipal Dirichlet character modulo $`3`
is the Legendre symbol $`(\cdot / 3)`, the quadratic character $`\chi_{-3}` of
$`\mathbb{Q}(\sqrt{-}3)`, and it is primitive since $`3` is prime. So the cyclotomic factorization
of $`\zeta_K` into primitive Dirichlet $`L`-functions reads

$`\zeta_K(s) = \zeta(s) L(s, \chi_{-3})` for $`\operatorname{Re} s > 1`.

At $`s = 2` this gives $`\zeta_{\mathbb{Q}(\sqrt{-}3)}(2) = \zeta(2) L(2, \chi_{-3})`, with
$`L(2, \chi_{-3})` the constant {name}`TauCeti.lchi3`. This is the value of
$`\zeta_{\mathbb{Q}(\sqrt{-}3)}(2)` that enters the covolume $`|d_F|^{3/2} \zeta_F(2) / (4\pi^2)` of
the Bianchi group $`\operatorname{PSL}_2(\mathbb{Z}[\omega])` in Humbert's formula, where it becomes
$`\sqrt{3} L(2, \chi_{-3}) / 8`.

## Main results

* {forward}`TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_quadraticChar_zmod_three`:
  $`\zeta_K(s) = \zeta(s) L(s, \chi_{-3})` for $`\operatorname{Re} s > 1`.
* {forward}`TauCeti.NumberField.dedekindZeta_two_eq_riemannZeta_two_mul_lchi3`:
  $`\zeta_K(2) = \zeta(2) L(2, \chi_{-3})`.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, Theorem 4.3.
-/

public section

open DirichletCharacter NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]

/-- *The Dedekind zeta function of $`\mathbb{Q}(\sqrt{-}3)`.* For a third cyclotomic field {lean}`K`
over $`\mathbb{Q}` and $`\operatorname{Re} s > 1`, $`\zeta_K(s) = \zeta(s) L(s, \chi_{-3})`, where
$`\chi_{-3}` is the Legendre symbol $`(\cdot / 3)`. -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction_quadraticChar_zmod_three {s : ℂ}
    (hs : 1 < s.re) :
    dedekindZeta K s =
      riemannZeta s * LFunction ((quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)) s := by
  have hne : (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    quadraticChar_ringHomComp_ne_one (by rw [ZMod.ringChar_zmod_n]; decide) (by simp)
  rw [dedekindZeta_eq_riemannZeta_mul_LFunction_primitiveCharacter hne
      (fun χ hχ ↦ (eq_one_or_eq_quadraticChar_zmod_three χ).resolve_left hχ) hs,
    (isPrimitive_of_ne_one_of_prime Nat.prime_three hne).LFunction_primitiveCharacter]

/-- *$`\zeta_{\mathbb{Q}(\sqrt{-}3)}(2) = \zeta(2) L(2, \chi_{-3})`.* For a third cyclotomic field
{lean}`K` over $`\mathbb{Q}`, the value of the Dedekind zeta function at $`2` is $`\zeta(2)` times
$`L(2, \chi_{-3})` ({name}`TauCeti.lchi3`). -/
theorem dedekindZeta_two_eq_riemannZeta_two_mul_lchi3 :
    dedekindZeta K 2 = riemannZeta 2 * lchi3 := by
  rw [dedekindZeta_eq_riemannZeta_mul_LFunction_quadraticChar_zmod_three (by norm_num),
    LFunction_quadraticChar_zmod_three_two]

end TauCeti.NumberField
