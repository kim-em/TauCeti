/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.CatalanConstant
public import TauCeti.NumberTheory.NumberField.Cyclotomic.DedekindZeta
import TauCeti.NumberTheory.DirichletCharacter.Dyadic.Classification
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dedekind zeta function of $`\mathbb{Q}(i)`

Let $`K` be a fourth cyclotomic field over $`\mathbb{Q}`, that is, a copy of the Gaussian field
$`\mathbb{Q}(i)`. The only nonprincipal Dirichlet character modulo $`4` is $`\chi_4`, and it is
primitive, so the cyclotomic factorization of $`\zeta_K` into primitive Dirichlet $`L`-functions
reads

$`\zeta_K(s) = \zeta(s) L(s, \chi_4)` for $`\operatorname{Re} s > 1`.

At $`s = 2` this gives $`\zeta_{\mathbb{Q}(i)}(2) = \zeta(2) G`, with $`G` Catalan's constant
({name}`TauCeti.catalanConstant`). This is the value of $`\zeta_{\mathbb{Q}(i)}(2)` that enters the
covolume $`|d_F|^{3/2} \zeta_F(2) / (4\pi^2)` of the Bianchi group
$`\operatorname{PSL}_2(\mathbb{Z}[i])` in Humbert's formula, where it becomes $`G / 3`.

## Main results

* {forward}`TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_χ₄`:
  $`\zeta_K(s) = \zeta(s) L(s, \chi_4)` for $`\operatorname{Re} s > 1`.
* {forward}`TauCeti.NumberField.dedekindZeta_two_eq_riemannZeta_two_mul_catalanConstant`:
  $`\zeta_K(2) = \zeta(2) G`.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, Theorem 4.3.
-/

public section

open DirichletCharacter NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

/-- *The Dedekind zeta function of $`\mathbb{Q}(i)`.* For a fourth cyclotomic field {lean}`K` over
$`\mathbb{Q}` and $`\operatorname{Re} s > 1`, $`\zeta_K(s) = \zeta(s) L(s, \chi_4)`. -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction_χ₄ {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      riemannZeta s * LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s := by
  have hprim : IsPrimitive (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) :=
    (isPrimitive_def _).mpr conductor_χ₄_ringHomComp
  rw [dedekindZeta_eq_riemannZeta_mul_LFunction_primitiveCharacter
      (hprim.eq_one_iff.not.mpr (by decide)) (fun χ hχ ↦ (eq_one_or_eq_χ₄ χ).resolve_left hχ) hs,
    hprim.LFunction_primitiveCharacter]

/-- *$`\zeta_{\mathbb{Q}(i)}(2) = \zeta(2) G`.* For a fourth cyclotomic field {lean}`K` over
$`\mathbb{Q}`, the value of the Dedekind zeta function at $`2` is $`\zeta(2)` times Catalan's
constant $`G`. -/
theorem dedekindZeta_two_eq_riemannZeta_two_mul_catalanConstant :
    dedekindZeta K 2 = riemannZeta 2 * catalanConstant := by
  rw [dedekindZeta_eq_riemannZeta_mul_LFunction_χ₄ (by norm_num), LFunction_χ₄_two]

end TauCeti.NumberField
