/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassGroup.Equiv
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
public import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic conjugation acts on the class group by inversion

For a quadratic number field $`K = \mathbb{Q}(\sqrt{d})`,
{name}`NumberField.ringOfIntegersQuadraticConj` is the ring automorphism
$`\sigma : \mathcal{O} K \simeq_{+*} \mathcal{O} K` restricting field conjugation. This file records
that its induced action on the class group $`\operatorname{Cl}(\mathcal{O} K)` is an involution,
sharpens that to *inversion* (the genus-theoretic mechanism $`I \cdot \sigma I` principal), and
concludes that $`\sigma` therefore acts trivially on the maximal elementary-2 quotient
$`\operatorname{Cl}(\mathcal{O} K)/\operatorname{Cl}(\mathcal{O} K)^2`.

The reduction has two moves. First the general *bridge* {name}`ClassGroup.mulEquiv_mk0` (in
{module}`Mathlib.RingTheory.ClassGroup.ExtendedHom`): for a ring isomorphism $`f : R \simeq_{+*} R'`
of Dedekind domains, {name}`ClassGroup.mulEquiv` applied to $`f` sends the class of an ideal to the
class of its pushforward {name}`Ideal.map` along $`f`. Second the *inversion*: the ideal class of
$`\sigma I` is the inverse of the class of $`I` because $`I \cdot \sigma I` is principal — the
norm-principality theorem
{name (full := NumberField.isPrincipal_mul_map_ringOfIntegersQuadraticConj)}`isPrincipal_mul_map_ringOfIntegersQuadraticConj`
(in {module}`TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic`) combined with
{name}`ClassGroup.mk0_eq_mk0_inv_iff`. Since each $`C^{-1}` and $`C` differ by a square, inversion
is trivial on the elementary-2 quotient, giving the identity on
$`\operatorname{Cl}/\operatorname{Cl}^2`.

In genus theory, the isomorphism
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \cong \operatorname{Cl}(K)/\operatorname{Cl}(K)^2` factors
the conjugation action through its triviality on $`\operatorname{Cl}/\operatorname{Cl}^2`.

See D. A. Cox, _Primes of the Form x² + ny²_, and F. Lemmermeyer, _Reciprocity Laws_, for the
classical genus theory behind the inversion action of conjugation on the class group.

## Main results

* {forward}`NumberField.mulEquiv_ringOfIntegersQuadraticConj_involutive`: the induced action on
  $`\operatorname{Cl}(\mathcal{O} K)` is an involution.
* {forward}`NumberField.mulEquiv_ringOfIntegersQuadraticConj_apply_eq_inv`: quadratic conjugation
  acts on $`\operatorname{Cl}(\mathcal{O} K)` by inversion.
* {forward}`NumberField.elementaryTwoQuotientCongr_ringOfIntegersQuadraticConj_apply_eq_self`: hence
  quadratic conjugation is the identity on the maximal elementary-2 quotient
  $`\operatorname{Cl}(\mathcal{O} K)/\operatorname{Cl}(\mathcal{O} K)^2`.
* {forward}`NumberField.mulEquiv_ringOfIntegersQuadraticConj_apply_eq_self_iff`: a class is fixed by
  quadratic conjugation iff it is 2-torsion.
-/

public section

open NumberField Polynomial

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- Quadratic conjugation acts as an *involution on the class group*
$`\operatorname{Cl}(\mathcal{O} K)`. This is the group-action shadow of
{name}`ringOfIntegersQuadraticConj_involutive`, sharpened to inversion by
{forward}`mulEquiv_ringOfIntegersQuadraticConj_apply_eq_inv` below. -/
@[simp] theorem mulEquiv_ringOfIntegersQuadraticConj_involutive (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Function.Involutive (ClassGroup.mulEquiv (ringOfIntegersQuadraticConj hmin hgen)) :=
  ClassGroup.mulEquiv_involutive (ringOfIntegersQuadraticConj_involutive hmin hgen)

/-- *Quadratic conjugation acts on the class group by inversion.* The induced action of quadratic
conjugation $`\sigma` = {name}`ringOfIntegersQuadraticConj` on $`\operatorname{Cl}(\mathcal{O} K)`
sends each class to its inverse, because $`I \cdot \sigma I` is principal
({name}`isPrincipal_mul_map_ringOfIntegersQuadraticConj`). This sharpens
{name}`mulEquiv_ringOfIntegersQuadraticConj_involutive` from an involution to inversion. -/
@[simp high] theorem mulEquiv_ringOfIntegersQuadraticConj_apply_eq_inv
    (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (C : ClassGroup (𝓞 K)) :
    ClassGroup.mulEquiv (ringOfIntegersQuadraticConj hmin hgen) C = C⁻¹ := by
  refine ClassGroup.mulEquiv_apply_eq_inv_of_isPrincipal_mul_map ?_ C
  exact fun I => isPrincipal_mul_map_ringOfIntegersQuadraticConj hmin hgen (I : Ideal (𝓞 K))

/-- *Quadratic conjugation acts trivially on
$`\operatorname{Cl}(\mathcal{O} K)/\operatorname{Cl}(\mathcal{O} K)^2`.* Because it acts on
$`\operatorname{Cl}(\mathcal{O} K)` by inversion (as $`I \cdot \sigma I` is principal), the induced
{lean}`ZMod 2`-linear map on the maximal elementary-2 quotient is the identity. This is the capstone
reduction feeding the genus-field 2-rank theorems. -/
@[simp] theorem elementaryTwoQuotientCongr_ringOfIntegersQuadraticConj_apply_eq_self
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (x : ClassGroup.ElementaryTwoQuotient (𝓞 K)) :
    ClassGroup.elementaryTwoQuotientCongr
      (ClassGroup.mulEquiv (ringOfIntegersQuadraticConj hmin hgen)) x = x :=
  ClassGroup.elementaryTwoQuotientCongr_apply_eq_self_of_apply_eq_inv
    (ClassGroup.mulEquiv (ringOfIntegersQuadraticConj hmin hgen))
    (mulEquiv_ringOfIntegersQuadraticConj_apply_eq_inv hmin hgen) x

/-- *A class is fixed by quadratic conjugation iff it is 2-torsion.* Because quadratic conjugation
acts on $`\operatorname{Cl}(\mathcal{O} K)` by inversion, the classes it fixes are exactly those
equal to their own inverse, i.e. the 2-torsion — the _ambiguous_ classes of genus theory. -/
theorem mulEquiv_ringOfIntegersQuadraticConj_apply_eq_self_iff
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (C : ClassGroup (𝓞 K)) :
    ClassGroup.mulEquiv (ringOfIntegersQuadraticConj hmin hgen) C = C ↔ C ^ 2 = 1 := by
  rw [mulEquiv_ringOfIntegersQuadraticConj_apply_eq_inv hmin hgen, inv_eq_iff_mul_eq_one, ← pow_two]

end NumberField
