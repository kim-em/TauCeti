/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerBasis
public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic conjugation on a quadratic number field

For a quadratic number field $`K` — presented by an algebraic integer $`\theta : \mathcal{O} K`
generating $`K` over $`\mathbb{Q}` whose minimal polynomial over $`\mathbb{Z}` is $`X^2 - d` — this
file constructs the nontrivial $`\mathbb{Q}`-algebra automorphism of $`K`, characterised by
$`\theta \mapsto -\theta`, and restricts it to a ring automorphism of $`\mathcal{O} K`. This is the
field-theoretic conjugation of $`\mathbb{Q}(\sqrt{d})`.

It is the field-theoretic conjugation underlying genus theory: downstream
({module -checked}`TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.ClassGroup`), its induced
action on the class group $`\operatorname{Cl}(\mathcal{O} K)` is shown to be by *inversion* — the
fact that $`I \cdot \sigma I` is principal — the mechanism behind the isomorphism
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \cong \operatorname{Cl}(K)/\operatorname{Cl}(K)^2`. Here we
build the automorphism and record that it is an involution on $`K` and on $`\mathcal{O} K`.

See D. A. Cox, _Primes of the Form x² + ny²_, and F. Lemmermeyer, _Reciprocity Laws_, for the
classical genus theory this supports.

## Main definitions and results

* {forward}`NumberField.quadraticConj`: the conjugation a $`\mathbb{Q}`-algebra automorphism of
  $`K`, sending $`\theta \mapsto -\theta`, with
  {forward (full := NumberField.quadraticConj_gen)}`quadraticConj_gen`
  ($`\operatorname{quadraticConj}(\theta) = -\theta`),
  {forward (full := NumberField.quadraticConj_ne_one)}`quadraticConj_ne_one` and
  {forward (full := NumberField.quadraticConj_involutive)}`quadraticConj_involutive`.
* {forward}`NumberField.ringOfIntegersQuadraticConj`: its restriction to a ring automorphism
  $`\mathcal{O} K \simeq_{+*} \mathcal{O} K`, with
  {forward (full := NumberField.coe_ringOfIntegersQuadraticConj)}`coe_ringOfIntegersQuadraticConj`,
  {forward (full := NumberField.ringOfIntegersQuadraticConj_gen)}`ringOfIntegersQuadraticConj_gen`,
  and
  {forward (full := NumberField.ringOfIntegersQuadraticConj_involutive)}`ringOfIntegersQuadraticConj_involutive`.
-/

public section

open Polynomial NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- $`X^2 - C a` is invariant under negating the variable: it is an even polynomial. -/
private theorem X_pow_two_sub_C_comp_neg (a : ℚ) : (X ^ 2 - C a).comp (-X) = X ^ 2 - C a := by
  rw [sub_comp, pow_comp, X_comp, C_comp]; ring

/-- {lean}`θ` and $`-\theta` have the same minimal polynomial over $`\mathbb{Q}` (both $`X^2 - d`,
an even polynomial). -/
private theorem minpoly_rat_eq_neg (hmin : minpoly ℤ θ = X ^ 2 - C d) :
    minpoly ℚ (θ : K) = minpoly ℚ (-(θ : K)) := by
  rw [minpoly.neg, minpoly_rat_quadratic hmin, natDegree_X_pow_sub_C, X_pow_two_sub_C_comp_neg]
  ring

/-- The power basis $`1, \theta` of the quadratic field {lean}`K` over $`\mathbb{Q}`. -/
private noncomputable def quadraticPowerBasis (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen

private theorem quadraticPowerBasis_gen (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (quadraticPowerBasis hgen).gen = (θ : K) :=
  PowerBasis.ofAdjoinEqTop'_gen _ hgen

/-- $`-\theta` also generates {lean}`K` over $`\mathbb{Q}`, so it too carries a power basis. -/
private theorem adjoin_neg_eq_top (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Algebra.adjoin ℚ {(-(θ : K))} = ⊤ := by
  have hmem : (θ : K) ∈ Algebra.adjoin ℚ {(-(θ : K))} := by
    have h := neg_mem (Algebra.self_mem_adjoin_singleton ℚ (-(θ : K)))
    rwa [neg_neg] at h
  refine le_antisymm le_top ?_
  rw [← hgen]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem)

/-- The power basis $`1, -\theta` of {lean}`K` over $`\mathbb{Q}`. -/
private noncomputable def quadraticPowerBasisNeg (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top.neg (adjoin_neg_eq_top hgen)

private theorem quadraticPowerBasisNeg_gen (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    (quadraticPowerBasisNeg hgen).gen = -(θ : K) :=
  PowerBasis.ofAdjoinEqTop'_gen _ (adjoin_neg_eq_top hgen)

/-- *Quadratic conjugation.* The nontrivial $`\mathbb{Q}`-automorphism of the quadratic field
$`K = \mathbb{Q}(\sqrt{d})`, characterised by $`\theta \mapsto -\theta`. Since {lean}`θ` and
$`-\theta` share a minimal polynomial, it is the {name}`PowerBasis.equivOfMinpoly` between their
power bases. -/
noncomputable def quadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : K ≃ₐ[ℚ] K :=
  (quadraticPowerBasis hgen).equivOfMinpoly (quadraticPowerBasisNeg hgen) (by
    rw [quadraticPowerBasis_gen, quadraticPowerBasisNeg_gen]; exact minpoly_rat_eq_neg hmin)

/-- Quadratic conjugation sends the generator {lean}`θ` to $`-\theta`. -/
@[simp] theorem quadraticConj_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    quadraticConj hmin hgen (θ : K) = -(θ : K) := by
  rw [quadraticConj]
  nth_rewrite 1 [← quadraticPowerBasis_gen hgen]
  rw [PowerBasis.equivOfMinpoly_gen, quadraticPowerBasisNeg_gen]

/-- *Quadratic conjugation is nontrivial*: it is not the identity, since it sends the nonzero
generator {lean}`θ` to its negative $`-\theta`. -/
theorem quadraticConj_ne_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : quadraticConj hmin hgen ≠ 1 := by
  intro h
  have hθ : (θ : K) = -(θ : K) := by
    have := DFunLike.congr_fun h (θ : K)
    rw [quadraticConj_gen, AlgEquiv.one_apply] at this
    exact this.symm
  have h2 : (θ : K) + (θ : K) = 0 := by nth_rewrite 2 [hθ]; ring
  exact coe_gen_ne_zero hmin (add_self_eq_zero.mp h2)

/-- Quadratic conjugation is an involution on {lean}`K` (applying it twice is the identity). -/
@[simp] theorem quadraticConj_involutive (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Function.Involutive (quadraticConj hmin hgen) := by
  have hext : (quadraticConj hmin hgen).toAlgHom.comp (quadraticConj hmin hgen).toAlgHom
      = AlgHom.id ℚ K := by
    apply (quadraticPowerBasis hgen).algHom_ext
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, quadraticPowerBasis_gen,
      quadraticConj_gen, map_neg, neg_neg, AlgHom.id_apply]
  intro x
  have := AlgHom.congr_fun hext x
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgHom.id_apply] using this

/-- *Quadratic conjugation on the ring of integers.* The restriction of {name}`quadraticConj` to
{lean}`𝓞 K`, a ring automorphism {lean}`𝓞 K ≃+* 𝓞 K`. This is the automorphism whose action on
$`\operatorname{ClassGroup}(\mathcal{O} K)` is by inversion (the genus-theoretic fact that
$`I \cdot \sigma I` is principal). -/
noncomputable def ringOfIntegersQuadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) : 𝓞 K ≃+* 𝓞 K :=
  RingOfIntegers.mapRingEquiv (quadraticConj hmin hgen).toRingEquiv

/-- Passing to {lean}`K`, {lean}`ringOfIntegersQuadraticConj hmin hgen x` is {name}`quadraticConj`
of the image of {lean}`x`. -/
@[simp] theorem coe_ringOfIntegersQuadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (x : 𝓞 K) :
    (ringOfIntegersQuadraticConj hmin hgen x : K) = quadraticConj hmin hgen (x : K) := by
  rw [ringOfIntegersQuadraticConj, RingOfIntegers.mapRingEquiv_apply, AlgEquiv.coe_toRingEquiv]

/-- Quadratic conjugation on {lean}`𝓞 K` sends the generator {lean}`θ` to $`-\theta`. -/
@[simp] theorem ringOfIntegersQuadraticConj_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ringOfIntegersQuadraticConj hmin hgen θ = -θ := by
  have h : (ringOfIntegersQuadraticConj hmin hgen θ : K) = ((-θ : 𝓞 K) : K) := by
    rw [coe_ringOfIntegersQuadraticConj, quadraticConj_gen]; push_cast; ring
  exact RingOfIntegers.coe_injective h

/-- Quadratic conjugation is an involution on {lean}`𝓞 K` (applying it twice is the identity). -/
@[simp] theorem ringOfIntegersQuadraticConj_involutive (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Function.Involutive (ringOfIntegersQuadraticConj hmin hgen) := by
  intro x
  have h : (ringOfIntegersQuadraticConj hmin hgen (ringOfIntegersQuadraticConj hmin hgen x) : K)
      = (x : K) := by
    rw [coe_ringOfIntegersQuadraticConj, coe_ringOfIntegersQuadraticConj]
    exact quadraticConj_involutive hmin hgen (x : K)
  exact RingOfIntegers.coe_injective h

end NumberField
