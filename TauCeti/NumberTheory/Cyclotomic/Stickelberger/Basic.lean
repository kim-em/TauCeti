/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.MulChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational Stickelberger element

For a conductor $`m`, identify $`\operatorname{Gal}(\mathbb{Q}(\zeta_m)/\mathbb{Q})` with
{forward_lean}`(ZMod m)ˣ` through $`\sigma_a(\zeta_m) = \zeta_m^a`. The rational Stickelberger
element is the element

$`\theta_m = \sum_{a \in (\operatorname{ZMod} m)^\times} \frac{a_0}{m} [a^{-1}]`

of the rational group ring $`\mathbb{Q}[(\operatorname{ZMod} m)^\times]`, where
$`a_0 \in \{0, \ldots, m - 1\}` is the least nonnegative representative of $`a` and $`[g]` is the
basis element of $`g`. The elements of $`\mathbb{Z}[G] \theta_m` with integral coefficients
annihilate the ideal class group of $`\mathbb{Q}(\zeta_m)` (Stickelberger's theorem), and evaluating
$`\theta_m` at a nontrivial Dirichlet character $`\chi` modulo $`m` gives the first generalized
Bernoulli number $`B_{1, \chi^{-1}}` at modulus $`m`, which is how Bernoulli numbers enter the
arithmetic of cyclotomic class groups.

The basis inverse matters: the coefficient of $`\theta_m` at $`[b]` is the representative of
$`b^{-1}` divided by $`m`. At $`m = 5` the coefficients at $`[3]` and $`[2]` are $`2 / 5` and
$`3 / 5`.

## Main definitions

* {forward}`TauCeti.stickelberger` applied to $`m`: the rational Stickelberger element $`\theta_m`.

## Main results

* {forward}`TauCeti.coeff_stickelberger`: the coefficient of $`\theta_m` at $`[b]` is
  $`(b^{-1})_0 / m`.
* {forward}`TauCeti.stickelberger_one`: at $`m = 1` the finite-sum formula gives zero.
* {forward}`TauCeti.one_add_single_neg_one_mul_stickelberger`: for $`1 < m`, with $`c = [-1]` the
  class of complex conjugation, $`(1 + c) \theta_m` is the norm element $`\sum_a [a]`.
* {forward}`TauCeti.augmentation_stickelberger`: for $`1 < m`, the augmentation of $`\theta_m` is
  $`\varphi(m) / 2`.
* {forward}`TauCeti.lift_stickelberger`: the evaluation of $`\theta_m` at a homomorphism $`f` from
  {forward_lean}`(ZMod m)ˣ` is $`\sum_a (a_0 / m) f(a^{-1})`.
* {forward}`TauCeti.lift_stickelberger_eq_generalizedBernoulli`: evaluating $`\theta_m` at a
  nontrivial Dirichlet character $`\chi` modulo $`m` with values in a domain gives the generalized
  Bernoulli number $`B_{1, \chi^{-1}}` at modulus $`m`.

## References

* R. Sharifi, _Iwasawa theory_ (lecture notes), Definition 4.5.1(a) and Theorem 4.5.7.
* L. C. Washington, _Introduction to Cyclotomic Fields_, §6.2.
* C. Birkbeck, AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), module
  BernoulliRegular.Stickelberger of the FltRegularBernoulli project, at commit
  [c3bc9bfafaf32cf281da174a7ec287c1e56acc99][AINTLIB-c3bc9bf]: the prime-conductor element
  BernoulliRegular.stickelbergerElement $`p`, with the same inverse-indexed basis. The code here is
  not copied from it: {forward (full := TauCeti.stickelberger)}`stickelberger` is stated for every
  modulus, with the coefficient inside {name (full := MonoidAlgebra.single)}`single`, and its proofs
  are separate. It was checked against that source: at a prime $`m = p`,
  {forward}`TauCeti.stickelberger` at $`p` and $`\operatorname{stickelbergerElement}(p)` have the
  same coefficients.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3bc9bf]: https://github.com/CBirkbeck/AINTLIB/tree/c3bc9bfafaf32cf281da174a7ec287c1e56acc99
-/

public section

open MonoidAlgebra

namespace TauCeti

variable (m : ℕ) [NeZero m]

/-- The *rational Stickelberger element* $`\theta_m = \sum_a (a_0 / m) [a^{-1}]` of
{lean}`ℚ[(ZMod m)ˣ]`, where $`a_0` is the least nonnegative representative of the unit residue $`a`.
The basis element is indexed by the inverse of $`a`. -/
noncomputable def stickelberger : MonoidAlgebra ℚ (ZMod m)ˣ :=
  ∑ a : (ZMod m)ˣ, single a⁻¹ (((a : ZMod m).val : ℚ) / m)

/-- The defining finite sum of the rational Stickelberger element. -/
theorem stickelberger_def :
    stickelberger m = ∑ a : (ZMod m)ˣ, single a⁻¹ (((a : ZMod m).val : ℚ) / m) :=
  (rfl)

/-- The coefficient of $`\theta_m` at $`[b]` is the least nonnegative representative of $`b^{-1}`,
divided by {lean}`m`. -/
@[simp]
theorem coeff_stickelberger (b : (ZMod m)ˣ) :
    (stickelberger m).coeff b = (((b⁻¹ : (ZMod m)ˣ) : ZMod m).val : ℚ) / m := by
  classical
  simp [stickelberger_def, coeff_sum, coeff_single, Finsupp.single_apply, @eq_comm _ b,
    inv_eq_iff_eq_inv]

/-- At conductor one the unique unit has representative $`0`, so $`\theta_1 = 0`. -/
@[simp]
theorem stickelberger_one : stickelberger 1 = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Nat.lt_one_iff.1 (ZMod.val_lt (a : ZMod 1))]
  simp

variable {m}

/-- *Conjugation formula.* For $`1 < m`, write $`c = [-1]` for the class of complex conjugation.
Then $`(1 + c) \theta_m` is the norm element $`\sum_a [a]` of the group ring. At $`m = 2` the
conjugation is trivial and this reads $`2 \theta_2 = [1]`. -/
theorem one_add_single_neg_one_mul_stickelberger (hm : 1 < m) :
    (1 + single (-1) 1) * stickelberger m = ∑ a : (ZMod m)ˣ, single a 1 := by
  classical
  have : Fact (1 < m) := ⟨hm⟩
  ext b
  -- The representatives of the unit `b⁻¹` and of its negative add up to `m`.
  simp [add_mul, coeff_sum, coeff_single, Finsupp.single_apply, coeff_single_mul_apply,
    ← add_div, -ZMod.natCast_val, ZMod.neg_val, Units.ne_zero, Nat.cast_sub (ZMod.val_lt _).le]

/-- For $`1 < m`, the augmentation of $`\theta_m` is $`\varphi(m) / 2`. At $`m = 1` the element
$`\theta_1` is zero, so the formula, which would give $`1 / 2`, does not extend there. -/
theorem augmentation_stickelberger (hm : 1 < m) :
    augmentation ℚ (ZMod m)ˣ (stickelberger m) = (m.totient : ℚ) / 2 := by
  have h := congrArg (augmentation ℚ (ZMod m)ˣ) (one_add_single_neg_one_mul_stickelberger hm)
  rw [map_mul, map_add, map_one, augmentation_single, map_sum] at h
  simp only [augmentation_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ZMod.card_units_eq_totient] at h
  rw [eq_div_iff two_ne_zero, ← h]
  ring

variable (m)

/-- The evaluation of $`\theta_m` at a homomorphism {lean}`f : (ZMod m)ˣ →* R` into a
$`\mathbb{Q}`-algebra is the weighted sum $`\sum_a (a_0 / m) f(a^{-1})`. -/
theorem lift_stickelberger {R : Type*} [Semiring R] [Algebra ℚ R] (f : (ZMod m)ˣ →* R) :
    lift ℚ R (ZMod m)ˣ f (stickelberger m) =
      ∑ a : (ZMod m)ˣ, algebraMap ℚ R (((a : ZMod m).val : ℚ) / m) * f a⁻¹ := by
  simp [stickelberger_def, Algebra.smul_def]

/-- *Bernoulli evaluation of the Stickelberger element.* Let {lean}`χ` be a nontrivial Dirichlet
character modulo {lean}`m` with values in a domain {lean}`R` of characteristic zero. Evaluating
$`\theta_m` at {lean}`χ` gives the first generalized Bernoulli number of the inverse character at
modulus {lean}`m`: $`\chi(\theta_m) = m^{-1} \sum_a a_0 \chi^{-1}(a) = B_{1, \chi^{-1}}`. -/
theorem lift_stickelberger_eq_generalizedBernoulli {R : Type*} [CommRing R] [Algebra ℚ R]
    [IsDomain R] {χ : DirichletCharacter R m} (hχ : χ ≠ 1) :
    lift ℚ R (ZMod m)ˣ ((χ : ZMod m →* R).comp (Units.coeHom (ZMod m))) (stickelberger m) =
      χ⁻¹.generalizedBernoulli 1 := by
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one (inv_ne_one.2 hχ), lift_stickelberger]
  rw [χ⁻¹.sum_mul_eq_sum_units]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [MulChar.inv_apply, mul_comm]

end TauCeti
