/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.PartialZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial zeta functions and ray class L-series: orthogonality

For a modulus $`\mathfrak{m}` of a number field $`K`, the class indicators
$`\operatorname{rayClassCoeff}(\mathfrak{m}, c)` and the ideal weights
{name (full := TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight)}`RayClassCharacter.toUnitaryIdealWeight`
of the ray class characters $`\chi` of $`\mathfrak{m}` are two bases of the same space of
coefficient functions, related by a finite Fourier transform on the ray class group
$`\operatorname{Cl}_{\mathfrak{m}}`. In one direction the weight of $`\chi` is
$`\sum_c \chi(c) 1_c`; in the other, by column orthogonality of the characters,

$`\#\operatorname{Cl}_{\mathfrak{m}} \cdot 1_c = \sum_{\chi} \chi(c)^{-1} \chi`.

Regrouped by norm and summed as Dirichlet series on $`\operatorname{Re} s > 1`, this says

$`L(s, \chi) = \sum_c \chi(c) \zeta(s, c)` and
$`\#\operatorname{Cl}_{\mathfrak{m}} \cdot \zeta(s, c) = \sum_{\chi} \chi(c)^{-1} L(s, \chi)`,

where $`\zeta(s, c)` is the partial zeta function of the ray class $`c` and $`L(s, \chi)` the
L-series of $`\chi`, both summed over the ideals prime to the finite part of $`\mathfrak{m}`.
Neither identity carries a finite Euler correction: the correction appears only when the series of
the trivial character is rewritten as the Dedekind zeta function
({name (full := TauCeti.LFunctions.sum_LSeries_rayClassCoeff)}`sum_LSeries_rayClassCoeff`). Since
$`\chi` takes values in the roots of unity, $`\chi(c)^{-1}` is the complex conjugate of $`\chi(c)`.

The second identity recovers each partial zeta function from the character L-series; the first
expresses each character L-series through the partial zeta functions, whose individual continuation
across $`\operatorname{Re} s = 1` is
{name (full := TauCeti.LFunctions.exists_differentiableOn_eq_LSeries_rayClassCoeff_sub)}`exists_differentiableOn_eq_LSeries_rayClassCoeff_sub`.

Across a change of modulus $`\mathfrak{m} \mid \mathfrak{n}`, the same two identities relate the
characters of $`\mathfrak{m}` to the partial zeta functions of $`\mathfrak{n}`. Inducing $`\chi` to
$`\mathfrak{n}` multiplies its L-series by the Euler factors
$`E_{\chi}(s) = \prod_{\mathfrak{p} \mid \mathfrak{n}_0,\ \mathfrak{p} \nmid \mathfrak{m}_0} (1 - \chi(\mathfrak{p}) N\mathfrak{p}^{-s})`
({name (full := TauCeti.GlobalNumberFields.RayClassCharacter.eulerCorrection)}`RayClassCharacter.eulerCorrection`),
and the induced character is constant on the fibres of
$`\operatorname{classMap} : \operatorname{Cl}_{\mathfrak{n}} \to \operatorname{Cl}_{\mathfrak{m}}`,
so

$`L(s, \chi) E_{\chi}(s) = \sum_d \chi(d) Z(s, d)` and
$`\#\operatorname{Cl}_{\mathfrak{m}} \cdot Z(s, c) = \sum_{\chi} \chi(c)^{-1} L(s, \chi) E_{\chi}(s)`,

where $`Z(s, c) = \sum_{c' \mapsto c} \zeta(s, c')` sums the partial zeta functions of the classes
of $`\mathfrak{n}` over $`c`. When $`\mathfrak{n}_0` has no prime outside $`\mathfrak{m}_0` every
$`E_{\chi}` is $`1` and $`Z(s, c) = \zeta(s, c)`
({name (full := TauCeti.LFunctions.sum_LSeries_rayClassCoeff_classMap)}`sum_LSeries_rayClassCoeff_classMap`).

## Main results

* {forward}`TauCeti.LFunctions.sum_smul_rayClassCoeff`: the weight of a ray class character is the
  $`\chi`-weighted sum of the class indicators.
* {forward}`TauCeti.LFunctions.sum_inv_smul_toUnitaryIdealWeight`: the class indicator of $`c`,
  scaled by $`\#\operatorname{Cl}_{\mathfrak{m}}`, is the $`\chi(c)^{-1}`-weighted sum of the
  character weights.
* {forward}`TauCeti.LFunctions.sum_mul_LSeries_rayClassCoeff`: on $`\operatorname{Re} s > 1`,
  $`L(s, \chi) = \sum_c \chi(c) \zeta(s, c)`.
* {forward}`TauCeti.LFunctions.sum_inv_mul_LSeries_toUnitaryIdealWeight`: on
  $`\operatorname{Re} s > 1`,
  $`\#\operatorname{Cl}_{\mathfrak{m}} \cdot \zeta(s, c) = \sum_{\chi} \chi(c)^{-1} L(s, \chi)`.
* {forward}`TauCeti.LFunctions.sum_mul_sum_LSeries_rayClassCoeff_classMap` and
  {forward}`TauCeti.LFunctions.sum_inv_mul_LSeries_toUnitaryIdealWeight_mul_eulerCorrection`: the
  two identities across a change of modulus $`\mathfrak{m} \mid \mathfrak{n}`, with the deleted
  Euler factors.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §8.
-/

public section

namespace TauCeti.LFunctions

open NumberField TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 𝔫 : Modulus K}

/-! ### Coefficients -/

/-- *A ray class character weight in terms of the class indicators.* The ideal weight of a ray class
character {lean}`χ` of {lean}`𝔪` is $`\sum_c \chi(c) 1_c`: at an ideal prime to the finite part of
{lean}`𝔪` only the indicator of its own class is nonzero, and at any other ideal both sides vanish.
-/
theorem sum_smul_rayClassCoeff [Fintype (RayClassGroup 𝔪)] (χ : RayClassCharacter 𝔪) :
    ∑ c : RayClassGroup 𝔪, ((χ c : ℂˣ) : ℂ) • rayClassCoeff 𝔪 c =
      χ.toUnitaryIdealWeight.toIdealArithmeticFunction := by
  classical
  funext I
  rw [Finset.sum_apply, UnitaryIdealWeight.toIdealArithmeticFunction_apply,
    RayClassCharacter.val_toUnitaryIdealWeight]
  by_cases hI : 𝔪.IsCoprimeTo (I : Ideal (𝓞 K))
  · simp [rayClassCoeff_apply_of_isCoprimeTo _ hI,
      Ideal.isPrimeTo_iff.mpr (Modulus.isCoprimeTo_iff.mp hI)]
  · have hI' : ¬ Ideal.IsPrimeTo (I : Ideal (𝓞 K)) 𝔪.support :=
      fun h ↦ hI (Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp h))
    simp [rayClassCoeff_apply_of_not_isCoprimeTo _ hI, hI']

/-- *Orthogonality: a class indicator in terms of the character weights.* Summing $`\chi(c)^{-1}`
against the ideal weights of all ray class characters $`\chi` of {lean}`𝔪` gives
$`\#\operatorname{Cl}_{\mathfrak{m}}` times the indicator of the ray class {lean}`c`. The inverse
sits on the class {lean}`c`; summing $`\chi(c)` instead gives the indicator of $`c^{-1}`. -/
theorem sum_inv_smul_toUnitaryIdealWeight (c : RayClassGroup 𝔪) :
    ∑ χ : RayClassCharacter 𝔪,
        (((χ c)⁻¹ : ℂˣ) : ℂ) • χ.toUnitaryIdealWeight.toIdealArithmeticFunction =
      (Nat.card (RayClassGroup 𝔪) : ℂ) • rayClassCoeff 𝔪 c := by
  have := Fintype.ofFinite (RayClassGroup 𝔪)
  have : NeZero (Monoid.exponent (RayClassGroup 𝔪) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  simp_rw [← sum_smul_rayClassCoeff]
  exact CommGroup.sum_inv_smul_sum_smul _ c

/-! ### Dirichlet series -/

/-- *A ray class L-series in terms of the partial zeta functions.* On $`\operatorname{Re} s > 1` the
L-series of a ray class character {lean}`χ` of {lean}`𝔪` is $`\sum_c \chi(c) \zeta(s, c)`, the
partial zeta functions $`\zeta(s, c)` of the ray classes of {lean}`𝔪` weighted by the character
values. -/
theorem sum_mul_LSeries_rayClassCoeff [Fintype (RayClassGroup 𝔪)] (χ : RayClassCharacter 𝔪)
    {s : ℂ} (hs : 1 < s.re) :
    ∑ c : RayClassGroup 𝔪, ((χ c : ℂˣ) : ℂ) * LSeries (normCoeff K (rayClassCoeff 𝔪 c)) s =
      LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  simp_rw [← LSeries_smul]
  rw [← LSeries_sum fun c _ ↦ (LSeriesSummable_rayClassCoeff 𝔪 c hs).smul _]
  congr 1
  -- regroup the class expansion of the weight by norm, fibre by fibre
  funext n
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normCoeff_eq_sum_absNormFiber,
    Finset.mul_sum, ← sum_smul_rayClassCoeff χ]
  exact Finset.sum_comm

/-- *Orthogonality: a partial zeta function in terms of the ray class L-series.* On
$`\operatorname{Re} s > 1`,
$`\#\operatorname{Cl}_{\mathfrak{m}} \cdot \zeta(s, c) = \sum_{\chi} \chi(c)^{-1} L(s, \chi)`, the
sum running over all ray class characters $`\chi` of {lean}`𝔪`. Both sides run over the ideals prime
to the finite part of {lean}`𝔪`, so no Euler correction appears; it appears only when the term of
the trivial character is rewritten as the Dedekind zeta function. -/
theorem sum_inv_mul_LSeries_toUnitaryIdealWeight (c : RayClassGroup 𝔪) {s : ℂ}
    (hs : 1 < s.re) :
    ∑ χ : RayClassCharacter 𝔪, (((χ c)⁻¹ : ℂˣ) : ℂ) *
        LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s =
      Nat.card (RayClassGroup 𝔪) * LSeries (normCoeff K (rayClassCoeff 𝔪 c)) s := by
  have := Fintype.ofFinite (RayClassGroup 𝔪)
  have : NeZero (Monoid.exponent (RayClassGroup 𝔪) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  simp_rw [← sum_mul_LSeries_rayClassCoeff _ hs, ← smul_eq_mul]
  exact CommGroup.sum_inv_smul_sum_smul _ c

/-! ### Change of modulus -/

/-- *An imprimitive L-series in terms of the partial zeta functions of a larger modulus.* For
$`\mathfrak{m} \mid \mathfrak{n}` and a ray class character {lean}`χ` of {lean}`𝔪`, on
$`\operatorname{Re} s > 1` the L-series of {lean}`χ` times the Euler factors
{lean}`RayClassCharacter.eulerCorrection χ 𝔫 s` at the primes dividing $`\mathfrak{n}_0` but not
$`\mathfrak{m}_0` is $`\sum_d \chi(d) Z(s, d)`, where $`Z(s, d)` is the sum of the partial zeta
functions of the ray classes of {lean}`𝔫` lying over the class $`d` of {lean}`𝔪`. -/
theorem sum_mul_sum_LSeries_rayClassCoeff_classMap (h : 𝔪 ∣ 𝔫) [Fintype (RayClassGroup 𝔪)]
    [Fintype (RayClassGroup 𝔫)] [DecidableEq (RayClassGroup 𝔪)] (χ : RayClassCharacter 𝔪)
    {s : ℂ} (hs : 1 < s.re) :
    ∑ d : RayClassGroup 𝔪, ((χ d : ℂˣ) : ℂ) *
        ∑ c' with classMap h c' = d, LSeries (normCoeff K (rayClassCoeff 𝔫 c')) s =
      LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s *
        χ.eulerCorrection 𝔫 s := by
  -- the induced character is `χ ∘ classMap`, so its expansion over the classes of `𝔫` regroups
  -- along the fibres of `classMap`
  rw [← RayClassCharacter.LSeries_induced h χ hs, ← sum_mul_LSeries_rayClassCoeff _ hs,
    ← Finset.sum_fiberwise _ (classMap h)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' hc' ↦ ?_
  rw [RayClassCharacter.induced_apply, (Finset.mem_filter.mp hc').2]

/-- *Orthogonality across a change of modulus.* For $`\mathfrak{m} \mid \mathfrak{n}` and a ray
class {lean}`c` of {lean}`𝔪`, on $`\operatorname{Re} s > 1` the partial zeta functions of the ray
classes of {lean}`𝔫` lying over {lean}`c` sum, after multiplication by
$`\#\operatorname{Cl}_{\mathfrak{m}}`, to $`\sum_{\chi} \chi(c)^{-1} L(s, \chi) E_{\chi}(s)` over
the ray class characters $`\chi` of {lean}`𝔪`, where
$`E_{\chi}(s)`, the value of {name}`RayClassCharacter.eulerCorrection` at $`\chi`, {lean}`𝔫` and
{lean}`s`, is the product of the Euler factors of $`\chi` at the primes dividing
$`\mathfrak{n}_0` but not $`\mathfrak{m}_0`. -/
theorem sum_inv_mul_LSeries_toUnitaryIdealWeight_mul_eulerCorrection (h : 𝔪 ∣ 𝔫)
    [Fintype (RayClassGroup 𝔫)] [DecidableEq (RayClassGroup 𝔪)] (c : RayClassGroup 𝔪) {s : ℂ}
    (hs : 1 < s.re) :
    ∑ χ : RayClassCharacter 𝔪, (((χ c)⁻¹ : ℂˣ) : ℂ) *
        (LSeries (normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s *
          χ.eulerCorrection 𝔫 s) =
      Nat.card (RayClassGroup 𝔪) *
        ∑ c' with classMap h c' = c, LSeries (normCoeff K (rayClassCoeff 𝔫 c')) s := by
  have := Fintype.ofFinite (RayClassGroup 𝔪)
  have : NeZero (Monoid.exponent (RayClassGroup 𝔪) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  simp_rw [← sum_mul_sum_LSeries_rayClassCoeff_classMap h _ hs, ← smul_eq_mul]
  exact CommGroup.sum_inv_smul_sum_smul _ c

end TauCeti.LFunctions
