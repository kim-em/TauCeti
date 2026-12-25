/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SignedQuotient
public import TauCeti.NumberTheory.Bianchi.Basic
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of a principal congruence subgroup in its Bianchi group

For a number field $`F`, an embedding $`\iota`, a ring homomorphism from $`F` to $`\mathbb{C}` and
an ideal $`I` of $`\mathcal{O} F`, the principal congruence subgroup
$`\operatorname{bianchiGamma}(F, \iota, I)` has index
$`|\operatorname{SL}(2, \mathcal{O} F / I) / \{\pm 1\}|` in the Bianchi group
$`\operatorname{bianchi}(F, \iota)`
({forward (full := TauCeti.relIndex_bianchiGamma_bianchi)}`relIndex_bianchiGamma_bianchi`).
Reduction $`\operatorname{SL}(2, \mathcal{O} F) \to \operatorname{SL}(2, \mathcal{O} F / I)` is
onto, and a class of $`\operatorname{PSL}(2, \mathbb{C})` coming from
$`A \in \operatorname{SL}(2, \mathcal{O} F)` lies in $`\operatorname{bianchiGamma}(F, \iota, I)`
exactly when $`A` reduces to $`1` or $`-1`, so
$`\operatorname{bianchi}(F, \iota) / \operatorname{bianchiGamma}(F, \iota, I)` is the quotient of
$`\operatorname{SL}(2, \mathcal{O} F / I)` by $`\{\pm 1\}`, not by its centre, which can be larger.

The subgroup $`\{\pm 1\}` of $`\operatorname{SL}(2, \mathcal{O} F / I)` has order two exactly when
$`2 \notin I`, so the index is $`|\operatorname{SL}(2, \mathcal{O} F / I)| / 2` when $`2 \notin I`
({forward (full := TauCeti.two_mul_relIndex_bianchiGamma_bianchi)}`two_mul_relIndex_bianchiGamma_bianchi`)
and $`|\operatorname{SL}(2, \mathcal{O} F / I)|` when $`2 \in I`
({forward (full := TauCeti.relIndex_bianchiGamma_bianchi_of_two_mem)}`relIndex_bianchiGamma_bianchi_of_two_mem`).
At a prime of norm $`q` not above $`2` this is $`q (q^2 - 1) / 2`, the order of
$`\operatorname{PSL}(2, \mathbb{F}_q)`.

The two named levels of smallest norm prime to $`6` in the Gaussian and Eisenstein integers give
$`[\operatorname{PSL}(2, \mathbb{Z}[i]) : \Gamma(2 + i)] = 60 = |\operatorname{PSL}(2, \mathbb{F}_5)|`
and
$`[\operatorname{PSL}(2, \mathbb{Z}[\omega]) : \Gamma(3 + \omega)] = 168 = |\operatorname{PSL}(2, \mathbb{F}_7)|`.
By the index law for covolumes these indices turn the covolumes
$`\operatorname{catalanConstant} / 3` and $`\sqrt{3} L(2, \chi_{-3}) / 8` of the two Bianchi groups
into the volumes $`20 \operatorname{catalanConstant}` and $`21 \sqrt{3} L(2, \chi_{-3})` of the
corresponding hyperbolic 3-manifolds.

## Main results

* {forward}`TauCeti.relIndex_bianchiGamma_bianchi`: the index is the order of
  $`\operatorname{SL}(2, \mathcal{O} F / I) / \{\pm 1\}`.
* {forward}`TauCeti.two_mul_relIndex_bianchiGamma_bianchi_of_isPrime`: at a prime $`P` with
  $`2 \notin P`, twice the index is $`N(P) (N(P)^2 - 1)`.
* {forward}`TauCeti.relIndex_bianchiGamma_span_two_add_bianchi`: the index of $`\Gamma(2 + i)` is
  $`60`.
* {forward}`TauCeti.relIndex_bianchiGamma_span_three_add_bianchi`: the index of
  $`\Gamma(3 + \omega)` is $`168`.

## References

* J. Elstrodt, F. Grunewald and J. Mennicke, _Groups acting on hyperbolic space_, Springer
  Monographs in Mathematics, 1998, Chapter 7.
-/

public section

open NumberField
open scoped MatrixGroups

namespace TauCeti

variable {F : Type*} [Field F] [NumberField F] (ι : F →+* ℂ)


/-- *The index of a principal congruence subgroup in its Bianchi group* is the order of
$`\operatorname{SL}(2, \mathcal{O} F / I) / \{\pm 1\}`. At $`I = \bot` both sides are $`0`, the
groups being infinite. -/
theorem relIndex_bianchiGamma_bianchi (I : Ideal (𝓞 F)) :
    (bianchiGamma F ι I).relIndex (bianchi F ι) =
      Nat.card (Matrix.SignedQuotient (Fin 2) (𝓞 F ⧸ I)) := by
  rw [bianchi_def, MonoidHom.range_eq_map, ← Subgroup.relIndex_comap,
    Subgroup.relIndex_top_right, comap_bianchiMap_bianchiGamma,
    Subgroup.index_comap_of_surjective _ (Ideal.specialLinearGroup_map_quotientMk_surjective I),
    Subgroup.index_eq_card]


/-- When $`2 \in I`, the matrices $`1` and $`-1` agree modulo {lean}`I`, and the index of
{lean}`bianchiGamma F ι I` is the full order of {lean}`SL(2, 𝓞 F ⧸ I)`. -/
theorem relIndex_bianchiGamma_bianchi_of_two_mem {I : Ideal (𝓞 F)} (h2 : (2 : 𝓞 F) ∈ I) :
    (bianchiGamma F ι I).relIndex (bianchi F ι) = Nat.card SL(2, 𝓞 F ⧸ I) := by
  rw [relIndex_bianchiGamma_bianchi, Matrix.SignedQuotient.card_of_neg_one_eq_one
    ((Matrix.SpecialLinearGroup.neg_one_eq_one_iff_two_mem I).mpr h2)]

/-- When $`2 \notin I`, the subgroup $`\{\pm 1\}` of {lean}`SL(2, 𝓞 F ⧸ I)` has order two, and the
index of {lean}`bianchiGamma F ι I` is half the order of {lean}`SL(2, 𝓞 F ⧸ I)`. -/
theorem two_mul_relIndex_bianchiGamma_bianchi {I : Ideal (𝓞 F)} (h2 : (2 : 𝓞 F) ∉ I) :
    2 * (bianchiGamma F ι I).relIndex (bianchi F ι) = Nat.card SL(2, 𝓞 F ⧸ I) := by
  rw [relIndex_bianchiGamma_bianchi, Matrix.SignedQuotient.two_mul_card_of_neg_one_ne_one
    fun h ↦ h2 ((Matrix.SpecialLinearGroup.neg_one_eq_one_iff_two_mem I).mp h)]

/-- *The index at a prime level.* For a prime {lean}`P` of {lean}`𝓞 F` with $`2 \notin P` and
residue field $`\mathbb{F}_q`, $`q = N(P)`, the index of {lean}`bianchiGamma F ι P` is
$`q (q^2 - 1) / 2`, the order of $`\operatorname{PSL}(2, \mathbb{F}_q)`. At $`P = \bot` both sides
are $`0`. -/
theorem two_mul_relIndex_bianchiGamma_bianchi_of_isPrime {P : Ideal (𝓞 F)} [P.IsPrime]
    (h2 : (2 : 𝓞 F) ∉ P) :
    2 * (bianchiGamma F ι P).relIndex (bianchi F ι) =
      Ideal.absNorm P * (Ideal.absNorm P ^ 2 - 1) := by
  rw [two_mul_relIndex_bianchiGamma_bianchi ι h2]
  rcases eq_or_ne P ⊥ with rfl | hP
  · have : Infinite (𝓞 F ⧸ (⊥ : Ideal (𝓞 F))) :=
      Infinite.of_injective _ (RingEquiv.quotientBot (𝓞 F)).symm.injective
    simp [Nat.card_eq_zero_of_infinite]
  · have : P.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hP
    let := Ideal.Quotient.field P
    rw [Ideal.absNorm_eq_natCard, natCard_SL_fin_two]

/-- At an ideal whose norm is an odd prime $`p`, the index of {lean}`bianchiGamma F ι I` is
$`p (p^2 - 1) / 2`, the order of $`\operatorname{PSL}(2, \mathbb{F}_p)`. -/
theorem two_mul_relIndex_bianchiGamma_bianchi_of_absNorm_prime {I : Ideal (𝓞 F)}
    (hI : (Ideal.absNorm I).Prime) (hI2 : Ideal.absNorm I ≠ 2) :
    2 * (bianchiGamma F ι I).relIndex (bianchi F ι) =
      Ideal.absNorm I * (Ideal.absNorm I ^ 2 - 1) := by
  have : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm hI.prime.irreducible
  refine two_mul_relIndex_bianchiGamma_bianchi_of_isPrime ι fun h2 ↦ hI.one_lt.ne' ?_
  -- the odd prime `p = 2 k + 1` lies in `I`, so `1 = p - 2 k` does too
  obtain ⟨k, hk⟩ := hI.odd_of_ne_two hI2
  have hone : (1 : 𝓞 F) ∈ I := by
    have h := I.sub_mem (Ideal.absNorm_mem I) (I.mul_mem_right (k : 𝓞 F) h2)
    rw [hk] at h
    convert h using 1
    push_cast
    ring
  rw [Ideal.absNorm_eq_one_iff, Ideal.eq_top_iff_one]
  exact hone

/-- *The index of $`\Gamma(2 + i)` in $`\operatorname{PSL}(2, \mathbb{Z}[i])` is $`60`*, the order
of $`\operatorname{PSL}(2, \mathbb{F}_5)`: the level $`2 + i` has norm $`5`. Here {lean}`K` is any
fourth cyclotomic field over $`\mathbb{Q}` with primitive fourth root of unity {lean}`ζ`, and
{lean}`ι` is either complex embedding. -/
theorem relIndex_bianchiGamma_span_two_add_bianchi {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {4} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 4) (ι : K →+* ℂ) :
    (bianchiGamma K ι (Ideal.span {2 + hζ.toInteger})).relIndex (bianchi K ι) = 60 := by
  have : NumberField K := IsCyclotomicExtension.numberField {4} ℚ K
  have hN := NumberField.GaussianRationals.absNorm_span_two_add
    hζ.minpoly_toInteger_eq_X_sq_add_one (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
  have h := two_mul_relIndex_bianchiGamma_bianchi_of_absNorm_prime ι
    (hN ▸ Nat.prime_five) (by rw [hN]; decide)
  rw [hN] at h
  omega

/-- *The index of $`\Gamma(3 + \omega)` in $`\operatorname{PSL}(2, \mathbb{Z}[\omega])` is $`168`*,
the order of $`\operatorname{PSL}(2, \mathbb{F}_7)`: the level $`3 + \omega` has norm
$`9 - 3 + 1 = 7`. Here {lean}`K` is any third cyclotomic field over $`\mathbb{Q}` with primitive
cube root of unity {lean}`ζ`, and {lean}`ι` is either complex embedding. -/
theorem relIndex_bianchiGamma_span_three_add_bianchi {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (ι : K →+* ℂ) :
    (bianchiGamma K ι (Ideal.span {3 + hζ.toInteger})).relIndex (bianchi K ι) = 168 := by
  have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ K
  have hN : Ideal.absNorm (Ideal.span {3 + hζ.toInteger}) = 7 := by
    have h := hζ.norm_intCast_add_intCast_mul_toInteger_of_three 3 1
    norm_num at h
    rw [Ideal.absNorm_span_singleton, h]
    rfl
  have h := two_mul_relIndex_bianchiGamma_bianchi_of_absNorm_prime ι
    (hN ▸ (by decide : Nat.Prime 7)) (by rw [hN]; decide)
  rw [hN] at h
  omega

end TauCeti
