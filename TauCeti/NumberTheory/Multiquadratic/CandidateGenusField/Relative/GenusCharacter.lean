/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.GaloisGroup
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.InfinitePlace
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Quadratic
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusCharacter.PrincipalGenus
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.TotallyComplex
import scripts.DocRoles

set_option doc.verso true

/-!
# The genus field of a quadratic field has Galois group
$`\operatorname{Cl}^+(K)/\operatorname{Cl}^+(K)^2`

For a squarefree integer $`d` let $`K = \mathbb{Q}(\sqrt{d})` be the embedded quadratic base of the
candidate genus field $`K_{\mathrm{gen}}`
({name (full := TauCeti.Multiquadratic.candidateGenusField)}`candidateGenusField`), the compositum
of the quadratic fields of the prime discriminants dividing $`\operatorname{disc}(K)`.
It is the narrow genus field of $`K`
({name (scope := "TauCeti.NumberTheory.Multiquadratic.Unramified.NarrowGenusField")}`TauCeti.Multiquadratic.isNarrowGenusField_candidateGenusField`),
and the genus field of $`K` when $`d < 0`
({name (scope := "TauCeti.NumberTheory.Multiquadratic.GenusField")}`TauCeti.Multiquadratic.isGenusField_candidateGenusField`).
This file proves the genus-field isomorphism

$`\operatorname{Gal}(K_{\mathrm{gen}} / K) \cong \operatorname{Cl}^+(K) / \operatorname{Cl}^+(K)^2`,

and, for imaginary $`K`, its ordinary form
$`\operatorname{Gal}(K_{\mathrm{gen}} / K) \cong \operatorname{Cl}(K) / \operatorname{Cl}(K)^2`.

Both sides are described by the same space of sign patterns on the prime discriminants, and the
isomorphism is the identification of the two descriptions. On the Galois side, an automorphism is
recorded by the signs it puts on the chosen square roots, and fixing the base is exactly having an
even number of sign changes
({forward_lean (ns := TauCeti.Multiquadratic)}`galoisGroupEquivCandidateGenusFieldRelative`). On the
class-group side, a narrow ideal class is recorded by its genus characters, which realize exactly
the sign patterns of product one and separate the classes modulo squares
({name (full := TauCeti.Multiquadratic.mem_range_genusCharFunElementaryTwoQuotientFamilyLinearMap_iff)}`mem_range_genusCharFunElementaryTwoQuotientFamilyLinearMap_iff`
and
{name (full := TauCeti.Multiquadratic.genusCharFunElementaryTwoQuotientFamilyLinearMap_injective)}`genusCharFunElementaryTwoQuotientFamilyLinearMap_injective`).
The two sign spaces coincide, so the two groups do.

The composite is the inverse of the Artin map of $`K_{\mathrm{gen}} / K`: the genus character
$`\chi_P` of the class of a degree-one prime $`\mathfrak{q}` above $`q` is the Legendre symbol
governing the Frobenius of $`q` in $`\mathbb{Q}(\sqrt{P})`
({name (full := TauCeti.Multiquadratic.exists_forall_genusCharFunNarrowClassGroupHom_eq)}`exists_forall_genusCharFunNarrowClassGroupHom_eq`).
That identification with Frobenius elements is not proved here; what is proved is the isomorphism
itself.

See D. A. Cox, _Primes of the Form x² + ny²_, §6.A, and F. Lemmermeyer, *Reciprocity Laws: From
Euler to Eisenstein*, §2.2.

## Main definitions

* {forward}`TauCeti.Multiquadratic.narrowElementaryTwoQuotientEquivRelativeSign`:
  $`\operatorname{Cl}^+(K)/\operatorname{Cl}^+(K)^2` is the space of even-parity sign patterns on
  the prime discriminants of $`\operatorname{disc}(K)`.
* {forward}`TauCeti.Multiquadratic.autCandidateGenusFieldEquivNarrowElementaryTwoQuotient`:
  $`\operatorname{Gal}(K_{\mathrm{gen}}/K) \cong \operatorname{Cl}^+(K)/\operatorname{Cl}^+(K)^2`.
* {forward}`TauCeti.Multiquadratic.autCandidateGenusFieldEquivElementaryTwoQuotient`: for $`d < 0`,
  $`\operatorname{Gal}(K_{\mathrm{gen}}/K) \cong \operatorname{Cl}(K)/\operatorname{Cl}(K)^2`.
-/

public section

open NumberField

namespace TauCeti.Multiquadratic

variable {d : ℤ}

/-! ### The genus characters of the embedded base, in sign coordinates -/

/-- The genus characters of the embedded quadratic base $`\mathbb{Q}(\sqrt{d})`, assembled into a
{lean}`ZMod 2`-linear map into the sign patterns on the prime discriminants of its discriminant.
This is {name}`genusCharFunElementaryTwoQuotientFamilyLinearMap` for the chosen factorization
{lean}`genusPrimeDiscriminants hd`, with the sign group $`\mathbb{Z}^x` written as {lean}`ZMod 2` so
that the target is the one carrying the relative Galois group. -/
noncomputable def candidateGenusFieldBaseGenusCharLinearMap (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    NarrowClassGroup.ElementaryTwoQuotient (candidateGenusFieldBase hd) →ₗ[ZMod 2]
      ({P // P ∈ genusPrimeDiscriminants hd} → ZMod 2) :=
  (LinearEquiv.piCongrRight fun _ => TauCeti.additiveIntUnitsLinearEquiv).toLinearMap ∘ₗ
    genusCharFunElementaryTwoQuotientFamilyLinearMap (genusPrimeDiscriminants_spec hd).1
      (genusPrimeDiscriminants_spec hd).2.1 (genusPrimeDiscriminants_spec hd).2.2
      (minpoly_candidateGenusFieldBaseGen hd hnsq)
      (adjoin_candidateGenusFieldBaseGen_eq_top hd) hd

/-- The sign pattern recorded by the genus characters is the image of the sign vector of
{name}`genusCharFunElementaryTwoQuotientFamilyLinearMap` under the identification of $`\mathbb{Z}^x`
with {lean}`ZMod 2`. -/
theorem candidateGenusFieldBaseGenusCharLinearMap_apply (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ))
    (x : NarrowClassGroup.ElementaryTwoQuotient (candidateGenusFieldBase hd))
    (P : {P // P ∈ genusPrimeDiscriminants hd}) :
    candidateGenusFieldBaseGenusCharLinearMap hd hnsq x P =
      TauCeti.additiveIntUnitsLinearEquiv
        (genusCharFunElementaryTwoQuotientFamilyLinearMap (genusPrimeDiscriminants_spec hd).1
          (genusPrimeDiscriminants_spec hd).2.1 (genusPrimeDiscriminants_spec hd).2.2
          (minpoly_candidateGenusFieldBaseGen hd hnsq)
          (adjoin_candidateGenusFieldBaseGen_eq_top hd) hd x P) :=
  (rfl)

/-- *The genus characters of the base realize exactly the even-parity sign patterns.* -/
theorem range_candidateGenusFieldBaseGenusCharLinearMap (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    LinearMap.range (candidateGenusFieldBaseGenusCharLinearMap hd hnsq) =
      candidateGenusFieldRelativeSignSubmodule hd := by
  refine Submodule.ext fun v => ?_
  rw [mem_candidateGenusFieldRelativeSignSubmodule_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have hsum := (mem_range_genusCharFunElementaryTwoQuotientFamilyLinearMap_iff
      (genusPrimeDiscriminants_spec hd).1 (genusPrimeDiscriminants_spec hd).2.1
      (genusPrimeDiscriminants_spec hd).2.2 (minpoly_candidateGenusFieldBaseGen hd hnsq)
      (adjoin_candidateGenusFieldBaseGen_eq_top hd) hd _).mp ⟨x, rfl⟩
    simp only [candidateGenusFieldBaseGenusCharLinearMap_apply]
    rw [← map_sum, hsum, map_zero]
  · intro hv
    set e := TauCeti.additiveIntUnitsLinearEquiv
    have hsum : ∑ P : {P // P ∈ genusPrimeDiscriminants hd}, e.symm (v P) = 0 := by
      rw [← map_sum, hv, map_zero]
    obtain ⟨x, hx⟩ := (mem_range_genusCharFunElementaryTwoQuotientFamilyLinearMap_iff
      (genusPrimeDiscriminants_spec hd).1 (genusPrimeDiscriminants_spec hd).2.1
      (genusPrimeDiscriminants_spec hd).2.2 (minpoly_candidateGenusFieldBaseGen hd hnsq)
      (adjoin_candidateGenusFieldBaseGen_eq_top hd) hd _).mpr hsum
    refine ⟨x, funext fun P => ?_⟩
    rw [candidateGenusFieldBaseGenusCharLinearMap_apply, congrFun hx P]
    exact e.apply_symm_apply (v P)

/-- *The genus characters of the base separate narrow classes modulo squares.* -/
theorem candidateGenusFieldBaseGenusCharLinearMap_injective (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    Function.Injective (candidateGenusFieldBaseGenusCharLinearMap hd hnsq) :=
  (LinearEquiv.piCongrRight fun _ => TauCeti.additiveIntUnitsLinearEquiv).injective.comp
    (genusCharFunElementaryTwoQuotientFamilyLinearMap_injective
      (genusPrimeDiscriminants_spec hd).1 (genusPrimeDiscriminants_spec hd).2.1
      (genusPrimeDiscriminants_spec hd).2.2 (minpoly_candidateGenusFieldBaseGen hd hnsq)
      (adjoin_candidateGenusFieldBaseGen_eq_top hd) hd)

/-! ### The genus-field isomorphism -/

/-- *$`\operatorname{Cl}^+(K)/\operatorname{Cl}^+(K)^2` is the even-parity sign space.* For
$`K = \mathbb{Q}(\sqrt{d})` the embedded quadratic base of the candidate genus field, the genus
characters identify the maximal elementary-$`2` quotient of the narrow class group with the
$`\mathbb{F}_2`-space of sign patterns of product one on the prime discriminants dividing
$`\operatorname{disc}(K)`. -/
noncomputable def narrowElementaryTwoQuotientEquivRelativeSign (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    NarrowClassGroup.ElementaryTwoQuotient (candidateGenusFieldBase hd) ≃ₗ[ZMod 2]
      ↥(candidateGenusFieldRelativeSignSubmodule hd) :=
  (LinearEquiv.ofInjective _ (candidateGenusFieldBaseGenusCharLinearMap_injective hd hnsq)).trans
    (LinearEquiv.ofEq _ _ (range_candidateGenusFieldBaseGenusCharLinearMap hd hnsq))

/-- The sign vector attached to a narrow class modulo squares is the vector of its genus
characters: {name}`narrowElementaryTwoQuotientEquivRelativeSign` is the genus-character map. -/
theorem narrowElementaryTwoQuotientEquivRelativeSign_apply_coe (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ))
    (x : NarrowClassGroup.ElementaryTwoQuotient (candidateGenusFieldBase hd)) :
    (narrowElementaryTwoQuotientEquivRelativeSign hd hnsq x :
        {P // P ∈ genusPrimeDiscriminants hd} → ZMod 2) =
      candidateGenusFieldBaseGenusCharLinearMap hd hnsq x :=
  (rfl)

/-- *The genus-field isomorphism
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \cong \operatorname{Cl}^+(K)/\operatorname{Cl}^+(K)^2`.*
For a squarefree integer {lean}`d` that is not a rational square, the Galois group of the candidate
genus field over its embedded quadratic base $`K = \mathbb{Q}(\sqrt{d})` is isomorphic to the
maximal elementary-$`2` quotient of the narrow class group of $`K`. Both are the space of
even-parity sign patterns on the prime discriminants dividing $`\operatorname{disc}(K)`: the Galois
group by its sign patterns, the class group by its genus characters.

The map is pinned down coordinate for coordinate on those prime discriminants: it sends an
automorphism $`\sigma` to the unique narrow class modulo squares whose genus characters are the
signs that $`\sigma` puts on the chosen square roots
({forward}`autCandidateGenusFieldEquivNarrowElementaryTwoQuotient_apply` together with
{name}`narrowElementaryTwoQuotientEquivRelativeSign_apply_coe`). Its identification with the inverse
Artin map of $`K_{\mathrm{gen}} / K` is not proved here; see the module docstring. -/
noncomputable def autCandidateGenusFieldEquivNarrowElementaryTwoQuotient (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    (candidateGenusField hd ≃ₐ[candidateGenusFieldBase hd] candidateGenusField hd) ≃*
      Multiplicative
        (NarrowClassGroup.ElementaryTwoQuotient (candidateGenusFieldBase hd)) :=
  (galoisGroupEquivCandidateGenusFieldRelative hd).trans
    (narrowElementaryTwoQuotientEquivRelativeSign hd hnsq).symm.toAddEquiv.toMultiplicative

/-- The genus-field isomorphism sends an automorphism to the narrow class modulo squares that the
genus characters attach to its sign pattern. -/
theorem autCandidateGenusFieldEquivNarrowElementaryTwoQuotient_apply (hd : Squarefree d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ))
    (σ : candidateGenusField hd ≃ₐ[candidateGenusFieldBase hd] candidateGenusField hd) :
    autCandidateGenusFieldEquivNarrowElementaryTwoQuotient hd hnsq σ =
      Multiplicative.ofAdd ((narrowElementaryTwoQuotientEquivRelativeSign hd hnsq).symm
        ⟨candidateGenusFieldRelativeSignPattern hd σ,
          candidateGenusFieldRelativeSignPattern_mem hd σ⟩) := by
  rw [autCandidateGenusFieldEquivNarrowElementaryTwoQuotient, MulEquiv.trans_apply,
    galoisGroupEquivCandidateGenusFieldRelative_apply]
  rfl

/-- *The genus-field isomorphism for an imaginary quadratic field,
$`\operatorname{Gal}(K_{\mathrm{gen}}/K) \cong \operatorname{Cl}(K)/\operatorname{Cl}(K)^2`.* For
$`d < 0` squarefree, the narrow and ordinary class groups of $`K = \mathbb{Q}(\sqrt{d})` agree, so
the genus-field isomorphism takes its classical ordinary form. Here $`K_{\mathrm{gen}}` is the genus
field of $`K` in the full sense
({name (scope := "TauCeti.NumberTheory.Multiquadratic.GenusField")}`TauCeti.Multiquadratic.isGenusField_candidateGenusField`):
unramified over $`K` at every place, including the infinite ones, and abelian over $`\mathbb{Q}`. -/
noncomputable def autCandidateGenusFieldEquivElementaryTwoQuotient (hd : Squarefree d)
    (hneg : d < 0) :
    (candidateGenusField hd ≃ₐ[candidateGenusFieldBase hd] candidateGenusField hd) ≃*
      Multiplicative
        (ClassGroup.ElementaryTwoQuotient (𝓞 (candidateGenusFieldBase hd))) :=
  have hnsq : ¬ IsSquare ((d : ℤ) : ℚ) := fun h =>
    absurd h.nonneg (not_le.mpr (by exact_mod_cast hneg))
  haveI : NumberField.IsTotallyComplex (candidateGenusFieldBase hd) :=
    isTotallyComplex_candidateGenusFieldBase hd hneg
  (autCandidateGenusFieldEquivNarrowElementaryTwoQuotient hd hnsq).trans
    (NarrowClassGroup.toClassGroupElementaryTwoQuotientEquiv
      (candidateGenusFieldBase hd)).toAddEquiv.toMultiplicative

/-- The imaginary genus-field isomorphism is the narrow genus-field isomorphism followed by the
identification of the narrow and ordinary class-group quotients. -/
theorem autCandidateGenusFieldEquivElementaryTwoQuotient_apply (hd : Squarefree d)
    (hneg : d < 0)
    (σ : candidateGenusField hd ≃ₐ[candidateGenusFieldBase hd] candidateGenusField hd) :
    autCandidateGenusFieldEquivElementaryTwoQuotient hd hneg σ =
      let hnsq : ¬ IsSquare ((d : ℤ) : ℚ) := fun h =>
        absurd h.nonneg (not_le.mpr (by exact_mod_cast hneg))
      let _ : NumberField.IsTotallyComplex (candidateGenusFieldBase hd) :=
        isTotallyComplex_candidateGenusFieldBase hd hneg
      (NarrowClassGroup.toClassGroupElementaryTwoQuotientEquiv
        (candidateGenusFieldBase hd)).toAddEquiv.toMultiplicative
          (autCandidateGenusFieldEquivNarrowElementaryTwoQuotient hd hnsq σ) :=
  (rfl)

end TauCeti.Multiquadratic
