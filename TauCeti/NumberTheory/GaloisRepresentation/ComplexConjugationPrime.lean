/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification
public import TauCeti.NumberTheory.GaloisRepresentation.Odd
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification.OpenKernel
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Image
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RepresentationTheory.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Primes whose Frobenius is a complex conjugation

Let $`\rho` be a continuous representation of $`G_{\mathbb{Q}}`, $`\mathcal{l}` a positive integer
and $`N` a level. A finite place $`v` of $`\mathbb{Q}`, with norm the rational prime $`r`, is a
_complex-conjugation prime_ for $`\rho`, $`\mathcal{l}` and $`N` if $`r \nmid N \mathcal{l}`,
$`\rho` is unramified at $`r`, and every arithmetic Frobenius at $`r` has the same image as some
complex conjugation $`c` under the joint representation $`(\rho, \chi_{\mathcal{l}})`, where
$`\chi_{\mathcal{l}} : G_{\mathbb{Q}} \to (\mathbb{Z}/\mathcal{l})^x` is the cyclotomic character
mod $`\mathcal{l}`. These are the auxiliary primes of Ribet's proof of level lowering: one raises
the level at such a prime and compares the two resulting character groups.

Since $`\chi_{\mathcal{l}}(c) = -1` and $`\chi_{\ell}(\operatorname{Frob}_r) = r`, the cyclotomic
coordinate says exactly that $`r \equiv -1 (\operatorname{mod}(\mathcal{l}))`
({forward}`TauCeti.ContinuousRep.isComplexConjugationPrime_iff`). The two coordinates must be
matched together: a prime whose Frobenius matches a complex conjugation under $`\rho` alone need not
be $`-1` mod $`\mathcal{l}`. When $`\rho` is odd, $`\rho(c)` has determinant $`-1`, and in rank two
it is traceless, so the same holds for $`\rho(\operatorname{Frob}_r)`.

The condition is stated for every Frobenius at every maximal ideal above $`r` of the integral
closure $`O` of $`\mathcal{O} \mathbb{Q}` in $`\mathbb{Q}^{\mathrm{alg}}`, so it involves no
choices, but one Frobenius suffices to test it
({forward}`TauCeti.ContinuousRep.isComplexConjugationPrime_iff_of_isArithFrobAtIntegralPrime`): at
an unramified place the images of the Frobenius elements under $`\rho` are conjugate, the complex
conjugations form one conjugacy class, and $`\chi_{\mathcal{l}}` takes the value $`r` on every
Frobenius.

When $`\rho` has open kernel (for instance, when $`M` is discrete and finite over $`A`) and
$`N \ne 0`, the joint representation factors through a finite Galois extension of $`\mathbb{Q}`, and
the Chebotarev density theorem gives infinitely many complex-conjugation primes
({forward}`TauCeti.ContinuousRep.infinite_setOf_isComplexConjugationPrime`).

## Main definitions

* {forward}`TauCeti.ContinuousRep.IsComplexConjugationPrime` of $`ρ`, $`ℓ`, $`N` and $`v`:
  $`v \nmid N \mathcal{l}`, $`\rho` is unramified at $`v`, and each Frobenius at $`v` has the image
  of a complex conjugation under $`(\rho, \chi_{\mathcal{l}})`.

## Main results

* {forward}`TauCeti.ContinuousRep.isComplexConjugationPrime_iff`: the cyclotomic coordinate of the
  condition is the congruence $`r \equiv -1 (\operatorname{mod}(\mathcal{l}))`.
* {forward}`TauCeti.ContinuousRep.isComplexConjugationPrime_iff_of_isArithFrobAtIntegralPrime`: the
  condition can be tested on a single Frobenius.
* {forward}`TauCeti.ContinuousRep.IsComplexConjugationPrime.natCast_absNorm_eq_neg_one`:
  $`r \equiv -1 (\operatorname{mod}(\mathcal{l}))`.
* {forward}`TauCeti.ContinuousRep.IsComplexConjugationPrime.det_eq_neg_one`,
  {forward}`TauCeti.ContinuousRep.IsComplexConjugationPrime.trace_eq_zero`: for odd $`\rho`, the
  Frobenius has determinant $`-1`, and in rank two trace $`0`.
* {forward}`TauCeti.ContinuousRep.isComplexConjugationPrime_iff_of_ker_eq`,
  {forward}`TauCeti.ContinuousRep.Iso.isComplexConjugationPrime_iff`: the condition depends only on
  the kernel of $`\rho`, in particular only on its isomorphism class.
* {forward}`TauCeti.ContinuousRep.IsComplexConjugationPrime.baseChange`,
  {forward}`TauCeti.ContinuousRep.isComplexConjugationPrime_baseChange_iff`: extension of
  coefficients preserves the condition, and a faithful extension of a flat module also reflects it.
* {forward}`TauCeti.ContinuousRep.infinite_setOf_isComplexConjugationPrime`: for $`\rho` with open
  kernel and $`N \ne 0`, there are infinitely many complex-conjugation primes.

## References

* K. A. Ribet, _Report on mod ℓ representations of Gal(Q-bar/Q)_, Motives (Seattle, 1991),
  Proc. Sympos. Pure Math. 55, Part 2, 639–676, §7, the choice of the auxiliary prime before (7.1).
-/

public section

open NumberField IsDedekindDomain
open scoped TensorProduct

namespace TauCeti.ContinuousRep

open GaloisRep (IsComplexConjugation IsArithFrobAtIntegralPrime)

section Defs

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [TopologicalSpace M]

/-- A finite place {lean}`v` of $`\mathbb{Q}` is a *complex-conjugation prime* for {lean}`ρ`,
{lean}`ℓ` and {lean}`N` if its norm does not divide $`N \mathcal{l}`, {lean}`ρ` is unramified at
{lean}`v`, and every arithmetic Frobenius $`\sigma` at every maximal ideal above {lean}`v` of the
integral closure $`O` of {lean}`𝓞 ℚ` in $`\mathbb{Q}^{\mathrm{alg}}` has the same image as some
complex conjugation $`c` under both {lean}`ρ` and the cyclotomic character mod {lean}`ℓ`. These are
the auxiliary primes in Ribet's proof of level lowering. -/
def IsComplexConjugationPrime (ρ : ContinuousRep (Field.absoluteGaloisGroup ℚ) A M) (ℓ N : ℕ)
    [NeZero ℓ] (v : HeightOneSpectrum (𝓞 ℚ)) : Prop :=
  ¬Ideal.absNorm v.asIdeal ∣ N * ℓ ∧ ρ.IsUnramifiedAt v ∧
    ∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
      Q.under (𝓞 ℚ) = v.asIdeal → ∀ σ, IsArithFrobAtIntegralPrime σ Q →
        ∃ c, IsComplexConjugation Rat.infinitePlace c ∧ ρ σ = ρ c ∧
          localModularCyclotomicCharacter ℚ ℓ σ = localModularCyclotomicCharacter ℚ ℓ c

variable {ρ : ContinuousRep (Field.absoluteGaloisGroup ℚ) A M} {ℓ N : ℕ} [NeZero ℓ]
  {v : HeightOneSpectrum (𝓞 ℚ)}

/-- Unfolding lemma for {name}`IsComplexConjugationPrime`. -/
theorem isComplexConjugationPrime_def :
    ρ.IsComplexConjugationPrime ℓ N v ↔ ¬Ideal.absNorm v.asIdeal ∣ N * ℓ ∧ ρ.IsUnramifiedAt v ∧
      ∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
        Q.under (𝓞 ℚ) = v.asIdeal → ∀ σ, IsArithFrobAtIntegralPrime σ Q →
          ∃ c, IsComplexConjugation Rat.infinitePlace c ∧ ρ σ = ρ c ∧
            localModularCyclotomicCharacter ℚ ℓ σ = localModularCyclotomicCharacter ℚ ℓ c :=
  Iff.rfl

/-- The norm of a complex-conjugation prime does not divide $`N \mathcal{l}`. -/
theorem IsComplexConjugationPrime.not_dvd (h : ρ.IsComplexConjugationPrime ℓ N v) :
    ¬Ideal.absNorm v.asIdeal ∣ N * ℓ :=
  h.1

/-- A representation is unramified at its complex-conjugation primes. -/
theorem IsComplexConjugationPrime.isUnramifiedAt (h : ρ.IsComplexConjugationPrime ℓ N v) :
    ρ.IsUnramifiedAt v :=
  h.2.1

/-- At a complex-conjugation prime, every arithmetic Frobenius {lean}`σ` at a maximal ideal above
{lean}`v` of the integral closure $`O` of {lean}`𝓞 ℚ` in $`\mathbb{Q}^{\mathrm{alg}}` has the same
image as some complex conjugation $`c` under both {lean}`ρ` and the cyclotomic character mod
{lean}`ℓ`. -/
theorem IsComplexConjugationPrime.exists_isComplexConjugation
    (h : ρ.IsComplexConjugationPrime ℓ N v)
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQ : Q.IsMaximal)
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ∃ c, IsComplexConjugation Rat.infinitePlace c ∧ ρ σ = ρ c ∧
      localModularCyclotomicCharacter ℚ ℓ σ = localModularCyclotomicCharacter ℚ ℓ c :=
  h.2.2 Q hQ hQv σ hσ

/-- *The cyclotomic coordinate is the congruence $`r \equiv -1 (\operatorname{mod}(\mathcal{l}))`.*
A finite place {lean}`v` of $`\mathbb{Q}` of norm $`r` is a complex-conjugation prime exactly when
$`r \nmid N \mathcal{l}`, {lean}`ρ` is unramified at {lean}`v`,
$`r \equiv -1 (\operatorname{mod}(\mathcal{l}))`, and every Frobenius at {lean}`v` has the image
under {lean}`ρ` of a complex conjugation. -/
theorem isComplexConjugationPrime_iff :
    ρ.IsComplexConjugationPrime ℓ N v ↔ ¬Ideal.absNorm v.asIdeal ∣ N * ℓ ∧
      ρ.IsUnramifiedAt v ∧ (Ideal.absNorm v.asIdeal : ZMod ℓ) = -1 ∧
        ∀ Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ)), Q.IsMaximal →
          Q.under (𝓞 ℚ) = v.asIdeal → ∀ σ, IsArithFrobAtIntegralPrime σ Q →
            ∃ c, IsComplexConjugation Rat.infinitePlace c ∧ ρ σ = ρ c := by
  -- The cyclotomic character is `r` at every Frobenius and `-1` at every complex conjugation.
  have key (hv : ¬Ideal.absNorm v.asIdeal ∣ N * ℓ)
      {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
      {σ c : Field.absoluteGaloisGroup ℚ} (hσ : IsArithFrobAtIntegralPrime σ Q)
      (hc : IsComplexConjugation Rat.infinitePlace c) :
      localModularCyclotomicCharacter ℚ ℓ σ = localModularCyclotomicCharacter ℚ ℓ c ↔
        (Ideal.absNorm v.asIdeal : ZMod ℓ) = -1 := by
    rw [hc.localModularCyclotomicCharacter_eq_neg_one ℓ, Units.ext_iff,
      GaloisRep.localModularCyclotomicCharacter_eq_absNorm_of_under_eq ℓ hQv
        (fun h ↦ hv (h.mul_left N)) hσ, Units.val_neg, Units.val_one]
  refine ⟨fun ⟨hv, hρ, h⟩ ↦ ⟨hv, hρ, ?_, fun Q hQ hQv σ hσ ↦ ?_⟩,
    fun ⟨hv, hρ, hr, h⟩ ↦ ⟨hv, hρ, fun Q hQ hQv σ hσ ↦ ?_⟩⟩
  · obtain ⟨Q, _, hQv, σ, hσ⟩ := GaloisRep.exists_prime_and_isArithFrobAtIntegralPrime v.asIdeal
    have hQ : Q.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (hQv ▸ v.isMaximal)
    obtain ⟨c, hc, -, hχ⟩ := h Q hQ hQv σ hσ
    exact (key hv hQv hσ hc).1 hχ
  · obtain ⟨c, hc, hρc, -⟩ := h Q hQ hQv σ hσ
    exact ⟨c, hc, hρc⟩
  · obtain ⟨c, hc, hρc⟩ := h Q hQ hQv σ hσ
    exact ⟨c, hc, hρc, (key hv hQv hσ hc).2 hr⟩

/-- *The congruence of a complex-conjugation prime*: its norm $`r` satisfies
$`r \equiv -1 (\operatorname{mod}(\mathcal{l}))`. -/
theorem IsComplexConjugationPrime.natCast_absNorm_eq_neg_one
    (h : ρ.IsComplexConjugationPrime ℓ N v) : (Ideal.absNorm v.asIdeal : ZMod ℓ) = -1 :=
  (isComplexConjugationPrime_iff.1 h).2.2.1

/-- *One Frobenius suffices.* Let {lean}`σ` be an arithmetic Frobenius at a maximal ideal {lean}`Q`
above {lean}`v` of the integral closure $`O` of {lean}`𝓞 ℚ` in $`\mathbb{Q}^{\mathrm{alg}}`. Then
{lean}`v` is a complex-conjugation prime exactly when $`v \nmid N \mathcal{l}`, {lean}`ρ` is
unramified at {lean}`v`, and {lean}`σ` has the image of a complex conjugation under {lean}`ρ` and
the cyclotomic character mod {lean}`ℓ`. -/
theorem isComplexConjugationPrime_iff_of_isArithFrobAtIntegralPrime
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQ : Q.IsMaximal)
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ρ.IsComplexConjugationPrime ℓ N v ↔ ¬Ideal.absNorm v.asIdeal ∣ N * ℓ ∧
      ρ.IsUnramifiedAt v ∧ ∃ c, IsComplexConjugation Rat.infinitePlace c ∧ ρ σ = ρ c ∧
        localModularCyclotomicCharacter ℚ ℓ σ = localModularCyclotomicCharacter ℚ ℓ c := by
  refine ⟨fun ⟨hv, hρ, h⟩ ↦ ⟨hv, hρ, h Q hQ hQv σ hσ⟩,
    fun ⟨hv, hρ, c, hc, hρc, hχc⟩ ↦ ⟨hv, hρ, fun Q' hQ' hQ'v σ' hσ' ↦ ?_⟩⟩
  -- The images of `σ'` and of a conjugate `τ σ τ⁻¹` agree; take the conjugate `τ c τ⁻¹` of `c`.
  obtain ⟨τ, hτ⟩ := hρ.exists_apply_eq_conj hQ hQ' hQv hQ'v hσ hσ'
  refine ⟨τ * c * τ⁻¹, by simpa using hc.inv_mul_mul τ⁻¹, ?_, ?_⟩
  · rw [hτ, map_mul, map_mul, hρc, ← map_mul, ← map_mul]
  · have hℓ : ¬Ideal.absNorm v.asIdeal ∣ ℓ := fun h ↦ hv (h.mul_left N)
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, ← hχc, Units.ext_iff,
      GaloisRep.localModularCyclotomicCharacter_eq_absNorm_of_under_eq ℓ hQ'v hℓ hσ',
      GaloisRep.localModularCyclotomicCharacter_eq_absNorm_of_under_eq ℓ hQv hℓ hσ]

/-- *Complex-conjugation primes depend only on the kernel.* If two representations of
$`G_{\mathbb{Q}}`, possibly over different coefficients, have the same kernel, they have the same
complex-conjugation primes. -/
theorem isComplexConjugationPrime_iff_of_ker_eq {B M' : Type*} [Semiring B] [AddCommMonoid M']
    [Module B M'] [TopologicalSpace M'] {ρ' : ContinuousRep (Field.absoluteGaloisGroup ℚ) B M'}
    (hker : ρ.toRepresentation.ker = ρ'.toRepresentation.ker) :
    ρ.IsComplexConjugationPrime ℓ N v ↔ ρ'.IsComplexConjugationPrime ℓ N v := by
  have key (σ c : Field.absoluteGaloisGroup ℚ) : ρ σ = ρ c ↔ ρ' σ = ρ' c := by
    rw [← coe_toRepresentation, ← coe_toRepresentation, MonoidHom.eq_iff, hker,
      ← MonoidHom.eq_iff]
  have hram : ρ.IsUnramifiedAt v ↔ ρ'.IsUnramifiedAt v :=
    ⟨fun h ↦ h.of_ker_le hker.le, fun h ↦ h.of_ker_le hker.ge⟩
  simp only [isComplexConjugationPrime_def, hram, key]

/-- *Complex-conjugation primes depend only on the isomorphism class.* -/
theorem Iso.isComplexConjugationPrime_iff {M' : Type*} [AddCommMonoid M'] [Module A M']
    [TopologicalSpace M'] {ρ' : ContinuousRep (Field.absoluteGaloisGroup ℚ) A M'}
    (e : Iso ρ ρ') : ρ.IsComplexConjugationPrime ℓ N v ↔ ρ'.IsComplexConjugationPrime ℓ N v :=
  isComplexConjugationPrime_iff_of_ker_eq e.toRepresentationEquiv.ker_eq

end Defs

section BaseChange

variable {A M : Type*} [CommSemiring A] [TopologicalSpace A] [AddCommMonoid M] [Module A M]
  [TopologicalSpace M] [IsModuleTopology A M] [Module.Finite A M] (B : Type*) [Ring B]
  [TopologicalSpace B] [IsTopologicalSemiring B] [Algebra A B] [ContinuousSMul A B]
  [TopologicalSpace (B ⊗[A] M)] [IsModuleTopology B (B ⊗[A] M)]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup ℚ) A M} {ℓ N : ℕ} [NeZero ℓ]
  {v : HeightOneSpectrum (𝓞 ℚ)}

/-- *Extension of scalars preserves complex-conjugation primes.* -/
theorem IsComplexConjugationPrime.baseChange (h : ρ.IsComplexConjugationPrime ℓ N v) :
    (ρ.baseChange B).IsComplexConjugationPrime ℓ N v := by
  refine ⟨h.not_dvd, h.isUnramifiedAt.baseChange B, fun Q hQ hQv σ hσ ↦ ?_⟩
  obtain ⟨c, hc, hρc, hχc⟩ := h.exists_isComplexConjugation hQ hQv hσ
  exact ⟨c, hc, by rw [baseChange_apply, baseChange_apply, hρc], hχc⟩

/-- *Faithful extension of scalars preserves and reflects complex-conjugation primes*: for a flat
module {lean}`M` and a faithful algebra {lean}`B`, such as an extension of coefficient fields,
$`B \otimes \rho` has the same kernel as {lean}`ρ`. -/
@[simp]
theorem isComplexConjugationPrime_baseChange_iff [FaithfulSMul A B] [Module.Flat A M] :
    (ρ.baseChange B).IsComplexConjugationPrime ℓ N v ↔ ρ.IsComplexConjugationPrime ℓ N v :=
  isComplexConjugationPrime_iff_of_ker_eq
    (by rw [toRepresentation_baseChange, Representation.ker_baseChange])

end BaseChange

section Odd

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [Module.Finite A M] [Module.Projective A M] {ρ : ContinuousRep (Field.absoluteGaloisGroup ℚ) A M}
  {ℓ N : ℕ} [NeZero ℓ] {v : HeightOneSpectrum (𝓞 ℚ)}
  {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} {σ : Field.absoluteGaloisGroup ℚ}

/-- *Frobenius at a complex-conjugation prime of an odd representation has determinant $`-1`.* -/
theorem IsComplexConjugationPrime.det_eq_neg_one
    (h : ρ.IsComplexConjugationPrime ℓ N v) (hρ : ρ.IsOddAt Rat.infinitePlace) (hQ : Q.IsMaximal)
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hσ : IsArithFrobAtIntegralPrime σ Q) :
    ρ.det σ = -1 := by
  obtain ⟨c, hc, hρc, -⟩ := h.exists_isComplexConjugation hQ hQv hσ
  rw [← Units.val_inj, coe_det_apply, hρc, ← coe_det_apply, (isOddAt_iff_det_eq_neg_one hc).1 hρ]

/-- *Frobenius at a complex-conjugation prime of an odd representation on a free module has
linear determinant $`-1`.* -/
theorem IsComplexConjugationPrime.linearMap_det_eq_neg_one [Module.Free A M]
    (h : ρ.IsComplexConjugationPrime ℓ N v) (hρ : ρ.IsOddAt Rat.infinitePlace) (hQ : Q.IsMaximal)
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hσ : IsArithFrobAtIntegralPrime σ Q) :
    LinearMap.det (ρ σ) = -1 := by
  rw [← coe_det_apply_eq_linearMap_det, h.det_eq_neg_one hρ hQ hQv hσ, Units.val_neg,
    Units.val_one]

/-- *Frobenius at a complex-conjugation prime of an odd representation of rank two is
traceless.* -/
theorem IsComplexConjugationPrime.trace_eq_zero [Nontrivial A] [Module.Free A M]
    (hdim : Module.finrank A M = 2)
    (h : ρ.IsComplexConjugationPrime ℓ N v) (hρ : ρ.IsOddAt Rat.infinitePlace) (hQ : Q.IsMaximal)
    (hQv : Q.under (𝓞 ℚ) = v.asIdeal) (hσ : IsArithFrobAtIntegralPrime σ Q) :
    LinearMap.trace A M (ρ σ) = 0 := by
  obtain ⟨c, hc, hρc, -⟩ := h.exists_isComplexConjugation hQ hQv hσ
  rw [hρc]
  exact (isOddAt_iff_trace_eq_zero hdim).1 hρ c hc

end Odd

section Chebotarev

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  {ρ : ContinuousRep (Field.absoluteGaloisGroup ℚ) A M} (ℓ N : ℕ) [NeZero ℓ] [NeZero N]

/-- *There are infinitely many complex-conjugation primes* for a representation {lean}`ρ` with open
kernel, and for $`N \ne 0`. The joint representation $`(\rho, \chi_{\mathcal{l}})` factors through a
finite Galois extension of $`\mathbb{Q}`, and the Chebotarev density theorem gives infinitely many
primes whose Frobenius has the image of a complex conjugation. A representation on a discrete
module, finite over its coefficients, has open kernel by
{name (scope := "TauCeti.RepresentationTheory.GaloisLattice.FiniteQuotient")}`Representation.isOpen_ker_of_finite`.
-/
theorem infinite_setOf_isComplexConjugationPrime
    (hker : IsOpen (ρ.toRepresentation.ker : Set (Field.absoluteGaloisGroup ℚ))) :
    {v : HeightOneSpectrum (𝓞 ℚ) | ρ.IsComplexConjugationPrime ℓ N v}.Infinite := by
  -- The places that are ramified for `ρ` or divide `N ℓ` form a finite set.
  have hS : (ρ.ramificationSet ∪ {v | Ideal.absNorm v.asIdeal ∣ N * ℓ}).Finite := by
    refine (finite_ramificationSet_of_isOpen_ker hker).union
      (((N * ℓ).divisors.finite_toSet.preimage
        Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).subset fun v hv ↦ ?_)
    exact Nat.mem_divisors.2 ⟨hv, mul_ne_zero (NeZero.ne N) (NeZero.ne ℓ)⟩
  have hPl := (NumberField.Set.hasDirichletDensity_of_finite hS).compl
  rw [sub_zero] at hPl
  -- The joint representation `(ρ, χ_ℓ)`, valued in a discrete group.
  let H := (M →ₗ[A] M)ˣ × (ZMod ℓ)ˣ
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  let φ : Field.absoluteGaloisGroup ℚ →* H :=
    ρ.toRepresentation.toHomUnits.prod (localModularCyclotomicCharacter ℚ ℓ)
  have hφ : Continuous φ := by
    refine φ.continuous_of_isOpen_ker ?_
    rw [MonoidHom.ker_prod, MonoidHom.ker_toHomUnits, Subgroup.coe_inf]
    exact hker.inter (isOpen_ker_localModularCyclotomicCharacter ℚ ℓ)
  obtain ⟨c, hc⟩ := GaloisRep.exists_isComplexConjugation Rat.isReal_infinitePlace
  refine (GaloisRep.infinite_setOf_forall_apply_eq hφ hPl c).mono ?_
  rintro v ⟨hvS, Q, hQ, hQv, hφQ⟩
  simp only [Set.mem_compl_iff, Set.mem_union, mem_ramificationSet_iff, Set.mem_ofPred_eq,
    not_or, not_not] at hvS
  have := hQ.isPrime
  have hQ0 : Q ≠ ⊥ := fun h ↦ v.ne_bot (by rw [← hQv, h, Ideal.under_bot])
  obtain ⟨σ, hσ⟩ := GaloisRep.exists_isArithFrobAtIntegralPrime_of_ne_bot Q hQ0
  -- Split `φ σ = φ c` into its `ρ` and `χ_ℓ` coordinates.
  have hφσ : φ σ = φ c := hφQ σ hσ
  simp only [φ, H, MonoidHom.prod_apply, Prod.ext_iff, Units.ext_iff, MonoidHom.coe_toHomUnits,
    coe_toRepresentation] at hφσ
  exact (isComplexConjugationPrime_iff_of_isArithFrobAtIntegralPrime hQ hQv hσ).2
    ⟨hvS.2, hvS.1, c, hc, hφσ.1, Units.ext hφσ.2⟩

end Chebotarev

end TauCeti.ContinuousRep
