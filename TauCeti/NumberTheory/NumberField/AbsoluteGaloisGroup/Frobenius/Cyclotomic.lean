/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclotomic characters at Frobenius elements

Let $`F` be a number field, $`O` the integral closure of $`\mathcal{O} F` in $`F^{\mathrm{alg}}` and
$`Q` an ideal of $`O` not containing $`N`. An arithmetic Frobenius $`\sigma \in G_F` at $`Q` acts on
the $`N`-th roots of unity, which are integral, as $`\zeta \mapsto \zeta^q` with $`q` the norm of
$`Q \cap \mathcal{O} F` (Mathlib's {name}`AlgHom.IsArithFrobAt.apply_of_pow_eq_one`). Hence the
cyclotomic character mod $`N` takes the value $`q \bmod N` at $`\sigma`. Over $`\mathbb{Q}` this
says $`\chi_N(\operatorname{Frob}_p) = p \bmod N`. In the same way, for a prime $`\mathcal{l}`
outside a prime $`Q`, the $`\mathcal{l}`-adic cyclotomic character takes the value $`q` at
$`\sigma`.

## Main results

* {forward}`TauCeti.GaloisRep.IsArithFrobAtIntegralPrime.apply_eq_pow_absNorm_of_pow_eq_one`:
  $`\sigma \zeta = \zeta^q` for an arithmetic Frobenius $`\sigma` at $`Q` and an $`n`-th root of
  unity $`\zeta` with $`n \notin Q`.
* {forward}`TauCeti.GaloisRep.localModularCyclotomicCharacter_eq_absNorm`:
  $`\chi_N(\sigma) = N(Q \cap \mathcal{O} F) \bmod N` for an arithmetic Frobenius $`\sigma` at $`Q`
  with $`N \notin Q`.
* {forward}`TauCeti.GaloisRep.localModularCyclotomicCharacter_eq_absNorm_of_under_eq`: over
  $`\mathbb{Q}`, $`\chi_N(\sigma) = p \bmod N` for an arithmetic Frobenius $`\sigma` at a prime
  above $`p` with $`p \nmid N`.
* {forward}`TauCeti.GaloisRep.coe_localCyclotomicCharacter_eq_absNorm`:
  $`\chi_{\mathcal{l}}(\sigma) = N(Q \cap \mathcal{O} F)` in $`\mathbb{Z}_{\mathcal{l}}` for an
  arithmetic Frobenius $`\sigma` at a prime $`Q` with $`\mathcal{l} \notin Q`.
-/

public section

open NumberField

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] [NumberField F] (N : ℕ) [NeZero N]
  {σ : Field.absoluteGaloisGroup F} {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))}

/-- An arithmetic Frobenius $`\sigma \in G_F` at an ideal {lean}`Q` of $`O` raises every
{lean}`n`-th root of unity of $`F^{\mathrm{alg}}` with $`n \notin Q` to the power
$`N(Q \cap \mathcal{O} F)`: the root is an algebraic integer, on which {lean}`σ` acts as the
Frobenius of {lean}`Q` (Mathlib's {name}`AlgHom.IsArithFrobAt.apply_of_pow_eq_one`). -/
theorem IsArithFrobAtIntegralPrime.apply_eq_pow_absNorm_of_pow_eq_one
    (hσ : IsArithFrobAtIntegralPrime σ Q) {n : ℕ}
    (hn : (n : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) {t : AlgebraicClosure F}
    (ht : t ^ n = 1) :
    DFunLike.coe (F := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ t =
      t ^ Ideal.absNorm (Q.under (𝓞 F)) := by
  have hn₀ : 0 < n := Nat.pos_of_ne_zero <| by rintro rfl; exact hn (by simp)
  let x : integralClosure (𝓞 F) (AlgebraicClosure F) :=
    ⟨t, IsIntegral.of_pow hn₀ (ht ▸ isIntegral_one)⟩
  have hx : x ^ n = 1 := Subtype.ext (by simpa using ht)
  have hσx := congrArg Subtype.val
    ((isArithFrobAtIntegralPrime_iff.mp hσ).apply_of_pow_eq_one hx hn)
  have : Infinite (𝓞 F) := .of_injective _ Nat.cast_injective
  rwa [AlgEquiv.toAlgHom_apply, coe_toIntegralClosure_apply, SubmonoidClass.coe_pow,
    ← Ideal.absNorm_eq_natCard] at hσx

/-- *The cyclotomic character mod {lean}`N` at a Frobenius element.* If $`\sigma \in G_F` is an
arithmetic Frobenius at an ideal {lean}`Q` of $`O` with $`N \notin Q`, then $`\chi_N(\sigma)` is the
norm of $`Q \cap \mathcal{O} F` mod {lean}`N`. -/
theorem localModularCyclotomicCharacter_eq_absNorm (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hN : (N : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) :
    (localModularCyclotomicCharacter F N σ : ZMod N) = Ideal.absNorm (Q.under (𝓞 F)) := by
  refine (localModularCyclotomicCharacter_unique F N σ fun ζ hζ ↦ ?_).symm
  have hζN : (ζ : AlgebraicClosure F) ^ N = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity N ζ).mp hζ, Units.val_one]
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hζN]
  exact hσ.apply_eq_pow_absNorm_of_pow_eq_one hN hζN

/-- *$`\chi_N(\operatorname{Frob}_p) = p \bmod N`.* At an ideal {lean}`Q` of $`O` above a place
{lean}`v` of $`\mathbb{Q}` whose rational prime $`p = N(v)` does not divide {lean}`N`, every
arithmetic Frobenius {lean}`σ` has $`\chi_N(\sigma) = p \bmod N`. -/
theorem localModularCyclotomicCharacter_eq_absNorm_of_under_eq
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)}
    {Q : Ideal (integralClosure (𝓞 ℚ) (AlgebraicClosure ℚ))} (hQv : Q.under (𝓞 ℚ) = v.asIdeal)
    (hv : ¬Ideal.absNorm v.asIdeal ∣ N) {σ : Field.absoluteGaloisGroup ℚ}
    (hσ : IsArithFrobAtIntegralPrime σ Q) :
    (localModularCyclotomicCharacter ℚ N σ : ZMod N) = Ideal.absNorm v.asIdeal := by
  rw [localModularCyclotomicCharacter_eq_absNorm N hσ
    (Rat.HeightOneSpectrum.natCast_notMem_of_under_eq hQv hv), hQv]

omit [NeZero N] in
/-- *The {lean}`ℓ`-adic cyclotomic character at a Frobenius element.* If $`\sigma \in G_F` is an
arithmetic Frobenius at a prime {lean}`Q` of $`O` with $`\mathcal{l} \notin Q`, then
$`\chi_{\mathcal{l}}(\sigma)` is the norm of $`Q \cap \mathcal{O} F`. -/
theorem coe_localCyclotomicCharacter_eq_absNorm (ℓ : ℕ) [Fact ℓ.Prime] [Q.IsPrime]
    (hσ : IsArithFrobAtIntegralPrime σ Q)
    (hℓ : (ℓ : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) :
    (localCyclotomicCharacter ℓ F σ : ℤ_[ℓ]) = Ideal.absNorm (Q.under (𝓞 F)) := by
  rw [localCyclotomicCharacter_apply]
  refine coe_cyclotomicCharacter_eq_natCast ℓ fun n t ht ↦
    hσ.apply_eq_pow_absNorm_of_pow_eq_one ?_ ht
  rw [Nat.cast_pow]
  exact fun h ↦ hℓ (‹Q.IsPrime›.mem_of_pow_mem n h)

end TauCeti.GaloisRep
