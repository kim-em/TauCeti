/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.Topology.Algebra.Group.Generation.ModKer
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.UnitSeparation
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Cyclotomic
import TauCeti.NumberTheory.Padics.PadicInt.Multiplicity
import TauCeti.Topology.Algebra.Group.Generation.PadicCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Separating powers of the cyclotomic character by a generator

Let $`F` be a number field and $`\mathcal{l}` a prime. At an odd $`\mathcal{l}` (and at
$`\mathcal{l} = 2` under a condition on the image of $`\chi_2`), the powers of the
$`\mathcal{l}`-adic cyclotomic character $`\chi_{\mathcal{l}}` can be separated up to a bounded
power of $`\mathcal{l}` by one topological generator $`\gamma` of $`G_F` modulo
$`\ker \chi_{\mathcal{l}}`: given a prime not above $`\mathcal{l}` whose norm $`q` satisfies
$`q^a - 1 \mid N` for the exponents $`a` in question, $`\mathcal{l}^v_{\mathcal{l}}(N)` is a common
multiple of the $`\chi_{\mathcal{l}}(\gamma)^a - 1`
({forward (full := TauCeti.exists_isGeneratorModKer_localCyclotomicCharacter_pow_sub_one_dvd)}`exists_isGeneratorModKer_localCyclotomicCharacter_pow_sub_one_dvd`).
When the degree of $`F` is small compared with $`\mathcal{l}`, the
$`\chi_{\mathcal{l}}(\gamma)^a - 1` are units.

## Provenance

The statement is ported from the source's divisibility lemma for powers of the cyclotomic character
minus one (New.Selmer.exists\_cyclotomicChar\_pow\_sub\_one\_dvd) and its variant with the $`p`-adic
valuation exponent (New.Selmer.exists\_cyclotomicChar\_pow\_sub\_one\_dvd\_pow\_padicValNat) in
[src/New/Congruences/FirstOrder/DenominatorBound.lean][DenominatorBound] of the community Riemann
hypothesis repository https://github.com/leanprover-community/riemann-hypothesis at
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There the field is the CM field of the theta-lift data, $`N`
is the product of the orders of $`\operatorname{GL}_{rt}` over the residue fields at the chosen
places, and the degree condition is $`\mathcal{l} > r^{16}`.

[DenominatorBound]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Congruences/FirstOrder/DenominatorBound.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

namespace TauCeti

open NumberField GaloisRep in
/-- *A generator of $`G_F` modulo $`\ker \chi_{\mathcal{l}}` separating the powers of
$`\chi_{\mathcal{l}}` up to a power of {lean}`ℓ`.* Let {lean}`F` be a number field, {lean}`ℓ` a
prime, {lean}`Q` a nonzero prime of the algebraic integers of $`F^{\mathrm{alg}}` with
$`\mathcal{l} \notin Q`, and $`N \ne 0` with $`q^a - 1 \mid N` for $`0 < a < t`, where $`q` is the
norm of $`Q \cap \mathcal{O} F`. For $`\mathcal{l} = 2`, let the image of $`\chi_2` avoid $`-1` or
meet $`1 + 4\mathbb{Z}_2` trivially. Then there are $`h \le v_{\mathcal{l}}(N)`, with $`h = 0` if
$`(t - 1) [F : \mathbb{Q}] < \mathcal{l} - 1`, and a topological generator $`\gamma` of $`G_F`
modulo $`\ker \chi_{\mathcal{l}}` such that $`\chi_{\mathcal{l}}(\gamma)^a - 1 \mid \mathcal{l}^h`
in $`\mathbb{Z}_{\mathcal{l}}` for $`0 < a < t`. -/
theorem exists_isGeneratorModKer_localCyclotomicCharacter_pow_sub_one_dvd (F : Type*) [Field F]
    [NumberField F] {ℓ N t : ℕ} [Fact ℓ.Prime]
    (hℓ₂ : ℓ = 2 → (-1 : ℤ_[ℓ]ˣ) ∉ (localCyclotomicCharacter ℓ F).range ∨
      (localCyclotomicCharacter ℓ F).range ⊓ unitsPrincipal ℓ 2 = ⊥)
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime] (hQ : Q ≠ ⊥)
    (hℓQ : (ℓ : integralClosure (𝓞 F) (AlgebraicClosure F)) ∉ Q) (hN : N ≠ 0)
    (hdvd : ∀ a : ℕ, 0 < a → a < t → (Ideal.absNorm (Q.under (𝓞 F)) : ℤ) ^ a - 1 ∣ N) :
    ∃ h ≤ multiplicity ℓ N, ((t - 1) * Module.finrank ℚ F < ℓ - 1 → h = 0) ∧
      ∃ γ : Field.absoluteGaloisGroup F, (localCyclotomicCharacter ℓ F).IsGeneratorModKer γ ∧
        ∀ a : ℕ, 0 < a → a < t →
          (localCyclotomicCharacter ℓ F γ : ℤ_[ℓ]) ^ a - 1 ∣ (ℓ : ℤ_[ℓ]) ^ h := by
  obtain ⟨γ, hγ⟩ := (localCyclotomicCharacter ℓ F).exists_isGeneratorModKer
    (localCyclotomicCharacter_continuous ℓ F) hℓ₂
  -- `χ(γ) ^ a - 1` divides `χ(g) ^ a - 1` for every `g`, so one `g` per bound suffices.
  have hgen (a : ℕ) (g : Field.absoluteGaloisGroup F) :
      (localCyclotomicCharacter ℓ F γ : ℤ_[ℓ]) ^ a - 1 ∣
        (localCyclotomicCharacter ℓ F g : ℤ_[ℓ]) ^ a - 1 := by
    simpa only [Units.val_pow_eq_pow_val] using
      hγ.pow_sub_one_dvd (localCyclotomicCharacter_continuous ℓ F) a g
  by_cases hdeg : (t - 1) * Module.finrank ℚ F < ℓ - 1
  · obtain ⟨g, hg⟩ := exists_isUnit_localCyclotomicCharacter_pow_sub_one ℓ F hdeg
    refine ⟨0, Nat.zero_le _, fun _ ↦ rfl, γ, hγ, fun a ha hat ↦ (hgen a g).trans ?_⟩
    rw [pow_zero]
    exact (hg a ha hat).dvd
  -- Otherwise use a Frobenius `σ` at `Q`, whose cyclotomic character is `q`.
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAtIntegralPrime_of_ne_bot Q hQ
  refine ⟨multiplicity ℓ N, le_rfl, fun h ↦ absurd h hdeg, γ, hγ, fun a ha hat ↦
    (hgen a σ).trans (Dvd.dvd.trans ?_
      (PadicInt.associated_natCast_pow_multiplicity hN).dvd)⟩
  rw [coe_localCyclotomicCharacter_eq_absNorm ℓ hσ hℓQ]
  exact_mod_cast map_dvd (Int.castRingHom ℤ_[ℓ]) (hdvd a ha hat)

end TauCeti
