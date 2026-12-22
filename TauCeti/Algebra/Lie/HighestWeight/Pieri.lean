/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Minuscule
public import TauCeti.Algebra.Lie.HighestWeight.RacahSpeiser
import scripts.DocRoles

set_option doc.verso true

/-!
# The minuscule Pieri rule

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over an algebraically
closed field of characteristic zero, $`H` a Cartan subalgebra, and $`b` a base of its root system.
The Racah–Speiser formula is proved in
{module}`TauCeti.Algebra.Lie.HighestWeight.RacahSpeiser`.

When $`\mu` is *minuscule* ($`\operatorname{IsMinuscule}(b, \mu)`), no folding occurs: every
$`w \ne 1` term in the Racah–Speiser sum vanishes
({forward}`TauCeti.genWeightSpace_irreducibleQuotient_sub_dotAction_eq_bot_of_isMinuscule_of_ne_one`).
Indeed, if $`\tau = \nu - w \cdot \lambda` is a weight of $`L(\mu)`, then $`\tau` pairs with every
simple coroot $`\alpha_i^\vee` to an integer $`z \le 1`
({name}`TauCeti.IsMinuscule.le_one_of_apply_coroot_eq_intCast`). Because $`\nu` is dominant
integral, $`\nu + \rho` pairs with $`\alpha_i^\vee` in $`1 + \mathbb{N}`, so the difference
$`w(\lambda + \rho) = w \cdot \lambda + \rho = (\nu + \rho) - \tau` still takes a natural value on
every simple coroot. Since $`\lambda + \rho` is strictly dominant integral,
{name}`TauCeti.eq_one_of_forall_coroot'_smul_eq_natCast_of_forall_coroot'_eq_natCast_add_one` forces
$`w = 1`.

Only the $`w = 1` term therefore survives, and since every weight of a minuscule module has
multiplicity one ({name}`TauCeti.formalCharacter_coeff_irreducibleQuotient_eq_ite_of_isMinuscule`),
the tensor multiplicity is $`1` when $`\nu - \lambda` is a weight of $`L(\mu)` and $`0` otherwise
({forward}`TauCeti.minuscule_pieri`). Dominance of $`\nu` is essential: for $`sl_2` with
$`\lambda = 0` and $`\mu = \omega` the fundamental weight, $`\nu = -\omega` satisfies
$`-\omega - 0 = -\omega` being a weight of $`L(\omega)`, whereas
$`L(0) \otimes L(\omega) \cong L(\omega)` contains no copy of $`L(-\omega)`.

## Main results

* {forward}`TauCeti.genWeightSpace_irreducibleQuotient_sub_dotAction_eq_bot_of_isMinuscule_of_ne_one`:
  for dominant integral $`\lambda`, $`\nu` and minuscule $`\mu`, $`\nu - w \cdot \lambda` is not a
  weight of $`L(\mu)` when $`w \ne 1`, so every $`w \ne 1` term of the Racah–Speiser sum vanishes.
* {forward}`TauCeti.tensorMultiplicity_eq_formalCharacter_coeff_sub_of_isMinuscule`: for dominant
  integral $`\lambda`, $`\nu` and minuscule $`\mu`, the tensor multiplicity $`c^{\nu}_{\lambda\mu}`
  is the weight multiplicity of $`\nu - \lambda` in $`L(\mu)`.
* {forward}`TauCeti.minuscule_pieri`: *the minuscule Pieri rule*, together with
  {forward}`TauCeti.tensorMultiplicity_le_one_of_isMinuscule`,
  {forward}`TauCeti.tensorMultiplicity_eq_one_iff_of_isMinuscule`, and
  {forward}`TauCeti.tensorMultiplicity_eq_zero_iff_of_isMinuscule`.

## References

* N. Bourbaki, _Groupes et algèbres de Lie_, Ch. VIII, §9, Exercise 2 (the Brauer–Klimyk formula
  and its specialization to minuscule weights).
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, Ch. VI, §24,
  Exercise 9.
-/

public section

namespace TauCeti

open LieAlgebra _root_.LieModule Module

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

section MinusculePieri

variable (b : (IsKilling.rootSystem H).Base)

/-- *No nontrivial Weyl-group element contributes to the Racah–Speiser sum when {lean}`mu` is
minuscule*: for dominant integral {lean}`lam` and {lean}`nu`, a minuscule weight {lean}`mu`, and
$`w \ne 1`, the weight $`\nu - w \cdot \lambda` is not a weight of $`L(\mu)`.

If $`\tau = \nu - w \cdot \lambda` were a weight of $`L(\mu)`, it would pair with every simple
coroot $`\alpha_i^\vee` to an integer $`z \le 1`
({name}`TauCeti.IsMinuscule.le_one_of_apply_coroot_eq_intCast`). Since {lean}`nu` is dominant
integral, $`nu + \rho` pairs with $`\alpha_i^\vee` to $`n + 1` with $`n : \mathbb{N}`, so
$`w \bullet (\lambda + \rho) = w \cdot \lambda + \rho = (\nu + \rho) - \tau` takes the natural value
$`n + 1 - z \ge 0` on every simple coroot. Because $`\lambda + \rho` is strictly dominant integral,
{name}`TauCeti.eq_one_of_forall_coroot'_smul_eq_natCast_of_forall_coroot'_eq_natCast_add_one` then
forces $`w = 1`. -/
theorem genWeightSpace_irreducibleQuotient_sub_dotAction_eq_bot_of_isMinuscule_of_ne_one
    {lam mu nu : Dual K H} (hlam : IsDominantIntegral b lam) (hmu : IsMinuscule b mu)
    (hnu : IsDominantIntegral b nu) {w : (IsKilling.rootSystem H).weylGroup} (hw : w ≠ 1) :
    genWeightSpace (irreducibleQuotient b mu)
      ((nu - dotAction (IsKilling.rootSystem H) b w lam : Dual K H) : H → K) = ⊥ := by
  by_contra htau
  set ρ := weylVector (IsKilling.rootSystem H) b
  -- `lam + ρ` is strictly dominant integral
  have hlamρ : ∀ i ∈ b.support, ∃ n : ℕ,
      (IsKilling.rootSystem H).coroot' i (lam + ρ) = (n : K) + 1 := by
    intro i hi
    obtain ⟨n, hn⟩ := isDominantIntegral_iff.mp hlam i hi
    exact ⟨n, by rw [coroot'_add_weylVector (IsKilling.rootSystem H) b hi,
      rootSystem_coroot'_apply, hn]⟩
  -- `w • (lam + ρ) = (nu + ρ) - (nu - w ⬝ lam)` is dominant integral
  have hwlamρ : ∀ i ∈ b.support, ∃ n : ℕ,
      (IsKilling.rootSystem H).coroot' i (w • (lam + ρ)) = (n : K) := by
    intro i hi
    obtain ⟨n, hn⟩ := isDominantIntegral_iff.mp hnu i hi
    obtain ⟨z, ⟨-, hzle⟩, hz⟩ := hmu.exists_int_abs_le_one_apply_coroot htau i
    have hrel : w • (lam + ρ) =
        (nu + ρ) - (nu - dotAction (IsKilling.rootSystem H) b w lam) := by
      rw [← dotAction_add_weylVector]
      abel
    have hval : (IsKilling.rootSystem H).coroot' i (w • (lam + ρ)) =
        (((n : ℤ) + 1 - z : ℤ) : K) := by
      rw [hrel, map_sub, coroot'_add_weylVector (IsKilling.rootSystem H) b hi,
        rootSystem_coroot'_apply, rootSystem_coroot'_apply, hn, hz]
      push_cast
      ring
    refine ⟨((n : ℤ) + 1 - z).toNat, ?_⟩
    rw [hval, ← Int.cast_natCast (R := K), Int.toNat_of_nonneg (by omega)]
  exact hw (eq_one_of_forall_coroot'_smul_eq_natCast_of_forall_coroot'_eq_natCast_add_one
    hlamρ hwlamρ)

/-- *For a minuscule weight {lean}`mu`, the tensor multiplicity $`c^{\nu}_{\lambda\mu}` at dominant
integral {lean}`lam` and {lean}`nu` is the weight multiplicity of {lean}`nu - lam` in $`L(\mu)`.*
All $`w \ne 1` terms in the Racah–Speiser formula vanish by
{name}`TauCeti.genWeightSpace_irreducibleQuotient_sub_dotAction_eq_bot_of_isMinuscule_of_ne_one`,
leaving only the $`w = 1` term. -/
theorem tensorMultiplicity_eq_formalCharacter_coeff_sub_of_isMinuscule
    {lam mu nu : Dual K H} (hlam : IsDominantIntegral b lam) (hmu : IsMinuscule b mu)
    (hnu : IsDominantIntegral b nu) :
    letI := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hmu.isDominantIntegral
    (tensorMultiplicity b lam mu nu : ℤ) =
      (formalCharacter K H (irreducibleQuotient b mu)).coeff (nu - lam) := by
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hmu.isDominantIntegral
  have _ : Finite (IsKilling.rootSystem H).weylGroup :=
    RootPairing.finite_weylGroup (IsKilling.rootSystem H)
  let _ : Fintype (IsKilling.rootSystem H).weylGroup :=
    Fintype.ofFinite (IsKilling.rootSystem H).weylGroup
  rw [tensorMultiplicity_eq_sum_weylSign_mul_formalCharacter_coeff
    b hlam hmu.isDominantIntegral hnu, Finset.sum_eq_single 1]
  · simp
  · intro w _ hw
    rw [formalCharacter_coeff_eq_zero_iff.mpr
      (genWeightSpace_irreducibleQuotient_sub_dotAction_eq_bot_of_isMinuscule_of_ne_one
        b hlam hmu hnu hw), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ 1) h

attribute [local instance] Classical.propDecidable

/-- *The minuscule Pieri rule*: for dominant integral {lean}`lam`, minuscule {lean}`mu`, and
dominant integral {lean}`nu`, the tensor multiplicity of $`L(\nu)` in $`L(\lambda) \otimes L(\mu)`
is $`1` when {lean}`nu - lam` is a weight of $`L(\mu)` and $`0` otherwise.

In particular $`L(\lambda) \otimes L(\mu)` is multiplicity-free, decomposing into the direct sum of
those $`L(\lambda + \tau)` for which $`\tau` is a weight of $`L(\mu)` and $`\lambda + \tau` is
dominant integral. -/
theorem minuscule_pieri {lam mu : Dual K H} (hlam : IsDominantIntegral b lam)
    (hmu : IsMinuscule b mu) (nu : Dual K H) (hnu : IsDominantIntegral b nu) :
    tensorMultiplicity b lam mu nu =
      if genWeightSpace (irreducibleQuotient b mu) ⇑(nu - lam) ≠ ⊥ then 1 else 0 := by
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hmu.isDominantIntegral
  have h := tensorMultiplicity_eq_formalCharacter_coeff_sub_of_isMinuscule b hlam hmu hnu
  rw [formalCharacter_coeff_irreducibleQuotient_eq_ite_of_isMinuscule hmu (nu - lam),
    ← genWeightSpace_ne_bot_iff_mem_orbit
      (isHighestWeightVector_irreducibleQuotientGenerator b mu).genWeightSpace_ne_bot
      (fun _ ↦ hmu.exists_weylGroup_smul_eq) (nu - lam)] at h
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- *A tensor product with a minuscule module is multiplicity-free*: for dominant integral
{lean}`lam` and minuscule {lean}`mu`, every irreducible $`L(\nu)` occurs with multiplicity at most
$`1` in $`L(\lambda) \otimes L(\mu)`. -/
theorem tensorMultiplicity_le_one_of_isMinuscule {lam mu : Dual K H}
    (hlam : IsDominantIntegral b lam) (hmu : IsMinuscule b mu) (nu : Dual K H) :
    tensorMultiplicity b lam mu nu ≤ 1 := by
  by_cases hnu : IsDominantIntegral b nu
  · rw [minuscule_pieri b hlam hmu nu hnu]
    split_ifs <;> omega
  · have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hlam
    have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral hmu.isDominantIntegral
    rw [tensorMultiplicity_def,
      isotypicMultiplicity_irreducibleQuotient_eq_zero_of_not_isDominantIntegral hnu]
    omega

/-- For dominant integral {lean}`lam` and {lean}`nu` and minuscule {lean}`mu`, $`L(\nu)` occurs in
$`L(\lambda) \otimes L(\mu)` with multiplicity $`1` exactly when {lean}`nu - lam` is a weight of
$`L(\mu)`. -/
theorem tensorMultiplicity_eq_one_iff_of_isMinuscule {lam mu nu : Dual K H}
    (hlam : IsDominantIntegral b lam) (hmu : IsMinuscule b mu) (hnu : IsDominantIntegral b nu) :
    tensorMultiplicity b lam mu nu = 1 ↔
      genWeightSpace (irreducibleQuotient b mu) ⇑(nu - lam) ≠ ⊥ := by
  rw [minuscule_pieri b hlam hmu nu hnu]
  split_ifs with h <;> simp [h]

/-- For dominant integral {lean}`lam` and {lean}`nu` and minuscule {lean}`mu`, $`L(\nu)` does not
occur in $`L(\lambda) \otimes L(\mu)` exactly when {lean}`nu - lam` is not a weight of $`L(\mu)`. -/
theorem tensorMultiplicity_eq_zero_iff_of_isMinuscule {lam mu nu : Dual K H}
    (hlam : IsDominantIntegral b lam) (hmu : IsMinuscule b mu) (hnu : IsDominantIntegral b nu) :
    tensorMultiplicity b lam mu nu = 0 ↔
      genWeightSpace (irreducibleQuotient b mu) ⇑(nu - lam) = ⊥ := by
  rw [minuscule_pieri b hlam hmu nu hnu]
  by_cases h : genWeightSpace (irreducibleQuotient b mu) ⇑(nu - lam) = ⊥ <;> simp [h]

end MinusculePieri

end TauCeti
