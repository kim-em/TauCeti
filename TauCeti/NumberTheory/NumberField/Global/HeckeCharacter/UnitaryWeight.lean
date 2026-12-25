/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Weight
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Primitive
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Conductor
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import scripts.DocRoles

set_option doc.verso true

/-!
# The primitive unitary ideal weight of a Hecke character

Every Hecke character $`\chi` of a number field $`K` decomposes as
$`\chi = \chi_u \cdot \|\cdot\|^{\sigma}` into its unitary part $`\chi_u` and a real power of the
idele class norm
({name (full := TauCeti.GlobalNumberFields.HeckeCharacter.unitaryPart_mul_normPow_shift)}`HeckeCharacter.unitaryPart_mul_normPow_shift`).
Since the norm character $`\|\cdot\|^s` is trivial on the local integral units $`\mathcal{O}_v^x` at
every finite place $`v`
({name (full := TauCeti.GlobalNumberFields.HeckeCharacter.conductorExponent_normPow)}`HeckeCharacter.conductorExponent_normPow`),
twisting by it does not alter local ramification: $`\chi_u` and $`\chi` have the same conductor
exponents and the same finite conductor
({name (full := TauCeti.GlobalNumberFields.HeckeCharacter.finiteConductor_unitaryPart)}`HeckeCharacter.finiteConductor_unitaryPart`).

Evaluating the canonical ideal character of $`\chi_u`
({name (full := TauCeti.GlobalNumberFields.HeckeCharacter.idealCharacter)}`HeckeCharacter.idealCharacter`)
on the integral ideals prime to $`\operatorname{finiteConductor}(\chi)` and extending by zero on all
ideals meeting $`\operatorname{finiteConductor}(\chi)` produces a completely multiplicative unitary
ideal weight
{forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.unitaryIdealWeight)}`HeckeCharacter.unitaryIdealWeight`.
Its bad primes are precisely the prime divisors of $`\operatorname{finiteConductor}(\chi)`, and at
every unramified prime $`v` not dividing
{name (full := TauCeti.GlobalNumberFields.HeckeCharacter.finiteConductor)}`HeckeCharacter.finiteConductor`
of $`\chi` its value is the local component of $`\chi_u` at any uniformizer of $`K_v`.

For a character factoring through a ray class group at a modulus $`\mathfrak{m}`, the ray-class
ideal weight at $`\mathfrak{m}`
({name (full := TauCeti.GlobalNumberFields.HeckeCharacter.toUnitaryIdealWeightAt)}`HeckeCharacter.toUnitaryIdealWeightAt`)
is obtained from $`\operatorname{unitaryIdealWeight}(\chi)` by restricting away from the primes of
$`\mathfrak{m}`; when the ray class character is primitive, the two weights coincide on the nose.

## Main definitions

* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.unitaryIdealWeight`: the canonical unitary
  ideal weight of $`\operatorname{unitaryPart}(\chi)` away from
  $`\operatorname{finiteConductor}(\chi)`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.unitaryIdealWeight_apply_prime`: at a prime
  outside the finite conductor, the unitary ideal weight equals the local component of
  $`\operatorname{unitaryPart}(\chi)` on any uniformizer.
* {forward}`TauCeti.GlobalNumberFields.HeckeCharacter.toUnitaryIdealWeightAt_eq_restrictAway`: the
  weight of a finite-order character at a ray modulus $`\mathfrak{m}` is the restriction of
  {forward (full := TauCeti.GlobalNumberFields.HeckeCharacter.unitaryIdealWeight)}`unitaryIdealWeight`
  away from $`\operatorname{support}(\mathfrak{m})`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §6.
* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_, §3.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-! ### The canonical unitary ideal weight -/

/-- The restriction of {lean}`χ.unitaryPart.idealCharacter` to integral ideals prime to the finite
conductor of {lean}`χ.unitaryPart`. -/
private def unitaryOnIntegralIdeals (χ : HeckeCharacter K) :
    integralIdealsPrimeTo χ.unitaryPart.conductorModulus →* ℂˣ :=
  χ.unitaryPart.idealCharacter.comp (NumberFieldArithmetic.integralIdealsAwayHom K _)

/-- *The primitive unitary ideal weight of a Hecke character* {lean}`χ`: the completely
multiplicative unitary weight of {lean}`χ.unitaryPart`, extended by zero at the ideals not prime to
{lean}`χ.finiteConductor`. At every prime $`v` not dividing
{name (full := TauCeti.GlobalNumberFields.HeckeCharacter.finiteConductor)}`HeckeCharacter.finiteConductor`
of $`\chi`, its value is the local component of {lean}`χ.unitaryPart` at any uniformizer of $`K_v`
({forward}`unitaryIdealWeight_apply_prime`).
-/
def unitaryIdealWeight (χ : HeckeCharacter K) : TauCeti.UnitaryIdealWeight K :=
  ⟨MultiplicativeIdealWeight.ofIntegralIdealsAway _ χ.unitaryOnIntegralIdeals, fun 𝔭 h𝔭 ↦ by
    rw [MultiplicativeIdealWeight.badPrimes_ofIntegralIdealsAway, Finset.mem_coe] at h𝔭
    have hgood : Ideal.IsPrimeTo 𝔭.asIdeal _ := Ideal.isPrimeTo_asIdeal_iff.mpr h𝔭
    rw [MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo _ hgood,
      unitaryOnIntegralIdeals, MonoidHom.comp_apply]
    obtain ⟨u, hu⟩ := 𝔭.exists_unit_valued_eq_exp K (-1)
    rw [χ.unitaryPart.idealCharacter_apply_prime _ 𝔭
      (NumberFieldArithmetic.coe_integralIdealsAwayHom _ _) u hu, finiteComponent_apply]
    exact χ.norm_unitaryPart _⟩

/-- *At a prime outside the finite conductor, the unitary ideal weight evaluates the local
component of {lean}`χ.unitaryPart` on any uniformizer.* -/
theorem unitaryIdealWeight_apply_prime (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ v.asIdeal ∣ χ.finiteConductor) (u : (v.adicCompletion K)ˣ)
    (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    χ.unitaryIdealWeight.val v.asIdeal = χ.unitaryPart.finiteComponent v u := by
  let 𝔣 : Modulus K := χ.unitaryPart.conductorModulus
  have hv' : v ∉ 𝔣.support := (𝔣.mem_support_iff v).not.mpr (by simpa [𝔣] using hv)
  have hgood : Ideal.IsPrimeTo v.asIdeal 𝔣.support := Ideal.isPrimeTo_asIdeal_iff.mpr hv'
  rw [unitaryIdealWeight,
    MultiplicativeIdealWeight.ofIntegralIdealsAway_apply_of_isPrimeTo _ hgood,
    unitaryOnIntegralIdeals, MonoidHom.comp_apply,
    χ.unitaryPart.idealCharacter_apply_prime _ v
      (NumberFieldArithmetic.coe_integralIdealsAwayHom _ _) u hu]

/-- *A prime is bad for {lean}`χ.unitaryIdealWeight` exactly when it divides
{lean}`χ.finiteConductor`.* -/
theorem mem_badPrimes_unitaryIdealWeight_iff (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ χ.unitaryIdealWeight.val.badPrimes ↔ v.asIdeal ∣ χ.finiteConductor := by
  simp [unitaryIdealWeight]

/-- The unitary ideal weight vanishes at every prime dividing {lean}`χ.finiteConductor`. -/
theorem unitaryIdealWeight_apply_of_dvd (χ : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ χ.finiteConductor) :
    χ.unitaryIdealWeight.val v.asIdeal = 0 :=
  MultiplicativeIdealWeight.mem_badPrimes.mp ((χ.mem_badPrimes_unitaryIdealWeight_iff v).mpr hv)

/-- The unitary ideal weight vanishes on every ideal not prime to the prime divisors of
{lean}`χ.finiteConductor`. -/
theorem unitaryIdealWeight_apply_of_not_isPrimeTo (χ : HeckeCharacter K) {I : Ideal (𝓞 K)}
    (hI : ¬ Ideal.IsPrimeTo I {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ χ.finiteConductor}) :
    χ.unitaryIdealWeight.val I = 0 := by
  refine (χ.unitaryIdealWeight.val.apply_eq_zero_iff_not_isGood I).mpr fun hg ↦ hI ?_
  convert hg using 1
  ext v
  exact (χ.mem_badPrimes_unitaryIdealWeight_iff v).symm

/-- The trivial Hecke character has the trivial unitary ideal weight. -/
@[simp]
theorem unitaryIdealWeight_one : (1 : HeckeCharacter K).unitaryIdealWeight = 1 := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  have hv : ¬ v.asIdeal ∣ (1 : HeckeCharacter K).finiteConductor := by
    rw [finiteConductor_one]
    exact fun h ↦ v.isPrime.ne_top (top_le_iff.mp (Ideal.dvd_iff_le.mp h))
  obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
  rw [unitaryIdealWeight_apply_prime 1 v hv u hu]
  simp [MultiplicativeIdealWeight.one_apply, v.ne_bot]

/-- Passing to the unitary part leaves {name}`unitaryIdealWeight` unchanged. -/
@[simp]
theorem unitaryIdealWeight_unitaryPart (χ : HeckeCharacter K) :
    χ.unitaryPart.unitaryIdealWeight = χ.unitaryIdealWeight := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · rw [unitaryIdealWeight_apply_of_dvd _ (by rwa [finiteConductor_unitaryPart]),
      unitaryIdealWeight_apply_of_dvd _ hv]
  · obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
    rw [unitaryIdealWeight_apply_prime _ v (by rwa [finiteConductor_unitaryPart]) u hu,
      unitaryIdealWeight_apply_prime _ v hv u hu, unitaryPart_unitaryPart]

/-- Every real norm-power Hecke character $`\|\cdot\|^{\sigma}` has unitary ideal weight $`1`, as
its unitary part is $`1`. -/
@[simp]
theorem unitaryIdealWeight_normPow_ofReal (σ : ℝ) :
    (normPow K σ).unitaryIdealWeight = 1 := by
  rw [← unitaryIdealWeight_unitaryPart, unitaryPart_normPow_ofReal, unitaryIdealWeight_one]

/-- Inverting a Hecke character conjugates its unitary ideal weight. -/
@[simp]
theorem unitaryIdealWeight_inv (χ : HeckeCharacter K) :
    χ⁻¹.unitaryIdealWeight = χ.unitaryIdealWeight.conj := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · rw [UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply,
      unitaryIdealWeight_apply_of_dvd χ⁻¹ (by rwa [finiteConductor_inv]),
      unitaryIdealWeight_apply_of_dvd χ hv, map_zero]
  · obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
    rw [unitaryIdealWeight_apply_prime χ⁻¹ v (by rwa [finiteConductor_inv]) u hu,
      UnitaryIdealWeight.val_conj, MultiplicativeIdealWeight.conj_apply,
      unitaryIdealWeight_apply_prime χ v hv u hu, unitaryPart_inv, finiteComponent_inv_apply,
      finiteComponent_apply, Units.val_inv_eq_inv_val]
    exact Complex.inv_eq_conj (χ.norm_unitaryPart (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v u))

/-! ### Comparison with ray-class ideal weights -/

/-- *For a ray class character {lean}`η` of {lean}`𝔪`, its ray-class ideal weight is the restriction
away from {lean}`𝔪.support` of {lean}`(ofRayClassCharacter 𝔪 η).unitaryIdealWeight`.* -/
theorem _root_.TauCeti.GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_eq_restrictAway
    {𝔪 : Modulus K} (η : RayClassCharacter 𝔪) :
    η.toUnitaryIdealWeight =
      (ofRayClassCharacter 𝔪 η).unitaryIdealWeight.restrictAway
        𝔪.support 𝔪.support.finite_toSet := by
  classical
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  by_cases hv : v ∈ 𝔪.support
  · have hbad : ¬ Ideal.IsPrimeTo v.asIdeal 𝔪.support :=
      fun hg ↦ (Ideal.isPrimeTo_asIdeal_iff.mp hg) (by simpa using hv)
    rw [RayClassCharacter.val_toUnitaryIdealWeight,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo η hbad,
      UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply]
    simp [hbad]
  · have hgood : Ideal.IsPrimeTo v.asIdeal 𝔪.support := Ideal.isPrimeTo_asIdeal_iff.mpr hv
    have hndvd : ¬ v.asIdeal ∣ (ofRayClassCharacter 𝔪 η).finiteConductor := by
      intro hdvd
      have hexp := ((ofRayClassCharacter 𝔪 η).dvd_finiteConductor_iff v).mp hdvd
      have hle := conductorExponent_le_exponent_of_mem_range ⟨η, rfl⟩ v
      have h0 : 𝔪.exponent v = 0 := by
        rw [← not_ne_iff]
        exact fun hne ↦ hv ((𝔪.mem_support_iff_exponent_ne_zero v).mpr hne)
      exact hexp (Nat.eq_zero_of_le_zero (hle.trans_eq h0))
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
    rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply,
      ite_eq_left_iff.mpr fun h ↦ (h hgood).elim,
      unitaryIdealWeight_apply_prime _ v hndvd u hu,
      (unitaryPart_eq_self_iff _).mpr (shift_ofRayClassCharacter η),
      finiteComponent_ofRayClassCharacter_of_isUniformizer η hv
        (v.isUniformizer_iff_valued_eq_exp_neg_one.mpr hu)]
    simp [hgood]

/-- *For a Hecke character factoring through {lean}`RayClassGroup 𝔪`, its weight at {lean}`𝔪` is the
restriction of {lean}`χ.unitaryIdealWeight` away from {lean}`𝔪.support`.* -/
theorem toUnitaryIdealWeightAt_eq_restrictAway {𝔪 : Modulus K}
    (χ : HeckeCharacter K) (hχ : χ ∈ (ofRayClassCharacter 𝔪).range) :
    χ.toUnitaryIdealWeightAt 𝔪 hχ =
      χ.unitaryIdealWeight.restrictAway 𝔪.support 𝔪.support.finite_toSet := by
  have h := RayClassCharacter.toUnitaryIdealWeight_eq_restrictAway (χ.rayClassCharacterAt 𝔪 hχ)
  rw [ofRayClassCharacter_rayClassCharacterAt] at h
  exact Subtype.ext ((val_toUnitaryIdealWeightAt χ 𝔪 hχ).trans
    ((RayClassCharacter.val_toUnitaryIdealWeight _).symm.trans (congrArg Subtype.val h)))

/-- *For a primitive ray class character {lean}`η`,
{lean}`(ofRayClassCharacter 𝔪 η).unitaryIdealWeight` agrees with {lean}`η.toUnitaryIdealWeight` on
the nose.* -/
@[simp]
theorem unitaryIdealWeight_ofRayClassCharacter_of_isPrimitive {𝔪 : Modulus K}
    {η : RayClassCharacter 𝔪} (hη : η.IsPrimitive) :
    (ofRayClassCharacter 𝔪 η).unitaryIdealWeight = η.toUnitaryIdealWeight := by
  classical
  rw [RayClassCharacter.toUnitaryIdealWeight_eq_restrictAway]
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  rw [UnitaryIdealWeight.val_restrictAway, MultiplicativeIdealWeight.restrictAway_apply]
  by_cases hv : Ideal.IsPrimeTo v.asIdeal 𝔪.support
  · simp [hv]
  · simp only [hv, ite_false]
    have hmem : v ∈ 𝔪.support := by
      by_contra hnot
      exact hv (Ideal.isPrimeTo_asIdeal_iff.mpr hnot)
    have hcond : 𝔪.finitePart = (ofRayClassCharacter 𝔪 η).finiteConductor := by
      have hm : η.conductor = 𝔪 := (RayClassCharacter.isPrimitive_iff_conductor_eq η).mp hη
      calc 𝔪.finitePart
        _ = η.conductor.finitePart := congrArg Modulus.finitePart hm.symm
        _ = ((ofRayClassCharacter 𝔪 η).conductor
              (isFiniteOrder_ofRayClassCharacter η)).finitePart :=
            congrArg Modulus.finitePart
              (conductor_ofRayClassCharacter η (isFiniteOrder_ofRayClassCharacter η)).symm
        _ = (ofRayClassCharacter 𝔪 η).finiteConductor := finitePart_conductor _
    exact unitaryIdealWeight_apply_of_dvd _ (hcond ▸ (𝔪.mem_support_iff v).mp hmem)

end TauCeti.GlobalNumberFields.HeckeCharacter
