/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Algebraic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import scripts.DocRoles

set_option doc.verso true

/-!
# Presentations of algebraic Hecke characters

An algebraic Hecke character of a number field $`K` (Weil's type $`A_0`) is an idele class character
$`\chi` whose archimedean restriction agrees on the identity component with the character
$`x \mapsto \prod_{\tau} \tau(x)^n_{\tau}` of integer exponents $`n_{\tau}`, one for each embedding
$`\tau`, a ring homomorphism from $`K` to $`\mathbb{C}`. Its L-function is a Dirichlet series over
the ideals, and Hecke's theta-series proof of its functional equation works with the ideal-theoretic
shadow of $`\chi`: the values of its unitary part at the prime ideals, the exponents $`n_{\tau}`,
and a modulus outside of which $`\chi` is unramified.

A {forward (full := TauCeti.LFunctions.Grossencharacter)}`Grossencharacter` over $`K` records all
of these at a modulus $`\mathfrak{m}`, with the idele class character
as the primary object and every other field pinned to it:

* {forward (full := TauCeti.LFunctions.Grossencharacter.unitaryWeight)}`unitaryWeight` is the
  completely multiplicative ideal weight of the unitary part $`\chi_u`: at a prime
  $`\mathfrak{p} \nmid \mathfrak{m}` it is the local component of $`\chi_u` at any uniformizer of
  $`K_{\mathfrak{p}}`, and it vanishes at the ideals not prime to $`\mathfrak{m}`;
* {forward (full := TauCeti.LFunctions.Grossencharacter.infinityType)}`infinityType` is the
  algebraic infinity type $`n`, agreeing with the archimedean restriction of $`\chi` on the identity
  component, and on the nose at the real places outside $`\mathfrak{m}`;
* $`\chi` is trivial on the ideles of $`\operatorname{ideleCongruenceSubgroup}(\mathfrak{m})` with
  all archimedean coordinates $`1`. Triviality on the whole congruence subgroup, which contains the
  archimedean identity components, would force finite order.

A presentation is therefore determined by its Hecke character
({forward (full := TauCeti.LFunctions.Grossencharacter.ext)}`Grossencharacter.ext`). Every
finite-order character of a ray class group is presented
({forward (full := TauCeti.LFunctions.Grossencharacter.ofRayClassCharacter)}`Grossencharacter.ofRayClassCharacter`),
with the ray-class weight, the zero infinity type, and the presented L-function of the ray class
character
({forward (full := TauCeti.LFunctions.Grossencharacter.lFunctionC_ofRayClassCharacter)}`Grossencharacter.lFunctionC_ofRayClassCharacter`).

The real shift is not a field. On ideals the convention is $`\chi = \chi_u N^{\sigma}`: at a
uniformizer $`\pi_{\mathfrak{p}}` of a prime $`\mathfrak{p} \nmid \mathfrak{m}`,
$`\chi(\pi_{\mathfrak{p}}) = \chi_u(\mathfrak{p}) N\mathfrak{p}^{\sigma}`
({forward (full := TauCeti.LFunctions.Grossencharacter.toHeckeCharacter_primeIdele)}`Grossencharacter.toHeckeCharacter_primeIdele`).
Since $`\|\pi_{\mathfrak{p}}\| = N\mathfrak{p}^{-1}`, this ideal-side shift $`\sigma` =
{forward}`TauCeti.LFunctions.Grossencharacter.idealShift` is the negative of the idelic shift
{name (full := TauCeti.GlobalNumberFields.HeckeCharacter.shift)}`HeckeCharacter.shift`, which is
defined by $`|\chi| = \|\cdot\|^{\operatorname{shift}}`. The presented L-function
{forward (full := TauCeti.LFunctions.Grossencharacter.lFunctionC)}`Grossencharacter.lFunctionC` is
the canonical meromorphic continuation of
$`\sum_{\mathfrak{a}} \chi_u(\mathfrak{a}) N\mathfrak{a}^{\sigma - s}` from its half-plane of
absolute convergence $`\operatorname{Re} s > 1 + \sigma`.

## Main definitions

* {forward}`TauCeti.LFunctions.Grossencharacter`: a presentation of an algebraic Hecke character at
  a modulus.
* {forward}`TauCeti.LFunctions.Grossencharacter.idealShift`: the ideal-side shift.
* {forward}`TauCeti.LFunctions.Grossencharacter.ofRayClassCharacter`: the presentation of a ray
  class character.
* {forward}`TauCeti.LFunctions.Grossencharacter.lFunctionC`: the presented L-function.

## Main results

* {forward}`TauCeti.LFunctions.Grossencharacter.ext`: a presentation is determined by its Hecke
  character.
* {forward}`TauCeti.LFunctions.Grossencharacter.isAlgebraic`: the presented Hecke character is
  algebraic.
* {forward}`TauCeti.LFunctions.Grossencharacter.conductorExponent_le_exponent`,
  {forward}`TauCeti.LFunctions.Grossencharacter.finiteConductor_dvd_finitePart`,
  {forward}`TauCeti.LFunctions.Grossencharacter.mk_finiteConductor_dvd_mk_finitePart` and
  {forward}`TauCeti.LFunctions.Grossencharacter.mk_finiteConductor_dvd`: the finite conductor of the
  presented character divides the finite part of the modulus.
* {forward}`TauCeti.LFunctions.Grossencharacter.toHeckeCharacter_primeIdele`: the value at a prime
  idele.
* {forward}`TauCeti.LFunctions.Grossencharacter.infinityType_unitaryPart`: the infinity type of the
  unitary part has vanishing real and complex modulus exponents.
* {forward}`TauCeti.LFunctions.Grossencharacter.lFunctionC_ofRayClassCharacter`: the presented
  L-function of a ray class character is its Hecke L-function.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §6 and §8.
* A. Weil, _Basic Number Theory_, Chapter VII, §3.
-/

public section
noncomputable section

open Set IsDedekindDomain NumberField
open scoped NumberField NNReal

namespace TauCeti.LFunctions

open GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- *A presentation of an algebraic Hecke character at a modulus {lean}`𝔪`.* The idele class
character {forward (full := TauCeti.LFunctions.Grossencharacter.toHeckeCharacter)}`toHeckeCharacter`
is the primary object, and every other field is pinned to it, so that a presentation is determined
by its Hecke character ({forward}`Grossencharacter.ext`).

* {forward (full := TauCeti.LFunctions.Grossencharacter.unitaryWeight)}`unitaryWeight` is the ideal
  weight of the unitary part: at a prime $`v \nmid \mathfrak{m}` it is the local component of the
  unitary part
  ({name (full := TauCeti.GlobalNumberFields.HeckeCharacter.unitaryPart)}`HeckeCharacter.unitaryPart`)
  of {forward (full := TauCeti.LFunctions.Grossencharacter.toHeckeCharacter)}`toHeckeCharacter` at
  any uniformizer of $`K_v`, and it vanishes at the ideals not prime to {lean}`𝔪`.
* {forward (full := TauCeti.LFunctions.Grossencharacter.infinityType)}`infinityType` is the
  algebraic infinity type of the archimedean restriction: they agree on the identity component,
  which witnesses that
  {forward (full := TauCeti.LFunctions.Grossencharacter.toHeckeCharacter)}`toHeckeCharacter` is
  algebraic, and their parities agree at the real places outside {lean}`𝔪`.
* {lean}`𝔪` is a modulus of definition:
  {forward (full := TauCeti.LFunctions.Grossencharacter.toHeckeCharacter)}`toHeckeCharacter` is
  trivial on the ideles of {lean}`ideleCongruenceSubgroup 𝔪` whose archimedean coordinates are all
  $`1`. -/
structure Grossencharacter (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) where
  /-- The presented idele class character. -/
  toHeckeCharacter : HeckeCharacter K
  /-- The ideal weight of the unitary part, extended by zero at the ideals not prime to {lean}`𝔪`.
-/
  unitaryWeight : UnitaryIdealWeight K
  /-- The integer exponents of the archimedean restriction, one at each complex embedding. -/
  infinityType : AlgebraicInfinityType K
  /-- The character is trivial on the finite part of the congruence subgroup of {lean}`𝔪`. -/
  eq_one_of_mem : ∀ y ∈ ideleCongruenceSubgroup 𝔪,
    (∀ w : InfinitePlace K, w.ideleInfiniteCoord y = 1) →
      toHeckeCharacter (y : IdeleClassGroup (𝓞 K) K) = 1
  /-- The archimedean restriction agrees with
  {name (full := TauCeti.LFunctions.Grossencharacter.infinityType)}`infinityType` on the identity
  component. -/
  agreesOnIdentityComponent : toHeckeCharacter.infinityType.AgreesOnIdentityComponent
    (AlgebraicInfinityType.toContinuous infinityType)
  /-- At the real places outside {lean}`𝔪`, no sign twist is presented. -/
  realParity_eq : ∀ w, w ∉ 𝔪.infinitePart →
    toHeckeCharacter.infinityType.realParity w =
      (AlgebraicInfinityType.toContinuous infinityType).realParity w
  /-- The weight vanishes at the ideals not prime to {lean}`𝔪`. -/
  unitaryWeight_eq_zero : ∀ I : Ideal (𝓞 K), ¬ 𝔪.IsCoprimeTo I → unitaryWeight.val I = 0
  /-- At a prime $`v \nmid \mathfrak{m}`, the weight is the local component of the unitary part at a
  uniformizer. -/
  unitaryWeight_apply : ∀ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ 𝔪.finitePart →
    ∀ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = WithZero.exp (-1) →
      unitaryWeight.val v.asIdeal = toHeckeCharacter.unitaryPart.finiteComponent v u

namespace Grossencharacter

variable {𝔪 : Modulus K}

/-- *The presented Hecke character is algebraic*, of Weil's type $`A_0`, with algebraic infinity
type {name}`infinityType`. -/
theorem isAlgebraic (χ : Grossencharacter K 𝔪) : χ.toHeckeCharacter.IsAlgebraic :=
  HeckeCharacter.isAlgebraic_iff_exists_agreesOnIdentityComponent.mpr
    ⟨χ.infinityType, χ.agreesOnIdentityComponent⟩

/-- Because {lean}`χ` is algebraic, the infinity type of {lean}`χ.toHeckeCharacter.unitaryPart` has
vanishing real and complex modulus exponents at every archimedean place, retaining only the real
parities and complex angular frequencies of {lean}`χ`. -/
theorem infinityType_unitaryPart (χ : Grossencharacter K 𝔪) :
    χ.toHeckeCharacter.unitaryPart.infinityType =
      { realExponent := 0
        realParity := χ.toHeckeCharacter.infinityType.realParity
        complexExponent := 0
        complexAngularFrequency :=
          (AlgebraicInfinityType.toContinuous χ.infinityType).complexAngularFrequency } := by
  obtain ⟨hre_eq, hce_eq, hfreq_eq⟩ :=
    (χ.toHeckeCharacter.infinityType.agreesOnIdentityComponent_iff _).mp
      χ.agreesOnIdentityComponent
  rw [HeckeCharacter.unitaryPart_def, HeckeCharacter.infinityType_mul,
    HeckeCharacter.infinityType_normPow]
  ext w
  · exact Complex.ext (by simp) (by simp [hre_eq])
  · simp
  · exact Complex.ext (by simp) (by simp [hce_eq])
  · simp [hfreq_eq]

/-- The weight of a presentation vanishes at the primes dividing the modulus. -/
theorem unitaryWeight_apply_of_dvd (χ : Grossencharacter K 𝔪) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v.asIdeal ∣ 𝔪.finitePart) : χ.unitaryWeight.val v.asIdeal = 0 :=
  χ.unitaryWeight_eq_zero _ fun h ↦
    (Modulus.isCoprimeTo_iff.mp h).2 v ((𝔪.mem_support_iff v).mpr hv) dvd_rfl

/-- Two presentations of the same Hecke character, even at different moduli, have the same
algebraic infinity type. -/
theorem infinityType_congr {𝔫 : Modulus K} {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) : χ.infinityType = ψ.infinityType :=
  AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff.mp
    (χ.agreesOnIdentityComponent.symm.trans (h ▸ ψ.agreesOnIdentityComponent))

/-- A presentation of a finite-order Hecke character has the zero algebraic infinity type. -/
theorem infinityType_eq_zero_of_isFiniteOrder (χ : Grossencharacter K 𝔪)
    (h : χ.toHeckeCharacter.IsFiniteOrder) : χ.infinityType = 0 := by
  obtain ⟨ε, hε⟩ := HeckeCharacter.exists_finiteOrderInfinityType h
  have hagrees : χ.toHeckeCharacter.infinityType.AgreesOnIdentityComponent
      (AlgebraicInfinityType.toContinuous 0) := by
    rw [hε, map_zero,
      ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType]
    exact ⟨ε, (zero_add _).symm⟩
  exact AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff.mp
    (χ.agreesOnIdentityComponent.symm.trans hagrees)

/-- *A presentation is determined by its Hecke character.* The infinity type is determined on the
identity component ({name}`AlgebraicInfinityType.agreesOnIdentityComponent_toContinuous_iff`), and
the weight is determined at every prime: at the primes of {lean}`𝔪` it vanishes, and at the others
it is a local component of the unitary part. -/
@[ext]
theorem ext {χ ψ : Grossencharacter K 𝔪} (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) :
    χ = ψ := by
  have hn : χ.infinityType = ψ.infinityType := infinityType_congr h
  have hw : χ.unitaryWeight = ψ.unitaryWeight := by
    refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
    by_cases hv : v.asIdeal ∣ 𝔪.finitePart
    · rw [χ.unitaryWeight_apply_of_dvd hv, ψ.unitaryWeight_apply_of_dvd hv]
    · -- Compare the two weights at a uniformizer of `K_v`.
      have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
      have hu := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
      rw [χ.unitaryWeight_apply v hv u hu, ψ.unitaryWeight_apply v hv u hu, h]
  cases χ
  cases ψ
  simp_all

/-- The presentations at {lean}`𝔪` embed into the Hecke characters. -/
theorem toHeckeCharacter_injective :
    Function.Injective (toHeckeCharacter : Grossencharacter K 𝔪 → HeckeCharacter K) :=
  fun _ _ ↦ ext

/-! ### The finite conductor of a presentation -/

/-- *The conductor exponents of a presentation are bounded by its modulus*: at every finite place
{lean}`v`, the conductor exponent of the presented character is at most the exponent of {lean}`v` in
{lean}`𝔪`, that is, the character is trivial on $`U(K_v, e_v)`, where $`e_v` is
{lean}`𝔪.exponent v`. -/
theorem conductorExponent_le_exponent (χ : Grossencharacter K 𝔪)
    (v : HeightOneSpectrum (𝓞 K)) :
    χ.toHeckeCharacter.conductorExponent v ≤ 𝔪.exponent v :=
  (χ.toHeckeCharacter.conductorExponent_le_iff v _).mpr fun u hu ↦ by
    rw [HeckeCharacter.finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
    exact χ.eq_one_of_mem _ (ofAdicCompletion_mem_ideleCongruenceSubgroup_iff.mpr hu)
      fun w ↦ InfinitePlace.ideleInfiniteCoord_ofAdicCompletion w v u

/-- *The finite conductor of a presentation divides the finite part of its modulus.* -/
theorem finiteConductor_dvd_finitePart (χ : Grossencharacter K 𝔪) :
    χ.toHeckeCharacter.finiteConductor ∣ 𝔪.finitePart := by
  rw [Ideal.dvd_iff_le]
  refine (le_iInf fun v ↦ ?_).trans
    (Ideal.iInf_maxPowDividing_eq χ.toHeckeCharacter.finiteConductor_ne_bot).le
  -- `maxPowDividing` is the prime power recorded by the conductor exponent.
  rw [HeightOneSpectrum.maxPowDividing, ← Ideal.count_associates_factors_eq_multiplicity,
    χ.toHeckeCharacter.count_finiteConductor]
  exact (Ideal.dvd_iff_le.mp (𝔪.pow_exponent_dvd_finitePart v)).trans
    (Ideal.pow_le_pow_right (χ.conductorExponent_le_exponent v))

/-- *The finite conductor of a presentation, as a modulus without real places, divides the
finite part of its modulus*, also taken without real places. -/
theorem mk_finiteConductor_dvd_mk_finitePart (χ : Grossencharacter K 𝔪) :
    Modulus.ofIdeal χ.toHeckeCharacter.finiteConductor
      χ.toHeckeCharacter.finiteConductor_ne_bot ∣ ⟨𝔪.finitePart, 𝔪.finitePart_ne_bot, ∅⟩ :=
  Modulus.dvd_iff.mpr ⟨χ.finiteConductor_dvd_finitePart, Finset.Subset.refl _⟩

/-- *The finite conductor of a presentation, as a modulus without real places, divides the
modulus of the presentation.* -/
theorem mk_finiteConductor_dvd (χ : Grossencharacter K 𝔪) :
    Modulus.ofIdeal χ.toHeckeCharacter.finiteConductor
      χ.toHeckeCharacter.finiteConductor_ne_bot ∣ 𝔪 :=
  Modulus.dvd_trans χ.mk_finiteConductor_dvd_mk_finitePart
    (Modulus.dvd_iff.mpr ⟨dvd_rfl, Finset.empty_subset _⟩)

/-! ### The shift -/

/-- *The ideal-side shift* $`\sigma` of the convention $`\chi = \chi_u N^{\sigma}` on ideals
({forward}`toHeckeCharacter_primeIdele`). It is the *negative* of the idelic shift
{name}`HeckeCharacter.shift`, defined by $`|\chi| = \|\cdot\|^{\operatorname{shift}}`, because a
uniformizer at $`\mathfrak{p}` has idele norm $`N\mathfrak{p}^{-1}`. -/
def idealShift (χ : Grossencharacter K 𝔪) : ℝ :=
  -χ.toHeckeCharacter.shift

/-- The defining equation of the ideal-side shift. -/
theorem idealShift_def (χ : Grossencharacter K 𝔪) :
    χ.idealShift = -χ.toHeckeCharacter.shift :=
  (rfl)

/-- Two presentations of the same Hecke character have the same ideal-side shift. -/
theorem idealShift_congr {𝔫 : Modulus K} {χ : Grossencharacter K 𝔪} {ψ : Grossencharacter K 𝔫}
    (h : χ.toHeckeCharacter = ψ.toHeckeCharacter) : χ.idealShift = ψ.idealShift := by
  rw [idealShift_def, idealShift_def, h]

/-- A presentation of a finite-order Hecke character has ideal-side shift $`0`. -/
theorem idealShift_eq_zero_of_isFiniteOrder (χ : Grossencharacter K 𝔪)
    (h : χ.toHeckeCharacter.IsFiniteOrder) : χ.idealShift = 0 := by
  rw [idealShift_def, HeckeCharacter.shift_eq_zero_of_isOfFinOrder h, neg_zero]

/-- *The value at a prime idele.* At a uniformizer $`\pi_v` of $`K_v`, $`v \nmid \mathfrak{m}`, the
presented Hecke character is the unitary weight times the norm to the ideal-side shift:
$`\chi(\pi_v) = \chi_u(v) N(v)^{\operatorname{idealShift}}`. -/
theorem toHeckeCharacter_primeIdele (χ : Grossencharacter K 𝔪) (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ v.asIdeal ∣ 𝔪.finitePart) (u : (v.adicCompletion K)ˣ)
    (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    ((χ.toHeckeCharacter.finiteComponent v u : ℂˣ) : ℂ) =
      χ.unitaryWeight.val v.asIdeal * (v.asIdeal.absNorm : ℂ) ^ (χ.idealShift : ℂ) := by
  rw [HeckeCharacter.coe_finiteComponent_eq_unitaryPart_mul_cpow _ v hu,
    ← χ.unitaryWeight_apply v hv u hu, idealShift_def, Complex.ofReal_neg]

/-! ### The presentation of a ray class character -/

/-- *The presentation of a ray class character* {lean}`η` of {lean}`𝔪`: the Hecke character
{lean}`HeckeCharacter.ofRayClassCharacter 𝔪 η`, the ray-class weight {lean}`η.toUnitaryIdealWeight`
and the zero infinity type. -/
def ofRayClassCharacter (η : RayClassCharacter 𝔪) : Grossencharacter K 𝔪 where
  toHeckeCharacter := HeckeCharacter.ofRayClassCharacter 𝔪 η
  unitaryWeight := η.toUnitaryIdealWeight
  infinityType := 0
  eq_one_of_mem y hy _ := HeckeCharacter.ofRayClassCharacter_apply_eq_one_of_mem_raySubgroup η
    (mem_raySubgroup_iff.mpr ⟨y, hy, rfl⟩)
  agreesOnIdentityComponent := by
    obtain ⟨ε, hε⟩ := HeckeCharacter.exists_finiteOrderInfinityType
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)
    rw [hε, map_zero,
      ContinuousInfinityType.agreesOnIdentityComponent_iff_exists_finiteOrderInfinityType]
    exact ⟨ε, (zero_add _).symm⟩
  realParity_eq w hw := by
    rw [map_zero, ContinuousInfinityType.zero_realParity, Pi.zero_apply,
      ← HeckeCharacter.infiniteComponent_eq_one_iff
        (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)]
    exact HeckeCharacter.infiniteComponent_eq_one_of_mem_range_ofRayClassCharacter ⟨η, rfl⟩
      fun w' hw' h ↦ hw (Subtype.ext h ▸ hw')
  unitaryWeight_eq_zero I hI := by
    rw [RayClassCharacter.val_toUnitaryIdealWeight,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo η
        fun h ↦ hI (Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp h))]
  unitaryWeight_apply v hv u hu := by
    have hv' : v ∉ 𝔪.support := (𝔪.mem_support_iff v).not.mpr hv
    -- The character of `η` is its own unitary part, and its component at the uniformizer `u` is
    -- the value of `η` on the prime `v`, which is the ray-class weight at `v`.
    rw [(HeckeCharacter.unitaryPart_eq_self_iff _).mpr
        (HeckeCharacter.shift_ofRayClassCharacter η),
      HeckeCharacter.finiteComponent_ofRayClassCharacter_of_isUniformizer η hv'
        (v.isUniformizer_iff_valued_eq_exp_neg_one.mpr hu)]
    simp [Ideal.isPrimeTo_asIdeal_iff.mpr hv']

/-- The Hecke character presented by {lean}`ofRayClassCharacter η` is that of {lean}`η`. -/
@[simp]
theorem toHeckeCharacter_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).toHeckeCharacter = HeckeCharacter.ofRayClassCharacter 𝔪 η :=
  (rfl)

/-- The weight of {lean}`ofRayClassCharacter η` is the ray-class weight of {lean}`η`. -/
@[simp]
theorem unitaryWeight_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).unitaryWeight = η.toUnitaryIdealWeight :=
  (rfl)

/-- A ray class character has the zero infinity type. -/
@[simp]
theorem infinityType_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).infinityType = 0 :=
  (rfl)

/-- A ray class character has ideal-side shift $`0`, as it has finite order. -/
@[simp]
theorem idealShift_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).idealShift = 0 :=
  idealShift_eq_zero_of_isFiniteOrder _ (HeckeCharacter.isFiniteOrder_ofRayClassCharacter η)

/-! ### The presented L-function -/

/-- *The presented L-function* of {lean}`χ`: the canonical meromorphic continuation from
$`\operatorname{Re} s > 1 + \operatorname{idealShift}` of
$`\sum_{\mathfrak{a}} \chi_u(\mathfrak{a}) N\mathfrak{a}^{\operatorname{idealShift} - s}`, the
norm-regrouped series of the unitary weight at $`s - \operatorname{idealShift}`. It agrees with the
series on that half-plane once a continuation to the plane exists
({name}`meromorphicContinuation_eqOn`), and is $`0` otherwise. -/
def lFunctionC (χ : Grossencharacter K 𝔪) : ℂ → ℂ :=
  meromorphicContinuation (1 + χ.idealShift) fun s ↦
    LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) (s - χ.idealShift)

/-- The defining equation of the presented L-function, through which the general results on
{name}`meromorphicContinuation` apply to it. -/
theorem lFunctionC_def (χ : Grossencharacter K 𝔪) :
    χ.lFunctionC = meromorphicContinuation (1 + χ.idealShift) fun s ↦
      LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) (s - χ.idealShift) :=
  (rfl)

/-- Read the L-function in the unshifted coordinate, where the coefficients are those of the
unitary ideal weight. -/
theorem lFunctionC_add_idealShift (χ : Grossencharacter K 𝔪) (s : ℂ) :
    χ.lFunctionC (s + χ.idealShift) =
      meromorphicContinuation 1
        (LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction)) s := by
  rw [χ.lFunctionC_def, meromorphicContinuation_comp_sub_ofReal]
  simp only [add_sub_cancel_right]

/-- The presented L-function is in meromorphic normal form on the plane. -/
theorem meromorphicNFOn_lFunctionC (χ : Grossencharacter K 𝔪) :
    MeromorphicNFOn χ.lFunctionC univ :=
  meromorphicNFOn_meromorphicContinuation _ _

/-- The presented L-function is meromorphic on the whole complex plane. -/
theorem meromorphic_lFunctionC (χ : Grossencharacter K 𝔪) : Meromorphic χ.lFunctionC :=
  meromorphicOn_univ.mp χ.meromorphicNFOn_lFunctionC.meromorphicOn

/-- The shifted Dirichlet series of {lean}`χ` is holomorphic on
$`\operatorname{Re} s > 1 + \operatorname{idealShift}`. -/
theorem analyticOnNhd_LSeries_sub_idealShift (χ : Grossencharacter K 𝔪) :
    AnalyticOnNhd ℂ
      (fun s ↦ LSeries (normCoeff K χ.unitaryWeight.toIdealArithmeticFunction) (s - χ.idealShift))
      {s | 1 + χ.idealShift < s.re} := by
  refine (analyticOnNhd_LSeries_of_unitary χ.unitaryWeight).comp
    (analyticOnNhd_id.sub analyticOnNhd_const) fun s hs ↦ ?_
  simp only [mem_ofPred_eq, Complex.sub_re, Complex.ofReal_re] at hs ⊢
  linarith

/-- The presented L-function is holomorphic on
$`\operatorname{Re} s > 1 + \operatorname{idealShift}`. -/
theorem analyticOnNhd_lFunctionC (χ : Grossencharacter K 𝔪) :
    AnalyticOnNhd ℂ χ.lFunctionC {s | 1 + χ.idealShift < s.re} :=
  analyticOnNhd_meromorphicContinuation χ.analyticOnNhd_LSeries_sub_idealShift

/-- *The presented L-function of a ray class character* is its presented Hecke L-function. -/
theorem lFunctionC_ofRayClassCharacter (η : RayClassCharacter 𝔪) :
    (ofRayClassCharacter η).lFunctionC = heckeLFunctionC η := by
  simp [lFunctionC_def, heckeLFunctionC_def]

end Grossencharacter

end TauCeti.LFunctions
