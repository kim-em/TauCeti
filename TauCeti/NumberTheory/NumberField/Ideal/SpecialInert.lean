/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Unramified
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.Ideal.Norm
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Special inert primes of an extension of number fields

Let $`F / K` be an extension of number fields. A prime $`v` of $`\mathcal{O} K` is _special inert_
in $`F` ({forward}`Ideal.IsSpecialInert`) when its absolute norm is an odd rational prime $`p`, the
prime $`p` is unramified in $`F`, and the extended ideal $`v \mathcal{O} F` is again prime. For a CM
extension $`F / F^+` these are the special inert places of Liu–Tian–Xiao–Zhang–Zhu: the places of
$`F^+` inert in $`F`, over an odd prime $`p` unramified in $`F`, with completion
$`F^+_v \cong \mathbb{Q}_p`. Arithmetic level raising for unitary Shimura varieties takes place at
such a place, where the unitary group is unramified and its local integral models are smooth or
strictly semistable.

The definition asks only that the absolute norm of $`v` be prime; this already forces $`v` to be a
nonzero maximal ideal ({forward}`Ideal.IsSpecialInert.ne_bot`,
{forward}`Ideal.IsSpecialInert.isMaximal`) lying over $`p`
({forward}`Ideal.IsSpecialInert.liesOver`) with residue degree one over $`\mathbb{Z}`. The local
invariants of a special inert prime are then those of an unramified local extension: $`v` is
unramified of residue degree one over $`p`, so $`F^+_v \cong \mathbb{Q}_p`, and the prime
$`w = v \mathcal{O} F` above it is unramified over $`v` with residue degree $`[F : K]`. For a CM
extension this is residue degree two, so $`F_w` is the unramified quadratic extension of
$`\mathbb{Q}_p`, with residue field of $`p^2` elements
({name}`Ideal.natCard_quotient_algebraMap_ringOfIntegers`).

Conversely $`v` stays prime in $`F` as soon as some prime above it has full residue degree
$`[F : K]` ({name}`Ideal.map_algebraMap_eq_of_inertiaDeg_eq_finrank`), which gives the introduction
rule {forward}`Ideal.IsSpecialInert.of_inertiaDeg_eq_finrank`. The predicate is transported along
compatible isomorphisms of the base and the extension
({forward}`Ideal.isSpecialInert_map_ringEquiv_iff`), for instance along an isomorphism of CM fields,
which respects complex conjugation and hence maps maximal real subfields to each other.

## Main definitions

* {forward}`Ideal.IsSpecialInert` $`v` $`F`: the prime $`v` of $`\mathcal{O} K` is special inert in
  $`F`.

## Main results

* {forward}`Ideal.IsSpecialInert.inertiaDeg_int_eq_one`,
  {forward}`Ideal.IsSpecialInert.ramificationIdx_int_eq_one`: a special inert prime has residue
  degree one and is unramified over $`\mathbb{Z}`.
* {forward}`Ideal.IsSpecialInert.inertiaDeg_map`,
  {forward}`Ideal.IsSpecialInert.ramificationIdx_map`: the prime $`v \mathcal{O} F` has residue
  degree $`[F : K]` and ramification index one over $`v`.
* {forward}`Ideal.IsSpecialInert.of_inertiaDeg_eq_finrank`: special inertness from a prime above
  $`v` of full residue degree.
* {forward}`Ideal.isSpecialInert_map_ringEquiv_iff`: transport along compatible isomorphisms.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Definitions 3.3.1–3.3.4.
-/

public section

open NumberField Module

namespace Ideal

variable {K : Type*} [Field K] [NumberField K]

/-- A prime {lean}`v` of a number field {lean}`K` is _special inert_ in an extension {lean}`F` of
{lean}`K` if its absolute norm is an odd rational prime $`p`, the prime $`p` is unramified in
{lean}`F`, and {lean}`v` stays prime in {lean}`𝓞 F`. Prime absolute norm makes {lean}`v` a nonzero
prime of residue degree one over $`p` ({forward}`Ideal.IsSpecialInert.isMaximal`,
{forward}`Ideal.IsSpecialInert.inertiaDeg_int_eq_one`).

For a CM field {lean}`F` over its maximal real subfield $`F^+ = K` these are the special inert
places of Liu–Tian–Xiao–Zhang–Zhu, Definition 3.3.4: places of $`F^+` inert in {lean}`F`, over an
odd prime $`p` unramified in {lean}`F`, with $`F^+_v \cong \mathbb{Q}_p`. -/
structure IsSpecialInert (v : Ideal (𝓞 K)) (F : Type*) [Field F] [Algebra K F] : Prop where
  /-- The absolute norm of {lean}`v` is a rational prime $`p`. -/
  prime_absNorm : (absNorm v).Prime
  /-- The rational prime $`p` below {lean}`v` is odd. -/
  absNorm_ne_two : absNorm v ≠ 2
  /-- The rational prime $`p` below {lean}`v` is unramified in {lean}`F`. -/
  isUnramifiedIn : Algebra.IsUnramifiedIn (𝓞 F) (span {(absNorm v : ℤ)})
  /-- The prime {lean}`v` stays prime in {lean}`F`. -/
  isPrime_map : (v.map (algebraMap (𝓞 K) (𝓞 F))).IsPrime

namespace IsSpecialInert

variable {v : Ideal (𝓞 K)} {F : Type*} [Field F] [Algebra K F]

/-- A special inert prime is nonzero. -/
theorem ne_bot (h : v.IsSpecialInert F) : v ≠ ⊥ :=
  ne_bot_of_prime_absNorm h.prime_absNorm

/-- A special inert prime is a maximal ideal. -/
theorem isMaximal (h : v.IsSpecialInert F) : v.IsMaximal :=
  isMaximal_of_prime_absNorm h.prime_absNorm

/-- The rational prime below a special inert prime is odd. -/
theorem odd_absNorm (h : v.IsSpecialInert F) : Odd (absNorm v) :=
  h.prime_absNorm.odd_of_ne_two h.absNorm_ne_two

/-- A special inert prime lies over the rational prime given by its absolute norm. -/
theorem liesOver (h : v.IsSpecialInert F) : v.LiesOver (span {(absNorm v : ℤ)}) :=
  liesOver_span_absNorm_of_prime h.prime_absNorm

/-- A special inert prime has residue degree one over $`\mathbb{Z}`: its residue field is
$`\mathbb{F}_p`. -/
theorem inertiaDeg_int_eq_one (h : v.IsSpecialInert F) : v.inertiaDeg ℤ = 1 :=
  inertiaDeg_int_eq_one_of_prime_absNorm h.prime_absNorm

/-- The prime $`v \mathcal{O} F` above a special inert prime {lean}`v` lies over {lean}`v`. -/
theorem liesOver_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).LiesOver v :=
  have := h.isMaximal
  ⟨(comap_map_eq_self_of_isMaximal _ h.isPrime_map.ne_top).symm⟩

variable [NumberField F]

/-- The prime $`v \mathcal{O} F` above a special inert prime {lean}`v` is unramified over
$`\mathbb{Z}`. -/
theorem ramificationIdx_int_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).ramificationIdx ℤ = 1 := by
  have := h.isPrime_map
  have := h.liesOver
  have := h.liesOver_map
  exact h.isUnramifiedIn.ramificationIdx_eq_one
    (LiesOver.trans (v.map (algebraMap (𝓞 K) (𝓞 F))) v _)

/-- A special inert prime is unramified over $`\mathbb{Z}`. -/
theorem ramificationIdx_int_eq_one (h : v.IsSpecialInert F) : v.ramificationIdx ℤ = 1 := by
  have := h.liesOver_map
  exact Nat.eq_one_of_mul_eq_one_right
    ((ramificationIdx_tower v (v.map (algebraMap (𝓞 K) (𝓞 F)))).symm.trans
      h.ramificationIdx_int_map)

/-- The prime $`v \mathcal{O} F` above a special inert prime {lean}`v` is unramified over {lean}`v`.
-/
theorem ramificationIdx_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).ramificationIdx (𝓞 K) = 1 := by
  have := h.liesOver_map
  exact Nat.eq_one_of_mul_eq_one_left
    ((ramificationIdx_tower v (v.map (algebraMap (𝓞 K) (𝓞 F)))).symm.trans
      h.ramificationIdx_int_map)

/-- The prime $`v \mathcal{O} F` above a special inert prime {lean}`v` has residue degree $`[F : K]`
over {lean}`v`; see {name}`Ideal.inertiaDeg_map_of_isPrime_map`. -/
theorem inertiaDeg_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).inertiaDeg (𝓞 K) = finrank K F := by
  have := h.isMaximal
  have := h.isPrime_map
  exact inertiaDeg_map_of_isPrime_map v

/-- The prime $`v \mathcal{O} F` above a special inert prime {lean}`v` has residue degree $`[F : K]`
over $`\mathbb{Z}`. -/
theorem inertiaDeg_int_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).inertiaDeg ℤ = finrank K F := by
  have := h.liesOver_map
  rw [inertiaDeg_tower v (v.map (algebraMap (𝓞 K) (𝓞 F))), h.inertiaDeg_int_eq_one, one_mul,
    h.inertiaDeg_map]

/-- *Special inertness from residue degrees.* A prime {lean}`v` of odd prime absolute norm $`p`,
with $`p` unramified in {lean}`F`, is special inert in {lean}`F` as soon as some prime of
{lean}`𝓞 F` above {lean}`v` has residue degree $`[F : K]` over {lean}`v`. -/
theorem of_inertiaDeg_eq_finrank (hp : (absNorm v).Prime) (h₂ : absNorm v ≠ 2)
    (hunr : Algebra.IsUnramifiedIn (𝓞 F) (span {(absNorm v : ℤ)})) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver v] (hP : P.inertiaDeg (𝓞 K) = finrank K F) : v.IsSpecialInert F := by
  refine ⟨hp, h₂, hunr, ?_⟩
  rwa [map_algebraMap_eq_of_inertiaDeg_eq_finrank P hP]

end IsSpecialInert

variable {F : Type*} [Field F] [NumberField F] [Algebra K F]
  {K' F' : Type*} [Field K'] [NumberField K'] [Field F'] [NumberField F'] [Algebra K' F']

/-- Special inertness is transported along an isomorphism $`\tau : K \simeq K'` of base fields and a
compatible isomorphism $`\sigma : F \simeq F'` of extensions. -/
theorem IsSpecialInert.map_ringEquiv {v : Ideal (𝓞 K)} (h : v.IsSpecialInert F) (τ : K ≃+* K')
    (σ : F ≃+* F') (hστ : ∀ x, σ (algebraMap K F x) = algebraMap K' F' (τ x)) :
    (v.map (RingOfIntegers.mapRingEquiv τ : 𝓞 K →+* 𝓞 K')).IsSpecialInert F' := by
  have hp : Prime (absNorm v : ℤ) := Nat.prime_iff_prime_int.mp h.prime_absNorm
  have hmap : ((v.map (RingOfIntegers.mapRingEquiv τ : 𝓞 K →+* 𝓞 K')).map
      (algebraMap (𝓞 K') (𝓞 F'))) =
      (v.map (algebraMap (𝓞 K) (𝓞 F))).map
        (RingOfIntegers.mapRingEquiv σ : 𝓞 F →+* 𝓞 F') := by
    rw [map_map, map_map, RingEquiv.algebraMap_comp_mapRingEquiv τ σ hστ]
  refine ⟨by rw [absNorm_map_of_ringEquiv]; exact h.prime_absNorm,
    by rw [absNorm_map_of_ringEquiv]; exact h.absNorm_ne_two, ?_, ?_⟩
  · rw [absNorm_map_of_ringEquiv, ← not_dvd_discr_iff_isUnramifiedIn F' (𝓞 F') hp,
      ← discr_eq_discr_of_algEquiv F σ.toRatAlgEquiv, not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hp]
    exact h.isUnramifiedIn
  · rw [hmap]
    have := h.isPrime_map
    exact map_isPrime_of_equiv _

/-- Special inertness is invariant under an isomorphism $`\tau : K \simeq K'` of base fields
together with a compatible isomorphism $`\sigma : F \simeq F'` of extensions. -/
theorem isSpecialInert_map_ringEquiv_iff {v : Ideal (𝓞 K)} (τ : K ≃+* K') (σ : F ≃+* F')
    (hστ : ∀ x, σ (algebraMap K F x) = algebraMap K' F' (τ x)) :
    (v.map (RingOfIntegers.mapRingEquiv τ : 𝓞 K →+* 𝓞 K')).IsSpecialInert F' ↔
      v.IsSpecialInert F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_ringEquiv τ σ hστ⟩
  have hστ' : ∀ x, σ.symm (algebraMap K' F' x) = algebraMap K F (τ.symm x) := fun x ↦ by
    rw [σ.symm_apply_eq, hστ, τ.apply_symm_apply]
  have hv :
      (v.map (RingOfIntegers.mapRingEquiv τ : 𝓞 K →+* 𝓞 K')).map
        (RingOfIntegers.mapRingEquiv τ.symm : 𝓞 K' →+* 𝓞 K) = v := by
    rw [← RingOfIntegers.mapRingEquiv_symm, map_of_equiv]
  simpa only [hv] using h.map_ringEquiv τ.symm σ.symm hστ'

end Ideal
