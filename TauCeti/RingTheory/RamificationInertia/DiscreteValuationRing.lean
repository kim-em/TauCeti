/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramification and inertia over local rings and discrete valuation rings

Let $`S \to T` be a local homomorphism from a local ring to a discrete valuation ring such that the
maximal ideal $`\mathfrak{m}_S` of $`S` does not map to zero. Then $`\mathfrak{m}_S T` is a nonzero
ideal of $`T`, hence a power $`\mathfrak{m}_T^e` of the maximal ideal of $`T`, and $`e` is Mathlib's
ramification index
{lean}`fun (S T : Type) [CommRing S] [CommRing T] [IsLocalRing T] [Algebra S T] => (IsLocalRing.maximalIdeal T).ramificationIdx S`,
the length of $`T / \mathfrak{m}_S T`. For an extension of discrete valuation rings this is the
ramification index of Stacks, Definition 15.113.1 (09E4): the exponent $`e` with
$`\pi_S = u \pi_T^e` for uniformizers $`\pi_S`, $`\pi_T` and a unit $`u`.

## Main results

* {forward}`TauCeti.IsLocalRing.inertiaDeg_maximalIdeal`:
  $`\operatorname{inertiaDeg}_A(\mathfrak{m}_B) = \operatorname{finrank}_{\operatorname{ResidueField}(A)} \operatorname{ResidueField}(B)`.
* {forward}`TauCeti.IsDiscreteValuationRing.asIdeal_maximalIdeal` and
  {forward (full := TauCeti.IsDiscreteValuationRing.maximalIdeal_liesOver)}`maximalIdeal_liesOver`:
  bridge from {name}`IsDiscreteValuationRing.maximalIdeal` to {name}`IsLocalRing.maximalIdeal`.
* {forward}`TauCeti.IsDiscreteValuationRing.map_maximalIdeal_eq_pow_ramificationIdx`:
  $`\mathfrak{m}_S T = \mathfrak{m}_T^e` with $`e` the ramification index of $`\mathfrak{m}_T` over
  $`S`.
* {forward}`TauCeti.IsDiscreteValuationRing.ramificationIdx_eq_of_map_maximalIdeal_eq_pow`: the
  index equals any exponent satisfying this maximal-ideal identity.
* {forward}`TauCeti.IsDiscreteValuationRing.exists_unit_mul_pow_ramificationIdx`: for a local
  homomorphism of discrete valuation rings sending a uniformizer $`\pi` to a nonzero element, $`\pi`
  maps to a unit times $`\varpi^e` for any uniformizer $`\varpi` of the target.
* {forward}`TauCeti.IsDiscreteValuationRing.exists_unit_mul_pow_ramificationIdx_localization`:
  localization version at a prime $`P` of an $`A`-algebra $`C` lying over $`\mathfrak{m}_A` whose
  localization is a discrete valuation ring in which $`\pi` does not vanish.
* {forward}`TauCeti.IsDiscreteValuationRing.mem_map_maximalIdeal_iff`: for an extension of discrete
  valuation rings, $`\mathfrak{m}_S T` consists of the multiples of $`\varpi^e` for a uniformizer
  $`\varpi` of $`T`.
* {forward}`TauCeti.IsDiscreteValuationRing.addVal_algebraMap`: for an extension of discrete
  valuation rings, $`v_T = e \cdot v_S` on $`S`.

## References

* [Stacks Project, Definition 15.113.1](https://stacks.math.columbia.edu/tag/09E4).
* Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  [9a20b3f351446d64e6015d704198bc71c7002008][pcfawdformalization-9a20b3f] (Apache-2.0),
  [lean/Pcf/Bounding/Divisors.lean][Divisors]:
  {forward (full := TauCeti.IsDiscreteValuationRing.map_maximalIdeal_eq_pow_ramificationIdx)}`map_maximalIdeal_eq_pow_ramificationIdx`
  is the local form of its
  [Pcf.heightOneRamificationIdx\_eq\_dvrExponent][Divisors-1096] with specification lemma
  for that DVR exponent, stated there at a height-one prime of a finite extension of normal
  Noetherian domains.

[pcfawdformalization-9a20b3f]: https://github.com/tdupu/pcfawd-formalization/tree/9a20b3f351446d64e6015d704198bc71c7002008
[Divisors]: https://github.com/tdupu/pcfawd-formalization/blob/9a20b3f351446d64e6015d704198bc71c7002008/lean/Pcf/Bounding/Divisors.lean
[Divisors-1096]: https://github.com/tdupu/pcfawd-formalization/blob/9a20b3f351446d64e6015d704198bc71c7002008/lean/Pcf/Bounding/Divisors.lean#L1096
-/

public section

open IsLocalRing
open IsDiscreteValuationRing hiding maximalIdeal

namespace TauCeti.IsLocalRing

/-- For a local homomorphism $`A \to B` of local rings, {lean}`(maximalIdeal B).inertiaDeg A` equals
the residue-field extension degree. -/
theorem inertiaDeg_maximalIdeal {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] :
    (maximalIdeal B).inertiaDeg A = Module.finrank (ResidueField A) (ResidueField B) := by
  -- `ResidueField R` is defined as `R ⧸ maximalIdeal R`, and Mathlib defines the algebra
  -- `ResidueField A → ResidueField B` as `Ideal.Quotient.algebraOfLiesOver`, so the right-hand
  -- side unfolds to the residue degree of `Ideal.inertiaDeg_eq_of_isMaximal`.
  exact Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal A) (maximalIdeal B)

end TauCeti.IsLocalRing

namespace TauCeti.IsDiscreteValuationRing

/-- The underlying ideal of {lean}`IsDiscreteValuationRing.maximalIdeal A` is
{lean}`maximalIdeal A`. -/
theorem asIdeal_maximalIdeal (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] :
    (_root_.IsDiscreteValuationRing.maximalIdeal A).asIdeal = maximalIdeal A := rfl

/-- For a local homomorphism of DVRs, the height-one maximal ideal of {lean}`B` lies over that of
{lean}`A`. -/
instance maximalIdeal_liesOver {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] :
    (_root_.IsDiscreteValuationRing.maximalIdeal B).asIdeal.LiesOver
      (_root_.IsDiscreteValuationRing.maximalIdeal A).asIdeal := by
  rw [asIdeal_maximalIdeal, asIdeal_maximalIdeal]
  infer_instance

section

variable {S T : Type*} [CommRing S] [CommRing T] [IsLocalRing S] [IsDomain T]
  [_root_.IsDiscreteValuationRing T] [Algebra S T] [IsLocalHom (algebraMap S T)]

/-- For a local homomorphism to a DVR, the exponent in a maximal-ideal power identity is the
ramification index. This is the exponent characterization of Stacks, Definition 15.113.1 (09E4),
with no DVR assumption on the base ring. -/
@[stacks 09E4 "exponent characterization with arbitrary local base ring"]
theorem ramificationIdx_eq_of_map_maximalIdeal_eq_pow {exponent : ℕ}
    (hexponent : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T ^ exponent) :
    (maximalIdeal T).ramificationIdx S = exponent := by
  -- Localizing `T` at its maximal ideal gives a discrete valuation ring in which the maximal
  -- ideal of `S` generates the `exponent`-th power of the maximal ideal.
  have : IsDiscreteValuationRing (Localization.AtPrime (maximalIdeal T)) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain T
      (IsDiscreteValuationRing.not_a_field T) _
  refine Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow (maximalIdeal S) _ exponent ?_
  rw [IsScalarTower.algebraMap_eq S T, ← Ideal.map_map, hexponent, Ideal.map_pow,
    IsLocalization.AtPrime.map_eq_maximalIdeal]

/-- For a local homomorphism from a local ring {lean}`S` to a discrete valuation ring {lean}`T`
under which the maximal ideal of {lean}`S` does not vanish, $`\mathfrak{m}_S T = \mathfrak{m}_T^e`
with $`e` the ramification index of the maximal ideal of {lean}`T` over {lean}`S`. -/
theorem map_maximalIdeal_eq_pow_ramificationIdx
    (h : (maximalIdeal S).map (algebraMap S T) ≠ ⊥) :
    (maximalIdeal S).map (algebraMap S T) =
      maximalIdeal T ^ (maximalIdeal T).ramificationIdx S := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible T
  obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible h hϖ
  have hpow : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T ^ n := by
    rw [hn, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [ramificationIdx_eq_of_map_maximalIdeal_eq_pow hpow, hpow]

/-- For a local homomorphism $`A \to B` of discrete valuation rings with uniformizers {lean}`π` and
{lean}`ϖ` such that {lean}`algebraMap A B π ≠ 0`, the image of {lean}`π` in {lean}`B` is a unit
times {lean}`ϖ ^ (maximalIdeal B).ramificationIdx A`. -/
theorem exists_unit_mul_pow_ramificationIdx {A B : Type*} [CommRing A] [IsDomain A]
    [_root_.IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
    [_root_.IsDiscreteValuationRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    {π : A} (hπ : Irreducible π) (hπB : algebraMap A B π ≠ 0)
    {ϖ : B} (hϖ : Irreducible ϖ) :
    ∃ u : Bˣ, algebraMap A B π = ↑u * ϖ ^ (maximalIdeal B).ramificationIdx A := by
  have hmap_ne : (maximalIdeal A).map (algebraMap A B) ≠ ⊥ := fun hbot ↦
    hπB (Ideal.mem_bot.mp
      (hbot ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal π).mpr hπ.not_isUnit)))
  have hmap := map_maximalIdeal_eq_pow_ramificationIdx hmap_ne
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hmap
  nth_rw 1 [hϖ.maximalIdeal_eq] at hmap
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at hmap
  obtain ⟨u, hu⟩ := hmap.symm
  exact ⟨u, by rw [← hu, mul_comm]⟩

/-- For a discrete valuation ring {lean}`A` with uniformizer {lean}`π` and a prime {lean}`P` of an
{lean}`A`-algebra {lean}`C` lying over {lean}`maximalIdeal A` whose localization is a discrete
valuation ring with uniformizer {lean}`ϖ` in which {lean}`π` does not vanish, the image of {lean}`π`
in {lean}`Localization.AtPrime P` is a unit times {lean}`ϖ ^ P.ramificationIdx A`. -/
theorem exists_unit_mul_pow_ramificationIdx_localization
    {A C : Type*} [CommRing A] [IsDomain A] [_root_.IsDiscreteValuationRing A]
    [CommRing C] [Algebra A C]
    {π : A} (hπ : Irreducible π) (P : Ideal C) [P.IsPrime] [P.LiesOver (maximalIdeal A)]
    [IsDomain (Localization.AtPrime P)] [_root_.IsDiscreteValuationRing (Localization.AtPrime P)]
    (hπP : algebraMap A (Localization.AtPrime P) π ≠ 0)
    {ϖ : Localization.AtPrime P} (hϖ : Irreducible ϖ) :
    ∃ u : (Localization.AtPrime P)ˣ,
      algebraMap A (Localization.AtPrime P) π = ↑u * ϖ ^ P.ramificationIdx A := by
  let B := Localization.AtPrime P
  have : IsLocalHom (algebraMap A B) := by
    apply ((local_hom_tfae (algebraMap A B)).out 5 1).mp
    rw [IsScalarTower.algebraMap_eq A C B, ← Ideal.comap_comap, ← Ideal.under_def C,
      IsLocalization.AtPrime.under_maximalIdeal B P, ← Ideal.under_def,
      ← Ideal.over_def P (maximalIdeal A)]
  obtain ⟨u, hu⟩ := exists_unit_mul_pow_ramificationIdx hπ hπP hϖ
  have hmap_ne : (maximalIdeal A).map (algebraMap A B) ≠ ⊥ := fun hbot ↦
    hπP (Ideal.mem_bot.mp
      (hbot ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal π).mpr hπ.not_isUnit)))
  have he : P.ramificationIdx A = (maximalIdeal B).ramificationIdx A :=
    Ideal.IsDedekindDomain.ramificationIdx_eq_of_map_eq_pow (maximalIdeal A) P _
      (map_maximalIdeal_eq_pow_ramificationIdx hmap_ne)
  exact ⟨u, he ▸ hu⟩

end

section Extension

variable {S T : Type*} [CommRing S] [IsDomain S] [_root_.IsDiscreteValuationRing S]
  [CommRing T] [IsDomain T] [_root_.IsDiscreteValuationRing T] [Algebra S T]
  [IsLocalHom (algebraMap S T)] [FaithfulSMul S T]

/-- For an extension of discrete valuation rings with ramification index $`e` and a uniformizer
{lean}`ϖ` of {lean}`T`, the extension to {lean}`T` of the maximal ideal of {lean}`S` consists of the
multiples of $`\varpi^e`. -/
theorem mem_map_maximalIdeal_iff {ϖ : T} (hϖ : Irreducible ϖ) {x : T} :
    x ∈ (maximalIdeal S).map (algebraMap S T) ↔ ϖ ^ (maximalIdeal T).ramificationIdx S ∣ x := by
  obtain ⟨π, hπ⟩ := exists_irreducible S
  have hne : (maximalIdeal S).map (algebraMap S T) ≠ ⊥ := by
    simp [hπ.maximalIdeal_eq, Ideal.map_span, hπ.ne_zero]
  rw [map_maximalIdeal_eq_pow_ramificationIdx hne, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

/-- For an extension of discrete valuation rings, the additive valuation of {lean}`T` restricts to
$`e` times that of {lean}`S`, where $`e` is the ramification index of the maximal ideal of {lean}`T`
over {lean}`S`. -/
theorem addVal_algebraMap (s : S) :
    addVal T (algebraMap S T s) = (maximalIdeal T).ramificationIdx S • addVal S s := by
  obtain ⟨π, hπ⟩ := exists_irreducible S
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible T
  set e := (maximalIdeal T).ramificationIdx S
  -- `π T = 𝔪_T ^ e = ϖ ^ e T`, so `π` and `ϖ ^ e` are associated in `T`.
  have hne : (maximalIdeal S).map (algebraMap S T) ≠ ⊥ := by
    simp [hπ.maximalIdeal_eq, Ideal.map_span, hπ.ne_zero]
  have hmap : Ideal.span {algebraMap S T π} = Ideal.span {ϖ ^ e} := by
    have h : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T ^ e :=
      map_maximalIdeal_eq_pow_ramificationIdx hne
    simpa [hπ.maximalIdeal_eq, hϖ.maximalIdeal_eq, Ideal.map_span, Ideal.span_singleton_pow]
      using h
  have hval : addVal T (algebraMap S T π) = e := by
    rw [(addVal_eq_iff_associated _ _).2 (Ideal.span_singleton_eq_span_singleton.1 hmap),
      hϖ.addVal_pow]
  rcases eq_or_ne s 0 with rfl | hs
  · -- `e ≠ 0`, so `e • ⊤ = ⊤`.
    have he : e ≠ 0 := (Ideal.ramificationIdx_pos_of_isDedekindDomain' (p := maximalIdeal S) _
      (not_a_field S)).ne'
    simp [he]
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hs hπ
  simp [hπ, hval, addVal_eq_zero_iff.2 (u.isUnit.map (algebraMap S T)), nsmul_eq_mul, mul_comm]

end Extension

end TauCeti.IsDiscreteValuationRing
