/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
public import TauCeti.RingTheory.Localization.AsSubring
public import TauCeti.RingTheory.Localization.Subalgebra.Membership
import scripts.DocRoles

set_option doc.verso true

/-!
# The localization of a holomorphy ring away from a function

Let $`F / k` be an algebraic function field, $`S` a set of places of $`F / k` and $`\mathcal{O}_S`
its holomorphy ring. For a nonzero $`x \in \mathcal{O}_S`, inverting $`x` gives the localization
$`\mathcal{O}_S[1/x]`, realized inside $`F` by Mathlib's {name}`Localization.subalgebra.ofField`.
This file identifies it: $`\mathcal{O}_S[1/x]` is the holomorphy ring of the places of $`S` at which
$`x^{-1}` is regular. A function regular at those places has its poles on $`S` only among the
finitely many zeros of $`x`, so a sufficiently high power of $`x` clears them
({name}`TauCeti.exists_pow_mul_mem_holomorphyRing`).

The identification is stated for a subalgebra $`A` of $`F` that is, as a set, the holomorphy ring of
$`S`, so that it applies to the affine models of $`F / k` as well as to $`\mathcal{O}_S` itself.
When $`A` is a Dedekind domain, the places of the localization's finite chart are its height one
primes.

## Main results

* {forward}`TauCeti.coe_ofField_powers_eq_holomorphyRing`: if a subalgebra $`A` of $`F` is the
  holomorphy ring of a set $`S` of places and $`x \in A`, then the localization
  $`A[1/x] \subseteq F` is the holomorphy ring of the places of $`S` at which $`x^{-1}` is regular;
  {forward}`TauCeti.mem_ofField_powers_iff_forall_mem_integers` is the membership form.
* {forward}`TauCeti.isLocalization_away_holomorphyRing_inter`: the same statement with the
  localization realized as a holomorphy ring rather than inside
  {name}`Localization.subalgebra.ofField`: the holomorphy ring of the places of $`S` at which
  $`x^{-1}` is regular is a localization of $`\mathcal{O}_S` away from $`x`, for any algebra
  structure compatible with the inclusions into $`F`.
* {forward}`TauCeti.forall_algebraMap_mem_integers_ofField_powers_iff`: the finite chart of
  $`A[1/x]` is the set of places of $`S` at which $`x^{-1}` is regular.
* {forward}`TauCeti.ofFieldPowersHeightOneSpectrumEquiv`: for a Dedekind $`A`, the places of that
  chart are the height one primes of $`A[1/x]`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Section III.2.
-/

public section

open IsDedekindDomain Localization.subalgebra

open scoped nonZeroDivisors

namespace TauCeti

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

variable {R : Type*} [CommRing R] [Algebra R F] {A : Subalgebra R F} [IsFractionRing A F]
  {S : Set (Place k F)}

/-- *$`\mathcal{O}_S[1/x]` is the holomorphy ring of the places of {lean}`S` at which $`x^{-1}` is
regular.* Stated for a subalgebra {lean}`A` of {lean}`F` that is, as a set, the holomorphy ring of
{lean}`S`, so that it applies to the affine model $`R_x` as well as to $`\mathcal{O}_S` itself. -/
theorem coe_ofField_powers_eq_holomorphyRing (hF : IsFunctionField k F)
    (hA : (A : Set F) = (holomorphyRing S : Set F)) (x : A) (hx : Submonoid.powers x ≤ A⁰) :
    (ofField F (Submonoid.powers x) hx : Set F) =
      holomorphyRing (S ∩ {P : Place k F | (x : F)⁻¹ ∈ P.integers}) := by
  have hA' : ∀ y : F, y ∈ A ↔ y ∈ holomorphyRing S := fun y ↦ by
    rw [← SetLike.mem_coe, hA, SetLike.mem_coe]
  have hx0 : (x : F) ≠ 0 := fun h ↦
    nonZeroDivisors.ne_zero (hx (Submonoid.mem_powers x)) (Subtype.ext h)
  ext z
  have hmem : z ∈ ofField F (Submonoid.powers x) hx ↔
      ∃ n : ℕ, algebraMap A F x ^ n * z ∈ Set.range (algebraMap A F) := by
    rw [ofField_eq, TauCeti.IsLocalization.mem_subalgebra_iff_exists_pow_mul_mem_range x]
  rw [SetLike.mem_coe, hmem, ← RingHom.coe_range, Subalgebra.range_algebraMap, SetLike.mem_coe,
    mem_holomorphyRing_iff]
  simp only [SetLike.mem_coe, Subalgebra.mem_toSubring, Subalgebra.algebraMap_apply, hA',
    mem_holomorphyRing_iff,
    Set.mem_inter_iff, Set.mem_ofPred_eq, and_imp]
  constructor
  · rintro ⟨n, hn⟩ P hP hPx
    have hz : z = (x : F)⁻¹ ^ n * ((x : F) ^ n * z) := by
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hx0), one_mul]
    rw [hz]
    exact mul_mem (pow_mem hPx n) (hn P hP)
  · intro h
    obtain ⟨n, hn⟩ :=
      exists_pow_mul_mem_holomorphyRing hF ((hA' x).mp x.property) fun P hP hPx ↦ h P hP hPx
    exact ⟨n, mem_holomorphyRing_iff.mp hn⟩

/-- *Membership in $`\mathcal{O}_S[1/x]`*: a function lies in the localization exactly when it is
regular at every place of {lean}`S` at which $`x^{-1}` is regular. -/
theorem mem_ofField_powers_iff_forall_mem_integers (hF : IsFunctionField k F)
    (hA : (A : Set F) = (holomorphyRing S : Set F)) (x : A) (hx : Submonoid.powers x ≤ A⁰)
    {z : F} :
    z ∈ ofField F (Submonoid.powers x) hx ↔
      ∀ P ∈ S, (x : F)⁻¹ ∈ P.integers → z ∈ P.integers := by
  rw [← SetLike.mem_coe, coe_ofField_powers_eq_holomorphyRing hF hA x hx, SetLike.mem_coe,
    mem_holomorphyRing_iff]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_imp]

/-- *The finite chart of $`\mathcal{O}_S[1/x]`*: a place is finite on the localization exactly when
it belongs to {lean}`S` and $`x^{-1}` is regular there. -/
theorem forall_algebraMap_mem_integers_ofField_powers_iff (hF : IsFunctionField k F)
    (hA : (A : Set F) = (holomorphyRing S : Set F)) (x : A) (hx : Submonoid.powers x ≤ A⁰)
    {P : Place k F} :
    (∀ a : ofField F (Submonoid.powers x) hx, algebraMap _ F a ∈ P.integers) ↔
      P ∈ S ∩ {P : Place k F | (x : F)⁻¹ ∈ P.integers} := by
  rw [← coe_holomorphyRing_subset_integers_iff hF,
    ← coe_ofField_powers_eq_holomorphyRing hF hA x hx]
  exact ⟨fun h a ha ↦ h ⟨a, ha⟩, fun h a ↦ h a.property⟩

/-- *$`\mathcal{O}_S[1/x]` is a holomorphy ring, as a localization*: for a nonzero
$`x \in \mathcal{O}_S`, the holomorphy ring of the places of {lean}`S` at which $`x^{-1}` is regular
is the localization of $`\mathcal{O}_S` away from {lean}`x`. The algebra structure may be any one
compatible with the inclusions into {lean}`F`, which forces it to be the inclusion. The set
{lean}`T` is a parameter so that the statement applies to sets of places that are only
propositionally of the form $`S \cap \{P \mid x^{-1} \in \mathcal{O}_P\}`. -/
theorem isLocalization_away_holomorphyRing_inter (hF : IsFunctionField k F)
    {S T : Set (Place k F)} (x : holomorphyRing S) (hx : (x : F) ≠ 0)
    (hT : T = S ∩ {P : Place k F | (x : F)⁻¹ ∈ P.integers})
    [Algebra (holomorphyRing S) (holomorphyRing T)]
    [IsScalarTower (holomorphyRing S) (holomorphyRing T) F] :
    IsLocalization.Away x (holomorphyRing T) := by
  have hcoe (a : holomorphyRing S) :
      (algebraMap (holomorphyRing S) (holomorphyRing T) a : F) = a :=
    (IsScalarTower.algebraMap_apply (holomorphyRing S) (holomorphyRing T) F a).symm
  subst hT
  refine ⟨?_, fun z ↦ ?_, fun {a b} h ↦ ⟨1, ?_⟩⟩
  · -- `x⁻¹` is regular at every place of `T`, so `x` is a unit of `𝒪_T`.
    rintro ⟨_, n, rfl⟩
    refine IsUnit.of_mul_eq_one
      (⟨(x : F)⁻¹, mem_holomorphyRing_iff.mpr fun P hP ↦ hP.2⟩ ^ n) (Subtype.ext ?_)
    simp [hcoe, mul_inv_cancel₀ (pow_ne_zero n hx)]
  · obtain ⟨n, hn⟩ := exists_pow_mul_mem_holomorphyRing hF x.property (z := z)
      fun P hP hPx ↦ mem_holomorphyRing_iff.mp z.property P ⟨hP, hPx⟩
    refine ⟨⟨⟨_, hn⟩, ⟨x ^ n, n, rfl⟩⟩, Subtype.ext ?_⟩
    simp [hcoe, mul_comm]
  · have := congrArg (fun z : holomorphyRing _ ↦ (z : F)) h
    simp only [hcoe] at this
    simp [Subtype.ext this]

variable [Algebra k A] [IsScalarTower k A F] [IsDedekindDomain A]

/-- *The height one primes of $`\mathcal{O}_S[1/x]` are the places of {lean}`S` at which $`x^{-1}`
is regular*, for a Dedekind $`\mathcal{O}_S`: {name}`TauCeti.Place.heightOneSpectrumEquiv` for the
localization, read along the identification of its finite chart. -/
noncomputable def ofFieldPowersHeightOneSpectrumEquiv (hF : IsFunctionField k F)
    (hA : (A : Set F) = (holomorphyRing S : Set F)) (x : A) (hx : Submonoid.powers x ≤ A⁰) :
    ↥(S ∩ {P : Place k F | (x : F)⁻¹ ∈ P.integers}) ≃
      HeightOneSpectrum (ofField F (Submonoid.powers x) hx) :=
  (Equiv.subtypeEquivRight fun _ ↦
      (forall_algebraMap_mem_integers_ofField_powers_iff hF hA x hx).symm).trans
    (Place.heightOneSpectrumEquiv k F _)

@[simp]
theorem ofFieldPowersHeightOneSpectrumEquiv_apply (hF : IsFunctionField k F)
    (hA : (A : Set F) = (holomorphyRing S : Set F)) (x : A) (hx : Submonoid.powers x ≤ A⁰)
    (P : ↥(S ∩ {P : Place k F | (x : F)⁻¹ ∈ P.integers})) :
    ofFieldPowersHeightOneSpectrumEquiv hF hA x hx P =
      (P : Place k F).center
        ((forall_algebraMap_mem_integers_ofField_powers_iff hF hA x hx).mpr P.property) :=
  Place.heightOneSpectrumEquiv_apply k F _

@[simp]
theorem coe_ofFieldPowersHeightOneSpectrumEquiv_symm_apply (hF : IsFunctionField k F)
    (hA : (A : Set F) = (holomorphyRing S : Set F)) (x : A) (hx : Submonoid.powers x ≤ A⁰)
    (𝔭 : HeightOneSpectrum (ofField F (Submonoid.powers x) hx)) :
    ((ofFieldPowersHeightOneSpectrumEquiv hF hA x hx).symm 𝔭 : Place k F) =
      Place.ofPrime k F 𝔭 :=
  Place.coe_heightOneSpectrumEquiv_symm_apply k F 𝔭

end TauCeti
