/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.Teichmuller.Basic
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Teichmüller lifts of residual characters

Let $`R` be a Henselian local ring whose residue field $`k` is finite, of cardinality $`q`; the ring
of integers of a nonarchimedean local field is the case of interest. A _residual character_ of a
monoid $`\Gamma`, typically a group, is a homomorphism $`\psi : \Gamma \to k^\times`. Its
*Teichmüller lift* $`\omega_R(\psi)` ({forward}`TauCeti.teichmullerCharacter` applied to $`R` and
$`\psi`), a monoid homomorphism from $`\Gamma` to $`R^\times`, is $`\psi` followed by the
Teichmüller lift $`\omega_R` (the monoid homomorphism {name}`TauCeti.teichmuller` applied to $`R`,
from $`k^\times` to $`R^\times`).

It reduces to $`\psi` ({forward}`TauCeti.unitsMap_residue_comp_teichmullerCharacter`), takes values
in the $`(q - 1)`-st roots of unity, and is the unique lift of $`\psi` with this property
({forward}`TauCeti.eq_teichmullerCharacter_iff`); a lift of infinite order, or of finite order
divisible by the residue characteristic, is not excluded by reducing to $`\psi` alone. The lift is
multiplicative in $`\psi`, sends the trivial character to the trivial character and inverses to
inverses, and has the same kernel as $`\psi` ({forward}`TauCeti.ker_teichmullerCharacter`). Since
{name}`TauCeti.teichmuller` $`R` and {forward}`TauCeti.teichmullerCharacterHom` are injective, it
preserves order both pointwise ({forward}`TauCeti.orderOf_teichmullerCharacter_apply`) and in the
character group ({forward}`TauCeti.orderOf_teichmullerCharacter`). For a topological group $`\Gamma`
and $`\psi` with open kernel it is continuous for every topology on $`R^x`
({forward}`TauCeti.continuous_teichmullerCharacter`), and
{forward}`TauCeti.teichmullerContinuousCharacter` bundles it as a continuous character. It does not
depend on the coefficient ring: a local homomorphism $`f : R \to S` carries the lift of $`\psi` to
the lift in $`S` of $`\psi` followed by the induced map of residue fields
({forward}`TauCeti.unitsMap_comp_teichmullerCharacter`). A surjective residual character lifts to a
character of order exactly $`q - 1` ({forward}`TauCeti.orderOf_teichmullerCharacter_of_surjective`).

Every character $`\chi`, a monoid homomorphism from $`\Gamma` to $`R^\times`, factors uniquely as
$`\chi = \omega(\chi_0) \cdot \langle\chi\rangle`, the product of the Teichmüller lift of its
reduction $`\chi_0` and a character $`\langle\chi\rangle = \omega(\chi_0)^{-1} \chi` with values in
the principal units $`1 + \mathfrak{m}` ({forward}`TauCeti.principalUnitCharacter`,
{forward}`TauCeti.teichmullerCharacter_mul_principalUnitCharacter`,
{forward}`TauCeti.eq_teichmullerCharacter_and_eq_principalUnitCharacter`). The principal-unit part
is multiplicative in $`\chi` ({forward}`TauCeti.principalUnitCharacterHom`) and is trivial exactly
on Teichmüller lifts ({forward}`TauCeti.principalUnitCharacter_eq_one_iff`). It is idempotent
({forward}`TauCeti.principalUnitCharacter_principalUnitCharacter`), independent of the coefficient
ring ({forward}`TauCeti.unitsMap_comp_principalUnitCharacter`), and continuous when $`\chi` is
continuous and its reduction has open kernel ({forward}`TauCeti.continuous_principalUnitCharacter`,
{forward}`TauCeti.principalUnitContinuousCharacter`). For the $`p`-adic cyclotomic character this is
$`\chi_p = \omega \cdot \langle\chi_p\rangle` with $`\langle\chi_p\rangle` valued in
$`1 + p\mathbb{Z}_p`.

## Main definitions

* {forward}`TauCeti.teichmullerCharacter`: the Teichmüller lift (a monoid homomorphism from
  $`\Gamma` to $`R^\times`) of a residual character.
* {forward}`TauCeti.teichmullerContinuousCharacter`: the Teichmüller lift (a continuous monoid
  homomorphism from $`\Gamma` to $`R^\times`) of a residual character with open kernel.
* {forward}`TauCeti.principalUnitCharacter`: the principal-unit part
  $`\langle\chi\rangle = \omega(\chi_0)^{-1} \chi` of a character.
* {forward}`TauCeti.principalUnitContinuousCharacter`: the principal-unit part (a continuous monoid
  homomorphism from $`G` to $`R^\times`) of a continuous character whose reduction has open kernel.

## Main results

* {forward}`TauCeti.unitsMap_residue_comp_teichmullerCharacter`: the lift reduces to $`\psi`.
* {forward}`TauCeti.eq_teichmullerCharacter_iff`: it is the unique lift with values in
  $`\mu_{q-1}(R)`.
* {forward}`TauCeti.ker_teichmullerCharacter`,
  {forward}`TauCeti.orderOf_teichmullerCharacter_apply`,
  {forward}`TauCeti.orderOf_teichmullerCharacter`: same kernel and same order as $`\psi`.
* {forward}`TauCeti.continuous_teichmullerCharacter`: continuity for $`\psi` with open kernel.
* {forward}`TauCeti.unitsMap_comp_teichmullerCharacter`: independence of the coefficient ring.
* {forward}`TauCeti.orderOf_teichmullerCharacter_of_surjective`: a surjective residual character
  lifts to a character of order $`q - 1`.
* {forward}`TauCeti.teichmullerCharacter_mul_principalUnitCharacter`,
  {forward}`TauCeti.eq_teichmullerCharacter_and_eq_principalUnitCharacter`: the decomposition
  $`\chi = \omega(\chi_0) \cdot \langle\chi\rangle` and its uniqueness.

## References

* C. Khare and J.-P. Wintenberger, _Serre's modularity conjecture (I)_, Invent. Math. 178 (2009),
  §1.5, p. 4.
-/

public section

noncomputable section

namespace TauCeti

open IsLocalRing

variable (R : Type*) [CommRing R] [HenselianLocalRing R] [Finite (ResidueField R)]
  {Γ : Type*} [Monoid Γ]

/-- The *Teichmüller lift* of a residual character monoid homomorphism $`\psi` from $`\Gamma` to
$`k^\times`: {lean}`ψ` followed by the Teichmüller lift from $`k^\times` to $`R^\times`. -/
def teichmullerCharacter (ψ : Γ →* (ResidueField R)ˣ) : Γ →* Rˣ :=
  (teichmuller R).comp ψ

variable {R}

@[simp]
theorem teichmullerCharacter_apply (ψ : Γ →* (ResidueField R)ˣ) (g : Γ) :
    teichmullerCharacter R ψ g = teichmuller R (ψ g) :=
  (rfl)

/-- The Teichmüller lift of {lean}`ψ` reduces to {lean}`ψ`. -/
theorem residue_teichmullerCharacter_apply (ψ : Γ →* (ResidueField R)ˣ) (g : Γ) :
    residue R (teichmullerCharacter R ψ g : R) = ψ g :=
  residue_teichmuller R (ψ g)

/-- The Teichmüller lift of {lean}`ψ` reduces to {lean}`ψ`, as characters. -/
@[simp]
theorem unitsMap_residue_comp_teichmullerCharacter (ψ : Γ →* (ResidueField R)ˣ) :
    (Units.map (residue R : R →* ResidueField R)).comp (teichmullerCharacter R ψ) = ψ :=
  MonoidHom.ext fun g ↦ unitsMap_residue_teichmuller R (ψ g)

/-- The Teichmüller lift takes values in the $`(q - 1)`-st roots of unity. -/
theorem teichmullerCharacter_apply_pow_card_sub_one (ψ : Γ →* (ResidueField R)ˣ) (g : Γ) :
    teichmullerCharacter R ψ g ^ (Nat.card (ResidueField R) - 1) = 1 :=
  teichmuller_pow_card_sub_one R (ψ g)

/-- *Uniqueness of the Teichmüller lift*: a character {lean}`χ : Γ →* Rˣ` is the Teichmüller lift of
{lean}`ψ` exactly when it reduces to {lean}`ψ` and takes values in the $`(q - 1)`-st roots of unity.
-/
theorem eq_teichmullerCharacter_iff {ψ : Γ →* (ResidueField R)ˣ} {χ : Γ →* Rˣ} :
    χ = teichmullerCharacter R ψ ↔
      (∀ g, χ g ^ (Nat.card (ResidueField R) - 1) = 1) ∧
        (Units.map (residue R : R →* ResidueField R)).comp χ = ψ := by
  refine ⟨?_, fun ⟨hpow, hres⟩ ↦ MonoidHom.ext fun g ↦ ?_⟩
  · rintro rfl
    exact ⟨teichmullerCharacter_apply_pow_card_sub_one ψ,
      unitsMap_residue_comp_teichmullerCharacter ψ⟩
  · refine ((teichmuller_eq_iff R).2 ⟨hpow g, ?_⟩).symm
    simp [← hres]

variable (R) in
/-- The Teichmüller lift of the trivial character is trivial. -/
@[simp]
theorem teichmullerCharacter_one : teichmullerCharacter R (1 : Γ →* (ResidueField R)ˣ) = 1 :=
  MonoidHom.comp_one _

/-- The Teichmüller lift is multiplicative in the residual character. -/
@[simp]
theorem teichmullerCharacter_mul (ψ φ : Γ →* (ResidueField R)ˣ) :
    teichmullerCharacter R (ψ * φ) = teichmullerCharacter R ψ * teichmullerCharacter R φ :=
  MonoidHom.comp_mul _ _ _

/-- The Teichmüller lift of the inverse character is the inverse of the lift. -/
@[simp]
theorem teichmullerCharacter_inv (ψ : Γ →* (ResidueField R)ˣ) :
    teichmullerCharacter R ψ⁻¹ = (teichmullerCharacter R ψ)⁻¹ :=
  MonoidHom.comp_inv _ _

variable (R Γ) in
/-- The Teichmüller lift as a homomorphism of character groups. -/
def teichmullerCharacterHom : (Γ →* (ResidueField R)ˣ) →* (Γ →* Rˣ) :=
  MonoidHom.compHom (teichmuller R)

@[simp]
theorem teichmullerCharacterHom_apply (ψ : Γ →* (ResidueField R)ˣ) :
    teichmullerCharacterHom R Γ ψ = teichmullerCharacter R ψ :=
  (rfl)

/-- The Teichmüller lift is injective on residual characters. -/
theorem teichmullerCharacter_injective :
    Function.Injective (teichmullerCharacter R : (Γ →* (ResidueField R)ˣ) → (Γ →* Rˣ)) :=
  fun ψ φ h ↦ by
    rw [← unitsMap_residue_comp_teichmullerCharacter ψ, h,
      unitsMap_residue_comp_teichmullerCharacter]

/-- The Teichmüller lift has the same kernel as the residual character. -/
@[simp]
theorem ker_teichmullerCharacter {G : Type*} [Group G] (ψ : G →* (ResidueField R)ˣ) :
    (teichmullerCharacter R ψ).ker = ψ.ker :=
  MonoidHom.ker_comp_of_injective ψ (teichmuller R) (teichmuller_injective R)

/-- The Teichmüller lift of {lean}`ψ` has the same order as {lean}`ψ` at every element. -/
theorem orderOf_teichmullerCharacter_apply (ψ : Γ →* (ResidueField R)ˣ) (g : Γ) :
    orderOf (teichmullerCharacter R ψ g) = orderOf (ψ g) :=
  orderOf_injective (teichmuller R) (teichmuller_injective R) (ψ g)

/-- The Teichmüller lift of {lean}`ψ` has the same order as {lean}`ψ` in the group of characters. -/
@[simp]
theorem orderOf_teichmullerCharacter (ψ : Γ →* (ResidueField R)ˣ) :
    orderOf (teichmullerCharacter R ψ) = orderOf ψ :=
  orderOf_injective (teichmullerCharacterHom R Γ) teichmullerCharacter_injective ψ

/-- *Continuity of the Teichmüller lift*: for a residual character with open kernel, the lift is
continuous for every topology on $`R^x`. -/
theorem continuous_teichmullerCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [TopologicalSpace Rˣ] {ψ : G →* (ResidueField R)ˣ}
    (hψ : IsOpen (ψ.ker : Set G)) :
    Continuous (teichmullerCharacter R ψ) :=
  (teichmullerCharacter R ψ).continuous_of_isOpen_ker (by rwa [ker_teichmullerCharacter])

variable (R) in
/-- The Teichmüller lift of a residual character with open kernel, as a continuous character for
any topology on $`R^x`. -/
def teichmullerContinuousCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [TopologicalSpace Rˣ] (ψ : G →* (ResidueField R)ˣ)
    (hψ : IsOpen (ψ.ker : Set G)) : G →ₜ* Rˣ where
  toMonoidHom := teichmullerCharacter R ψ
  continuous_toFun := continuous_teichmullerCharacter hψ

@[simp]
theorem coe_teichmullerContinuousCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [TopologicalSpace Rˣ] {ψ : G →* (ResidueField R)ˣ}
    (hψ : IsOpen (ψ.ker : Set G)) :
    (teichmullerContinuousCharacter R ψ hψ : G →* Rˣ) = teichmullerCharacter R ψ :=
  (rfl)

@[simp]
theorem teichmullerContinuousCharacter_apply {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [TopologicalSpace Rˣ] {ψ : G →* (ResidueField R)ˣ}
    (hψ : IsOpen (ψ.ker : Set G)) (g : G) :
    teichmullerContinuousCharacter R ψ hψ g = teichmuller R (ψ g) :=
  (rfl)

/-- *Independence of the coefficient ring.* A local homomorphism $`f : R \to S` carries the
Teichmüller lift of {lean}`ψ` to the Teichmüller lift of {lean}`ψ` followed by the induced map of
residue fields. -/
@[simp]
theorem unitsMap_comp_teichmullerCharacter {S : Type*} [CommRing S] [HenselianLocalRing S]
    [Finite (ResidueField S)] (f : R →+* S) [IsLocalHom f] (ψ : Γ →* (ResidueField R)ˣ) :
    (Units.map (f : R →* S)).comp (teichmullerCharacter R ψ) =
      teichmullerCharacter S
        ((Units.map (ResidueField.map f : ResidueField R →* ResidueField S)).comp ψ) :=
  MonoidHom.ext fun g ↦ unitsMap_teichmuller f (ψ g)

/-- *A surjective residual character lifts to a character of order $`q - 1`*: the unit group of
the finite residue field is cyclic of order $`q - 1`, and a character onto it has that order. -/
theorem orderOf_teichmullerCharacter_of_surjective {ψ : Γ →* (ResidueField R)ˣ}
    (hψ : Function.Surjective ψ) :
    orderOf (teichmullerCharacter R ψ) = Nat.card (ResidueField R) - 1 := by
  have : Fintype (ResidueField R) := Fintype.ofFinite _
  rw [orderOf_teichmullerCharacter, ← Nat.card_units]
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := (ResidueField R)ˣ)
  obtain ⟨g, rfl⟩ := hψ x
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · exact MonoidHom.ext fun h ↦ by simp [pow_card_eq_one']
  · rw [← orderOf_eq_card_of_forall_mem_zpowers hx]
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]

/-! ### The principal-unit part of a character -/

section PrincipalUnit

variable (R) in
/-- The *principal-unit part* $`\langle\chi\rangle = \omega(\chi_0)^{-1} \chi` of a character
{lean}`χ : Γ →* Rˣ`, where $`\omega(\chi_0)` is the Teichmüller lift of the reduction $`\chi_0` of
{lean}`χ`. It takes values in the principal units $`1 + \mathfrak{m}`
({forward}`TauCeti.principalUnitCharacter_apply_mem_principalUnitGroup`). -/
def principalUnitCharacter (χ : Γ →* Rˣ) : Γ →* Rˣ :=
  (teichmullerCharacter R ((Units.map (residue R : R →* ResidueField R)).comp χ))⁻¹ * χ

theorem principalUnitCharacter_apply (χ : Γ →* Rˣ) (g : Γ) :
    principalUnitCharacter R χ g =
      (teichmuller R (Units.map (residue R : R →* ResidueField R) (χ g)))⁻¹ * χ g := by
  rw [principalUnitCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply, teichmullerCharacter_apply,
    MonoidHom.comp_apply]

/-- *The Teichmüller decomposition of a character*:
$`\chi = \omega(\chi_0) \cdot \langle\chi\rangle`. -/
@[simp]
theorem teichmullerCharacter_mul_principalUnitCharacter (χ : Γ →* Rˣ) :
    teichmullerCharacter R ((Units.map (residue R : R →* ResidueField R)).comp χ) *
      principalUnitCharacter R χ = χ := by
  rw [principalUnitCharacter]
  ext g
  simp

/-- The principal-unit part of a character reduces to the trivial character. -/
@[simp]
theorem unitsMap_residue_comp_principalUnitCharacter (χ : Γ →* Rˣ) :
    (Units.map (residue R : R →* ResidueField R)).comp (principalUnitCharacter R χ) = 1 := by
  rw [principalUnitCharacter, MonoidHom.comp_mul, MonoidHom.comp_inv,
    unitsMap_residue_comp_teichmullerCharacter, inv_mul_cancel]

/-- The principal-unit part of a character takes values in the principal units $`1 + \mathfrak{m}`.
-/
@[simp]
theorem residue_principalUnitCharacter_apply (χ : Γ →* Rˣ) (g : Γ) :
    residue R (principalUnitCharacter R χ g : R) = 1 := by
  have h := DFunLike.congr_fun (unitsMap_residue_comp_principalUnitCharacter χ) g
  rw [MonoidHom.comp_apply, MonoidHom.one_apply] at h
  simpa only [Units.coe_map, Units.val_one, MonoidHom.coe_ofClass] using congrArg Units.val h

/-- The principal-unit part of a character takes values in the principal unit group
$`1 + \mathfrak{m}`. -/
theorem principalUnitCharacter_apply_mem_principalUnitGroup (χ : Γ →* Rˣ) (g : Γ) :
    principalUnitCharacter R χ g ∈ (maximalIdeal R).principalUnitGroup := by
  rw [Ideal.mem_principalUnitGroup, ← residue_eq_zero_iff, map_sub,
    residue_principalUnitCharacter_apply, map_one, sub_self]

variable (R Γ) in
/-- The principal-unit part of the trivial character is trivial. -/
@[simp]
theorem principalUnitCharacter_one : principalUnitCharacter R (1 : Γ →* Rˣ) = 1 := by
  ext g
  simp only [principalUnitCharacter_apply, MonoidHom.one_apply, map_one, inv_one, mul_one]

/-- The principal-unit part is multiplicative in the character. -/
@[simp]
theorem principalUnitCharacter_mul (χ φ : Γ →* Rˣ) :
    principalUnitCharacter R (χ * φ) = principalUnitCharacter R χ * principalUnitCharacter R φ := by
  ext g
  simp only [principalUnitCharacter_apply, MonoidHom.mul_apply, map_mul, mul_inv,
    mul_mul_mul_comm]

/-- The principal-unit part of the inverse character is the inverse of the principal-unit part. -/
@[simp]
theorem principalUnitCharacter_inv (χ : Γ →* Rˣ) :
    principalUnitCharacter R χ⁻¹ = (principalUnitCharacter R χ)⁻¹ := by
  ext g
  simp only [principalUnitCharacter_apply, MonoidHom.inv_apply, map_inv, mul_inv]

variable (R Γ) in
/-- The principal-unit part as a homomorphism of character groups. -/
def principalUnitCharacterHom : (Γ →* Rˣ) →* (Γ →* Rˣ) :=
  MonoidHom.mk' (principalUnitCharacter R) principalUnitCharacter_mul

@[simp]
theorem principalUnitCharacterHom_apply (χ : Γ →* Rˣ) :
    principalUnitCharacterHom R Γ χ = principalUnitCharacter R χ :=
  (rfl)

/-- A character has trivial principal-unit part exactly when it is the Teichmüller lift of its
reduction. -/
theorem principalUnitCharacter_eq_one_iff {χ : Γ →* Rˣ} :
    principalUnitCharacter R χ = 1 ↔
      χ = teichmullerCharacter R ((Units.map (residue R : R →* ResidueField R)).comp χ) := by
  rw [principalUnitCharacter, inv_mul_eq_one (G := Γ →* Rˣ), eq_comm]

/-- The Teichmüller lift of a residual character has trivial principal-unit part. -/
@[simp]
theorem principalUnitCharacter_teichmullerCharacter (ψ : Γ →* (ResidueField R)ˣ) :
    principalUnitCharacter R (teichmullerCharacter R ψ) = 1 := by
  rw [principalUnitCharacter_eq_one_iff, unitsMap_residue_comp_teichmullerCharacter]

/-- The principal-unit part is idempotent: the principal-unit part of $`\langle\chi\rangle` is
$`\langle\chi\rangle`. -/
@[simp]
theorem principalUnitCharacter_principalUnitCharacter (χ : Γ →* Rˣ) :
    principalUnitCharacter R (principalUnitCharacter R χ) = principalUnitCharacter R χ := by
  rw [principalUnitCharacter.eq_1 (χ := principalUnitCharacter R χ),
    unitsMap_residue_comp_principalUnitCharacter, teichmullerCharacter_one, inv_one (G := Γ →* Rˣ),
    one_mul (M := Γ →* Rˣ)]

/-- *Independence of the coefficient ring.* A local homomorphism $`f : R \to S` carries the
principal-unit part of {lean}`χ` to the principal-unit part of {lean}`χ` followed by {lean}`f`. -/
@[simp]
theorem unitsMap_comp_principalUnitCharacter {S : Type*} [CommRing S] [HenselianLocalRing S]
    [Finite (ResidueField S)] (f : R →+* S) [IsLocalHom f] (χ : Γ →* Rˣ) :
    (Units.map (f : R →* S)).comp (principalUnitCharacter R χ) =
      principalUnitCharacter S ((Units.map (f : R →* S)).comp χ) := by
  ext g : 1
  simp only [MonoidHom.comp_apply, principalUnitCharacter_apply, map_mul, map_inv,
    unitsMap_teichmuller]
  have h : Units.map (ResidueField.map f : ResidueField R →* ResidueField S)
      (Units.map (residue R : R →* ResidueField R) (χ g)) =
        Units.map (residue S : S →* ResidueField S) (Units.map (f : R →* S) (χ g)) :=
    Units.ext (ResidueField.map_residue f _)
  rw [h]

/-- *Continuity of the principal-unit part*: if {lean}`χ` is continuous and its reduction has open
kernel, then $`\langle\chi\rangle` is continuous. -/
theorem continuous_principalUnitCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [TopologicalSpace Rˣ] [ContinuousMul Rˣ] [ContinuousInv Rˣ]
    {χ : G →* Rˣ} (hχ : Continuous χ)
    (hres : IsOpen (((Units.map (residue R : R →* ResidueField R)).comp χ).ker : Set G)) :
    Continuous (principalUnitCharacter R χ) := by
  refine ((continuous_teichmullerCharacter hres).inv.mul hχ).congr fun g ↦ ?_
  rw [principalUnitCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply, Pi.mul_apply,
    Pi.inv_apply]

variable (R) in
/-- The principal-unit part of a continuous character whose reduction has open kernel, as a
continuous character. -/
def principalUnitContinuousCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [TopologicalSpace Rˣ] [ContinuousMul Rˣ] [ContinuousInv Rˣ]
    (χ : G →ₜ* Rˣ) (hres : IsOpen (((Units.map (residue R : R →* ResidueField R)).comp
      (χ : G →* Rˣ)).ker : Set G)) : G →ₜ* Rˣ where
  toMonoidHom := principalUnitCharacter R χ
  continuous_toFun := continuous_principalUnitCharacter χ.continuous hres

@[simp]
theorem coe_principalUnitContinuousCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [TopologicalSpace Rˣ] [ContinuousMul Rˣ] [ContinuousInv Rˣ]
    {χ : G →ₜ* Rˣ} (hres : IsOpen (((Units.map (residue R : R →* ResidueField R)).comp
      (χ : G →* Rˣ)).ker : Set G)) :
    (principalUnitContinuousCharacter R χ hres : G →* Rˣ) = principalUnitCharacter R χ :=
  (rfl)

@[simp]
theorem principalUnitContinuousCharacter_apply {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousConstSMul G G] [TopologicalSpace Rˣ] [ContinuousMul Rˣ] [ContinuousInv Rˣ]
    {χ : G →ₜ* Rˣ} (hres : IsOpen (((Units.map (residue R : R →* ResidueField R)).comp
      (χ : G →* Rˣ)).ker : Set G)) (g : G) :
    principalUnitContinuousCharacter R χ hres g = principalUnitCharacter R χ g :=
  (rfl)

/-- *Uniqueness of the Teichmüller decomposition*: if $`\chi = \omega \cdot \chi'` with {lean}`ω`
valued in the $`(q - 1)`-st roots of unity and {lean}`χ'` valued in the principal units, then
{lean}`ω` is the Teichmüller lift of the reduction of {lean}`χ` and {lean}`χ'` is its principal-unit
part. -/
theorem eq_teichmullerCharacter_and_eq_principalUnitCharacter {χ ω χ' : Γ →* Rˣ}
    (hχ : ω * χ' = χ) (hω : ∀ g, ω g ^ (Nat.card (ResidueField R) - 1) = 1)
    (hχ' : (Units.map (residue R : R →* ResidueField R)).comp χ' = 1) :
    ω = teichmullerCharacter R ((Units.map (residue R : R →* ResidueField R)).comp χ) ∧
      χ' = principalUnitCharacter R χ := by
  have hres : (Units.map (residue R : R →* ResidueField R)).comp χ =
      (Units.map (residue R : R →* ResidueField R)).comp ω := by
    rw [← hχ, MonoidHom.comp_mul, hχ', mul_one]
  have hω' := (eq_teichmullerCharacter_iff (ψ := (Units.map (residue R : R →* ResidueField R)).comp
    χ)).2 ⟨hω, hres.symm⟩
  refine ⟨hω', ?_⟩
  rw [principalUnitCharacter, ← hω', ← hχ]
  ext g
  simp

end PrincipalUnit

end TauCeti
