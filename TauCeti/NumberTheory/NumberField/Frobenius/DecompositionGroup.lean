/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.RamificationInertia.Galois
public import TauCeti.RingTheory.Ideal.RamificationGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius, the inertia subgroup, and the decomposition group

Let $`L / K` be a finite Galois extension of number fields with Galois group
$`G = \operatorname{Gal}(L/K)`, and let $`Q` be a nonzero prime of $`\mathcal{O} L` lying over
$`\mathfrak{p} = Q \cap \mathcal{O} K`. Mathlib's {name}`IsArithFrobAt` expresses that an element
$`\sigma \in G` satisfies $`\sigma(x) \equiv x^{\#(\mathcal{O} K / \mathfrak{p})} \pmod{Q}`. Tau
Ceti's {name}`NumberField.exists_isArithFrobAt` supplies such an element, and
{name}`NumberField.isArithFrobAt_eq_of_isUnramifiedAt` proves it unique when $`L / K` is unramified
at $`Q`. This file identifies what that element is. In general, a Frobenius at $`Q` together with
the inertia subgroup of $`Q` generates the decomposition group of $`Q`; at an unramified prime the
inertia subgroup is trivial, and the Frobenius alone generates the decomposition group, mapping to
the Frobenius automorphism of the residue extension.

The link is Mathlib's {name}`Ideal.Quotient.stabilizerHom`, the action of the decomposition group
{name}`MulAction.stabilizer` of $`G` and $`Q` on the residue extension
$`(\mathcal{O} L / Q) / (\mathcal{O} K / \mathfrak{p})`. Its kernel is the inertia subgroup, which
is trivial exactly when $`Q` is unramified, because the cardinality of the inertia subgroup is the
ramification index ({name}`Ideal.card_inertia_eq_ramificationIdx`). So at an unramified prime the
decomposition group embeds in the residue Galois group, and a Frobenius element is precisely a
preimage of the residue Frobenius $`x \mapsto x^{\#(\mathcal{O} K / \mathfrak{p})}`. Counting
through that embedding turns the classical facts about finite fields into facts about $`G`:

* the order of a Frobenius element is the inertia degree $`f(Q/\mathfrak{p})`;
* the decomposition group has cardinality $`f(Q/\mathfrak{p})` as well, so the embedding is an
  isomorphism;
* consequently the decomposition group is $`\langle\sigma\rangle`, and it is cyclic.

The last section transports these statements along the action of $`G` on the primes above
$`\mathfrak{p}`. Unramifiedness is invariant under that action, and the Frobenius at $`\tau \cdot Q`
is the conjugate $`\tau \sigma \tau^{-1}`: Mathlib's {name}`IsArithFrobAt.conj` gives one inclusion
and uniqueness at the unramified prime $`\tau \cdot Q` gives the other.

## Main results

* {forward}`Ideal.orderOf_mk_inertia_eq_inertiaDeg_of_isArithFrobAt`: the order of arithmetic
  Frobenius in the quotient by normal inertia is the residue degree.

* {forward}`Ideal.isUnramifiedAt_iff_inertia_eq_bot`: unramifiedness at $`Q` is triviality of the
  inertia subgroup of $`Q` in $`\operatorname{Gal}(L/K)`.
* {forward}`Ideal.inertia_eq_bot_of_isUnramifiedIn`: the same triviality at every prime above an
  ideal of a smaller base ring, such as a rational prime, that is unramified in $`\mathcal{O} L`.
* {forward}`Ideal.ramificationGroup_zero_eq_bot_iff_isUnramifiedAt` and
  {forward}`Ideal.ramificationGroup_eq_bot_of_isUnramifiedAt`: equivalently, the ramification group
  $`G_0` of $`Q` is trivial, and then so is every $`G_i`.
* {forward}`Ideal.stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic`: a Frobenius element at $`Q` acts
  on the residue field $`\mathcal{O} L / Q` as the residue Frobenius.
* {forward}`Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt`: a Frobenius element at an unramified $`Q`
  has order the inertia degree of $`Q` over $`\mathcal{O} K`.
* {forward}`Ideal.zpowers_eq_stabilizer_of_isArithFrobAt`: a Frobenius element at an unramified $`Q`
  generates the decomposition group of $`Q`.
* {forward}`Ideal.card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt`: the decomposition group of an
  unramified $`Q` has order the inertia degree of $`Q` over $`\mathcal{O} K`.
* {forward}`Ideal.stabilizerEquivResidueAut`: the decomposition group of an unramified prime is
  isomorphic to the automorphism group of the residue extension.
* {forward}`Ideal.isCyclic_stabilizer_of_isUnramifiedAt`: the decomposition group of an unramified
  prime is cyclic.
* {forward}`Ideal.zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt`: at any nonzero prime $`Q`, a
  Frobenius element together with the inertia subgroup generates the decomposition group.
* {forward}`Ideal.zpowers_mk_eq_top_of_isArithFrobAt`: the coset of a Frobenius element modulo
  inertia generates $`D(Q) / I(Q)`.
* {forward}`Ideal.stabilizer_le_of_forall_isArithFrobAt_mem`: a subgroup containing every Frobenius
  element at a nonzero prime $`Q` contains the decomposition group of $`Q`.
* {forward}`Ideal.inertiaDeg_dvd_orderOf_of_isArithFrobAt` and
  {forward}`Ideal.inertiaDeg_eq_one_iff_mem_inertia_of_isArithFrobAt`: at any prime $`Q`, the
  inertia degree divides the order of a Frobenius element, and it is $`1` exactly when that element
  lies in the inertia subgroup.
* {forward}`Ideal.orbit_stabilizer_eq_orbit_zpowers_of_isArithFrobAt`: on a set where the inertia
  subgroup acts trivially, the orbits of the decomposition group are those of any Frobenius.
* {forward}`Ideal.isArithFrobAt_pointwise_smul_iff_eq_conj`: the Frobenius elements at
  $`\tau \cdot Q` are exactly the conjugates $`\tau \sigma \tau^{-1}` of the Frobenius elements
  $`\sigma` at an unramified $`Q`.

## Implementation notes

{name}`FiniteField.frobeniusAlgEquivOfAlgebraic` is stated for a {name}`Fintype` base field, so the
residue identification supplies that instance internally through {name}`Fintype.ofFinite`. Residue
rings are made into fields by the local instance {name}`Ideal.Quotient.field`, following Mathlib's
own ramification files.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter I, §9.
-/

public section

open Ideal Module

open scoped NumberField Pointwise

namespace Ideal

attribute [local instance] Ideal.Quotient.field

section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

/-! ### Unramifiedness and the inertia subgroup -/

/-- *Unramified means trivial inertia.* For a finite Galois extension $`L / K` of number fields,
$`L / K` is unramified at a prime {lean}`Q` of {lean}`𝓞 L` exactly when the inertia subgroup of
{lean}`Q` in $`\operatorname{Gal}(L/K)` is trivial.

This is the group-theoretic reading of {name}`Ideal.card_inertia_eq_ramificationIdx`: the inertia
subgroup has as many elements as the ramification index of {lean}`Q` over {lean}`𝓞 K`. -/
theorem isUnramifiedAt_iff_inertia_eq_bot (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Algebra.IsUnramifiedAt (𝓞 K) Q ↔ Q.inertia (L ≃ₐ[K] L) = ⊥ := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := { to_finiteDimensional := Module.Finite.left ℚ K L }
  rw [← Ideal.ramificationIdx_eq_one_iff (R := 𝓞 K) (q := Q),
    ← Ideal.card_inertia_eq_ramificationIdx (𝓞 K) (L ≃ₐ[K] L) Q]
  exact ⟨Subgroup.eq_bot_of_card_eq _, fun h ↦ by rw [h]; simp⟩

/-- *Primes unramified over a smaller base have trivial inertia.* Let {lean}`R` be a ring below
{lean}`𝓞 K` and {lean}`𝔭` an ideal of {lean}`R` unramified in {lean}`𝓞 L`; for instance
$`R = \mathbb{Z}` and $`\mathfrak{p} = (p)` for a rational prime $`p` unramified in {lean}`L`. Then
every prime of {lean}`𝓞 L` above {lean}`𝔭` has trivial inertia subgroup in
$`\operatorname{Gal}(L/K)`. -/
theorem inertia_eq_bot_of_isUnramifiedIn {R : Type*} [CommRing R] [Algebra R (𝓞 K)]
    [Algebra R (𝓞 L)] [IsScalarTower R (𝓞 K) (𝓞 L)] {𝔭 : Ideal R}
    (h : Algebra.IsUnramifiedIn (𝓞 L) 𝔭) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔭] :
    Q.inertia (L ≃ₐ[K] L) = ⊥ :=
  have : Algebra.IsUnramifiedAt R Q := h Q ‹_› ‹_›
  (isUnramifiedAt_iff_inertia_eq_bot Q).mp (.of_restrictScalars R Q)

/-- *Unramified means trivial $`G_0`.* For a finite Galois extension $`L / K` of number fields, the
ramification group $`G_0` of a prime {lean}`Q` of {lean}`𝓞 L` is trivial exactly when $`L / K` is
unramified at {lean}`Q`. -/
theorem ramificationGroup_zero_eq_bot_iff_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime] :
    Q.ramificationGroup (L ≃ₐ[K] L) 0 = ⊥ ↔ Algebra.IsUnramifiedAt (𝓞 K) Q := by
  rw [ramificationGroup_zero, isUnramifiedAt_iff_inertia_eq_bot]

/-- *The ramification filtration of an unramified prime is trivial.* For a finite Galois extension
$`L / K` of number fields unramified at a prime {lean}`Q` of {lean}`𝓞 L`, every ramification group
$`G_i` of {lean}`Q` is trivial. -/
@[simp]
theorem ramificationGroup_eq_bot_of_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (i : ℕ) : Q.ramificationGroup (L ≃ₐ[K] L) i = ⊥ :=
  eq_bot_mono (ramificationGroup_le_inertia Q i) ((isUnramifiedAt_iff_inertia_eq_bot Q).1 ‹_›)

/-! ### The decomposition group at an unramified prime -/

/-- *The decomposition group of an unramified prime embeds in the residue Galois group.*
Mathlib's {name}`Ideal.Quotient.stabilizerHom` has the inertia subgroup as its kernel, and that
subgroup is trivial at an unramified prime. -/
theorem stabilizerHom_injective_of_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] :
    Function.Injective (Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)) := by
  rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom, eq_bot_iff]
  intro σ hσ
  have hσ' : (σ : L ≃ₐ[K] L) ∈ Q.inertia (L ≃ₐ[K] L) := Ideal.coe_mem_inertia.mpr hσ
  rw [(isUnramifiedAt_iff_inertia_eq_bot Q).mp ‹_›, Subgroup.mem_bot] at hσ'
  exact Subgroup.mem_bot.mpr (Subtype.ext hσ')

end

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

section

variable [IsGalois K L]

/-- *The decomposition group of an unramified prime is the residue Galois group.* Mathlib's
{name}`Ideal.Quotient.stabilizerHom` is always surjective for an invariant extension, and at an
unramified prime it is also injective, so it is an isomorphism from the decomposition group of
{lean}`Q` onto the automorphism group of the residue extension
$`(\mathcal{O} L / Q) / (\mathcal{O} K / \mathfrak{p})`.

This is the unramified case of Mathlib's {name}`Ideal.Quotient.stabilizerQuotientInertiaEquiv`,
where the inertia subgroup one quotients by is trivial; the point of stating it separately is that
the source is the decomposition group itself, so an element of $`\operatorname{Gal}(L/K)` can be
compared with a residue automorphism without passing through a quotient. Under it, an arithmetic
Frobenius at {lean}`Q` corresponds to the residue Frobenius, by
{forward}`Ideal.stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic`. -/
noncomputable def stabilizerEquivResidueAut (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] :
    MulAction.stabilizer (L ≃ₐ[K] L) Q ≃*
      ((𝓞 L ⧸ Q) ≃ₐ[𝓞 K ⧸ Q.under (𝓞 K)] (𝓞 L ⧸ Q)) :=
  MulEquiv.ofBijective (Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L))
    ⟨stabilizerHom_injective_of_isUnramifiedAt Q,
      Ideal.Quotient.stabilizerHom_surjective (L ≃ₐ[K] L) (Q.under (𝓞 K)) Q⟩

@[simp]
theorem stabilizerEquivResidueAut_apply (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] (σ : MulAction.stabilizer (L ≃ₐ[K] L) Q) :
    stabilizerEquivResidueAut Q σ =
      Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L) σ := by
  unfold stabilizerEquivResidueAut
  exact MulEquiv.ofBijective_apply _ _ _

/-- Applying the residue action to the inverse image of a residue automorphism recovers that
automorphism. -/
@[simp]
theorem stabilizerHom_stabilizerEquivResidueAut_symm_apply (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q]
    (φ : (𝓞 L ⧸ Q) ≃ₐ[𝓞 K ⧸ Q.under (𝓞 K)] (𝓞 L ⧸ Q)) :
    Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
        ((stabilizerEquivResidueAut Q).symm φ) = φ := by
  rw [← stabilizerEquivResidueAut_apply]
  exact (stabilizerEquivResidueAut Q).apply_symm_apply φ

end

/-- *A Frobenius element induces the residue Frobenius.* The action of an arithmetic Frobenius
{lean}`σ` at {lean}`Q` on the residue field {lean}`𝓞 L ⧸ Q` is the
$`\#(\mathcal{O} K / \mathfrak{p})`-power map, that is
{name}`FiniteField.frobeniusAlgEquivOfAlgebraic` of the residue extension.

This is the defining congruence $`\sigma(x) \equiv x^{\#(\mathcal{O} K / \mathfrak{p})} \pmod{Q}`
read as an equality of automorphisms of {lean}`𝓞 L ⧸ Q`; no unramifiedness is needed. -/
theorem stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
    letI := Fintype.ofFinite (𝓞 K ⧸ Q.under (𝓞 K))
    Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L) ⟨σ, hσ.mem_stabilizer⟩ =
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 L ⧸ Q) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.stabilizerHom_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic,
    ← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]
  simpa [MulAction.subgroup_smul_def, MulSemiringAction.toAlgHom_apply] using hσ.mk_apply x

/-- *The residue degree is the order of the residue Frobenius.* For an arithmetic Frobenius
{lean}`σ` at a prime {lean}`Q`, possibly ramified, the automorphism of the residue field
{lean}`𝓞 L ⧸ Q` induced by {lean}`σ` has order the inertia degree $`f(Q / \mathfrak{p})`: it is the
residue Frobenius, whose order is the degree of the residue extension. -/
theorem orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
    orderOf (Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
      ⟨σ, hσ.mem_stabilizer⟩) = Q.inertiaDeg (𝓞 K) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  have : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  rw [stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic Q hσ,
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    Ideal.inertiaDeg_eq_of_isMaximal (Q.under (𝓞 K)) Q]

/-- If inertia is normal in the ambient Galois group, the image of an arithmetic Frobenius in
that group's quotient by inertia has order the residue degree.

Adapted from the order formula in Axiom Math's auxiliary order lemma in
_DedekindZetaZeroFree_. -/
theorem orderOf_mk_inertia_eq_inertiaDeg_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [(Q.inertia (L ≃ₐ[K] L)).Normal] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf (QuotientGroup.mk' (Q.inertia (L ≃ₐ[K] L)) σ) = Q.inertiaDeg (𝓞 K) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  let d : MulAction.stabilizer (L ≃ₐ[K] L) Q := ⟨σ, hσ.mem_stabilizer⟩
  let f := Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
  calc
    _ = orderOf (f d) := by
      apply orderOf_eq_orderOf_iff.mpr
      intro n
      rw [← map_pow, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
        ← MonoidHom.mem_ker, Ideal.Quotient.ker_stabilizerHom]
      simpa only [SubgroupClass.coe_pow] using (Ideal.coe_mem_inertia (σ := d ^ n))
    _ = _ := orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q hσ

section

variable [IsGalois K L]

/-- *The order of a Frobenius element is the inertia degree.* For {lean}`Q` unramified over
{lean}`𝓞 K`, an arithmetic Frobenius {lean}`σ` at {lean}`Q` has
$`\operatorname{orderOf}(\sigma) = f(Q / \mathfrak{p})`.

The decomposition group injects into the residue Galois group, where the image of {lean}`σ` is the
residue Frobenius; that automorphism has order the degree of the residue extension, which is the
inertia degree. -/
theorem orderOf_eq_inertiaDeg_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    orderOf σ = Q.inertiaDeg (𝓞 K) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  have : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  have key : orderOf (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer (L ≃ₐ[K] L) Q) =
      Q.inertiaDeg (𝓞 K) := by
    rw [← orderOf_injective _ (stabilizerHom_injective_of_isUnramifiedAt Q),
      orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q hσ]
  exact (Subgroup.orderOf_coe (⟨σ, hσ.mem_stabilizer⟩ :
    MulAction.stabilizer (L ≃ₐ[K] L) Q)).trans key

/-- *The decomposition group of an unramified prime has order the inertia degree.* -/
theorem card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Algebra.IsUnramifiedAt (𝓞 K) Q] :
    Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) Q) = Q.inertiaDeg (𝓞 K) := by
  rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (Q.under (𝓞 K)) Q,
    (isUnramifiedAt_iff_inertia_eq_bot Q).mp ‹_›]
  simp

/-- *A Frobenius element generates the decomposition group.* At an unramified prime {lean}`Q` the
cyclic subgroup generated by an arithmetic Frobenius at {lean}`Q` is the whole decomposition group,
both having $`f(Q / \mathfrak{p})` elements. -/
theorem zpowers_eq_stabilizer_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Subgroup.zpowers σ = MulAction.stabilizer (L ≃ₐ[K] L) Q := by
  have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) Q :=
    Subgroup.zpowers_le.mpr hσ.mem_stabilizer
  refine le_antisymm hle ?_
  rw [← Subgroup.subgroupOf_eq_top]
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, Nat.card_zpowers,
    orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ,
    card_stabilizer_eq_inertiaDeg_of_isUnramifiedAt Q]

/-- *The decomposition group of an unramified prime is cyclic.* A Frobenius element exists at every
nonzero prime of {lean}`𝓞 L`, and at an unramified prime it generates the decomposition group. -/
theorem isCyclic_stabilizer_of_isUnramifiedAt (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥)
    [Algebra.IsUnramifiedAt (𝓞 K) Q] : IsCyclic (MulAction.stabilizer (L ≃ₐ[K] L) Q) := by
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  exact (Subgroup.isCyclic_iff_exists_zpowers_eq _).mpr
    ⟨σ, zpowers_eq_stabilizer_of_isArithFrobAt Q hσ⟩

end

/-! ### The decomposition group at a possibly ramified prime -/

/-- *A Frobenius and the inertia subgroup generate the decomposition group.* Inside the
decomposition group of a prime {lean}`Q`, the subgroup generated by an arithmetic Frobenius
{lean}`σ` at {lean}`Q` together with the inertia subgroup is everything. No unramifiedness is
needed; at an unramified prime this recovers {name}`Ideal.zpowers_eq_stabilizer_of_isArithFrobAt`.
-/
-- The residue automorphism of any element of `D(Q)` is a power of the residue Frobenius, so the
-- element differs from the corresponding power of `σ` by an element of the kernel of the residue
-- action, which is the inertia subgroup.
theorem zpowers_sup_inertia_eq_top_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Subgroup.zpowers (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer (L ≃ₐ[K] L) Q) ⊔
      Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q) = ⊤ := by
  have hQ : Q ≠ ⊥ := hσ.ne_bot
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hQ
  let _ : Fintype (𝓞 K ⧸ Q.under (𝓞 K)) := Fintype.ofFinite _
  rw [eq_top_iff]
  intro τ _
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (𝓞 K ⧸ Q.under (𝓞 K)) (𝓞 L ⧸ Q)).2
    (Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L) τ)
  have hσn : Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L)
      (⟨σ, hσ.mem_stabilizer⟩ ^ (n : ℕ)) =
      Ideal.Quotient.stabilizerHom Q (Q.under (𝓞 K)) (L ≃ₐ[K] L) τ := by
    rw [map_pow, stabilizerHom_eq_frobeniusAlgEquivOfAlgebraic Q hσ]
    exact hn
  have hker : (⟨σ, hσ.mem_stabilizer⟩ ^ (n : ℕ))⁻¹ * τ ∈
      Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q) := by
    rw [← Ideal.Quotient.ker_stabilizerHom (P := Q) (p := Q.under (𝓞 K)) (G := L ≃ₐ[K] L),
      MonoidHom.mem_ker, map_mul, map_inv, hσn, inv_mul_cancel]
  have hmem := Subgroup.mul_mem_sup (Subgroup.npow_mem_zpowers
    (⟨σ, hσ.mem_stabilizer⟩ : MulAction.stabilizer (L ≃ₐ[K] L) Q) (n : ℕ)) hker
  convert hmem using 1
  group

/-- *The decomposition group is generated by a Frobenius and the inertia subgroup.* For a prime
{lean}`Q` and an arithmetic Frobenius {lean}`σ` at {lean}`Q`, the decomposition group of {lean}`Q`
in $`\operatorname{Gal}(L/K)` is $`\langle\sigma\rangle \sqcup I(Q)`. At an unramified prime the
inertia subgroup is trivial and this is {name}`Ideal.zpowers_eq_stabilizer_of_isArithFrobAt`. -/
theorem zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Subgroup.zpowers σ ⊔ Q.inertia (L ≃ₐ[K] L) = MulAction.stabilizer (L ≃ₐ[K] L) Q := by
  have h := congrArg (Subgroup.map (MulAction.stabilizer (L ≃ₐ[K] L) Q).subtype)
    (zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ)
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, ← Ideal.Quotient.ker_stabilizerHom (P := Q)
    (p := Q.under (𝓞 K)) (G := L ≃ₐ[K] L), Ideal.Quotient.map_ker_stabilizer_subtype,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h
  exact h

/-- *Frobenius modulo inertia generates $`D / I`.* At any prime {lean}`Q`, the coset of an
arithmetic Frobenius {lean}`σ` at {lean}`Q` generates the quotient $`D(Q) / I(Q)` of the
decomposition group by the inertia subgroup. -/
theorem zpowers_mk_eq_top_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Subgroup.zpowers (QuotientGroup.mk
      (s := Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q)) ⟨σ, hσ.mem_stabilizer⟩) = ⊤ := by
  have h := congrArg
    (Subgroup.map (QuotientGroup.mk' (Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q))))
    (zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ)
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, QuotientGroup.mk'_apply,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _),
    QuotientGroup.map_mk'_self, sup_bot_eq] at h
  exact h

/-- *The orbit of a point fixed by inertia under the decomposition group is its orbit under a
Frobenius.* Let $`\operatorname{Gal}(L/K)` act on a set, and let {lean}`x` be a point fixed by the
inertia subgroup of a prime {lean}`Q`. Then the orbit of {lean}`x` under the decomposition group of
{lean}`Q` is its orbit under the cyclic group generated by any arithmetic Frobenius at {lean}`Q`.
This is how a Frobenius at a possibly ramified prime of a Galois closure still determines the
splitting in an unramified subfield. -/
theorem orbit_stabilizer_eq_orbit_zpowers_of_isArithFrobAt {X : Type*} [MulAction (L ≃ₐ[K] L) X]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) (x : X)
    (hI : ∀ τ ∈ Q.inertia (L ≃ₐ[K] L), τ • x = x) :
    MulAction.orbit (MulAction.stabilizer (L ≃ₐ[K] L) Q) x =
      MulAction.orbit (Subgroup.zpowers σ) x := by
  apply le_antisymm
  · rintro _ ⟨d, rfl⟩
    have hd : d ∈ (Subgroup.zpowers (⟨σ, hσ.mem_stabilizer⟩ :
        MulAction.stabilizer (L ≃ₐ[K] L) Q) : Set (MulAction.stabilizer (L ≃ₐ[K] L) Q)) *
        (Q.inertia (MulAction.stabilizer (L ≃ₐ[K] L) Q) :
          Set (MulAction.stabilizer (L ≃ₐ[K] L) Q)) := by
      rw [← Ideal.Quotient.ker_stabilizerHom (P := Q) (p := Q.under (𝓞 K)) (G := L ≃ₐ[K] L),
        ← Subgroup.mul_normal, Ideal.Quotient.ker_stabilizerHom,
        zpowers_sup_inertia_eq_top_of_isArithFrobAt Q hσ]
      exact Subgroup.mem_top d
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hd
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine ⟨⟨σ ^ n, Subgroup.zpow_mem_zpowers σ n⟩, ?_⟩
    -- Both subgroups act through `Gal(L/K)`, and the inertia factor `z` fixes `x`.
    simp only [MulAction.subgroup_smul_def, Subgroup.coe_zpow, mul_smul,
      hI _ (Ideal.coe_mem_inertia.mpr hz)]
  · rintro _ ⟨g, rfl⟩
    exact ⟨⟨g, Subgroup.zpowers_le.mpr hσ.mem_stabilizer g.property⟩, rfl⟩

/-- *The residue degree divides the order of a Frobenius.* At any prime {lean}`Q`, ramified or not,
the inertia degree $`f(Q / \mathfrak{p})` divides the order of an arithmetic Frobenius {lean}`σ` at
{lean}`Q`. At an unramified prime the two are equal
({name}`Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt`); at a ramified prime {lean}`σ` is only
determined up to the inertia subgroup, and its order can be larger. -/
theorem inertiaDeg_dvd_orderOf_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 K) ∣ orderOf σ := by
  rw [← orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q hσ,
    ← Subgroup.orderOf_mk σ hσ.mem_stabilizer]
  exact orderOf_map_dvd _ _

/-- *Residue degree one means a Frobenius lies in the inertia subgroup.* At any prime {lean}`Q`,
ramified or not, the inertia degree $`f(Q / \mathfrak{p})` is $`1` exactly when an arithmetic
Frobenius at {lean}`Q` belongs to the inertia subgroup of {lean}`Q`, that is, acts trivially on the
residue field. -/
theorem inertiaDeg_eq_one_iff_mem_inertia_of_isArithFrobAt (Q : Ideal (𝓞 L)) [Q.IsPrime]
    {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 K) = 1 ↔ σ ∈ Q.inertia (L ≃ₐ[K] L) := by
  let _ : Q.IsMaximal := (inferInstance : Q.IsPrime).isMaximal hσ.ne_bot
  rw [← orderOf_stabilizerHom_eq_inertiaDeg_of_isArithFrobAt Q hσ, orderOf_eq_one_iff,
    ← MonoidHom.mem_ker, Ideal.Quotient.ker_stabilizerHom]
  exact Ideal.coe_mem_inertia.symm

section

variable [IsGalois K L]

/-- *A subgroup containing every Frobenius at {lean}`Q` contains the decomposition group of
{lean}`Q`.* For a nonzero prime {lean}`Q` of {lean}`𝓞 L`, if a subgroup {lean}`H` of
$`\operatorname{Gal}(L/K)` contains every arithmetic Frobenius element at {lean}`Q`, then it
contains the decomposition group of {lean}`Q`. At an unramified prime the Frobenius element is
unique, so the hypothesis asks only that it lie in {lean}`H`. -/
theorem stabilizer_le_of_forall_isArithFrobAt_mem (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥)
    {H : Subgroup (L ≃ₐ[K] L)} (hH : ∀ σ : L ≃ₐ[K] L, IsArithFrobAt (𝓞 K) σ Q → σ ∈ H) :
    MulAction.stabilizer (L ≃ₐ[K] L) Q ≤ H := by
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q hQ
  rw [← zpowers_sup_inertia_eq_stabilizer_of_isArithFrobAt Q hσ]
  refine sup_le (Subgroup.zpowers_le.mpr (hH σ hσ)) fun τ hτ ↦ ?_
  -- `τ = σ⁻¹ (σ τ)` with both `σ` and the Frobenius `σ τ` in `H`
  simpa using H.mul_mem (H.inv_mem (hH σ hσ)) (hH _ (hσ.mul_of_mem_inertia hτ))

end

end

/-! ### Conjugation along the fibre -/

section

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]

/-- *Frobenius elements are conjugated by the automorphism action on primes.* At an unramified prime
{lean}`Q` with arithmetic Frobenius {lean}`σ`, an element of $`\operatorname{Gal}(L/K)` is an
arithmetic Frobenius at the translated prime $`\tau \cdot Q` exactly when it is the conjugate
$`\tau \sigma \tau^{-1}`. The extension need not be normal. -/
theorem isArithFrobAt_pointwise_smul_iff_eq_conj (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Algebra.IsUnramifiedAt (𝓞 K) Q] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (τ ρ : L ≃ₐ[K] L) :
    IsArithFrobAt (𝓞 K) ρ (τ • Q) ↔ ρ = τ * σ * τ⁻¹ := by
  have : Algebra.IsUnramifiedAt (𝓞 K) (τ • Q) :=
    (Q.isUnramifiedAt_pointwise_smul_iff τ).mpr ‹_›
  exact ⟨fun hρ ↦ NumberField.isArithFrobAt_eq_of_isUnramifiedAt hρ (hσ.conj τ),
    fun h ↦ h ▸ hσ.conj τ⟩

end

end Ideal
