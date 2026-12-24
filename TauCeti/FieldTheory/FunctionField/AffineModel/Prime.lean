/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.FieldTheory.FunctionField.AffineModel.Place
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine models: the place of a height one prime, and the two-way correspondence

An _affine model_ of $`F / k` is a Dedekind $`k`-subalgebra $`R` of $`F` whose fraction field is
$`F`. {module}`TauCeti.FieldTheory.FunctionField.AffineModel.Place` sends a place of $`F / k` that
is finite on $`R` to a height one prime of $`R`, its centre. The converse construction,
{name}`TauCeti.Place.ofPrime`, and its order and residue-field API live in
{module}`TauCeti.FieldTheory.FunctionField.Place.Adic`. This file proves that the two constructions
are mutually inverse and packages the correspondence as a bijection

$`\{P : \operatorname{Place}(k, F) \mid R \subseteq \mathcal{O}_P\} \simeq \operatorname{HeightOneSpectrum}(R)`.

The correspondence is then made quantitative. On $`R` the order function of the place of
$`\mathfrak{p}` is the multiplicity of $`\mathfrak{p}` in a principal ideal, so divisor coefficients
on the finite chart are read off from Mathlib's factorization calculus; and the residue field of the
place of $`\mathfrak{p}` is $`R / \mathfrak{p}`, so the degree of the place is the residue degree
$`[R / \mathfrak{p} : k]` of the prime. Together these say that divisor theory on the finite chart
of a model is exactly the ideal theory of the model.

Holomorphy rings supply the examples: once $`\mathcal{O}_S` is a Dedekind domain with fraction field
$`F` — which {name}`TauCeti.isPrincipalIdealRing_holomorphyRing` and
{name}`TauCeti.isFractionRing_holomorphyRing` give for a finite $`S` omitting some place — its
finite chart is $`S` itself, so the correspondence above becomes the bijection
$`S \simeq \operatorname{HeightOneSpectrum}(\mathcal{O}_S)`.

## Main definitions

* {forward}`TauCeti.Place.residueRingHom` and
  {forward}`TauCeti.Place.quotientRingEquivResidueField`: evaluation and residue identification over
  a model with no shared constant-field algebra requirement.
* {forward}`TauCeti.Place.residueHom`: evaluation of the elements of the model at a place finite on
  it, a $`k`-algebra map $`R \to F_P` whose kernel is the centre of the place
  ({forward}`TauCeti.Place.ker_residueRingHom`).
* {forward}`TauCeti.Place.heightOneSpectrumEquiv`: the bijection between the places finite on a
  model and the height one primes of the model.
* {forward}`TauCeti.holomorphyRingHeightOneSpectrumEquiv`: that bijection for the model
  $`\mathcal{O}_S`, whose finite chart is $`S`, as the identification of $`S` with the height one
  primes of $`\mathcal{O}_S`.

## Main results

* {forward}`TauCeti.Place.center_ofPrime` and {forward}`TauCeti.Place.ofPrime_center`: the two
  constructions are mutually inverse, and {forward}`TauCeti.Place.exists_eq_ofPrime_iff` identifies
  the places in the image as exactly the places finite on the model, with
  {forward}`TauCeti.Place.range_ofPrime` and {forward}`TauCeti.Place.compl_range_ofPrime` the same
  statement for the finite chart and its complement as sets of places.
* {forward}`TauCeti.Place.quotientAlgEquivResidueField`: the residue field of a place finite on the
  model is $`R` modulo the centre of the place, whence
  {forward}`TauCeti.Place.degree_eq_finrank_quotient_center`; the corresponding formulas at
  {name}`TauCeti.Place.ofPrime` are supplied by the basic adic-place API.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Sections I.1 and III.2.
-/

public section

open IsDedekindDomain

namespace TauCeti

namespace Place

universe u v w

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
  {R : Type w} [CommRing R] [Algebra R F]

section Correspondence

variable [Algebra k R] [IsScalarTower k R F]
variable [IsDedekindDomain R] [IsFractionRing R F]

variable (k F)

/-- The centre on {lean}`R` of the place of a height one prime {lean}`𝔭` of {lean}`R` is {lean}`𝔭`
itself. -/
@[simp]
theorem center_ofPrime (𝔭 : HeightOneSpectrum R) :
    (ofPrime k F 𝔭).center (algebraMap_mem_integers_ofPrime k F 𝔭) = 𝔭 :=
  ((ofPrime k F 𝔭).eq_center _ (valuation_ofPrime k F 𝔭).symm).symm

/-- The place of the centre on {lean}`R` of a place finite on {lean}`R` is that place. -/
@[simp]
theorem ofPrime_center (P : Place k F) (hR : ∀ r : R, algebraMap R F r ∈ P.integers) :
    ofPrime k F (P.center hR) = P :=
  Place.ext (by rw [valuation_ofPrime, P.valuation_center hR])

variable (R) in
/-- *The places of $`F / k` finite on an affine model {lean}`R` are exactly the height one primes of
{lean}`R`* (Stichtenoth, Section III.2): the centre of a place and the adic place of a prime are
mutually inverse bijections. -/
noncomputable def heightOneSpectrumEquiv :
    {P : Place k F // ∀ r : R, algebraMap R F r ∈ P.integers} ≃ HeightOneSpectrum R where
  toFun P := P.val.center P.property
  invFun 𝔭 := ⟨ofPrime k F 𝔭, algebraMap_mem_integers_ofPrime k F 𝔭⟩
  left_inv P := Subtype.ext (ofPrime_center k F P.val P.property)
  right_inv 𝔭 := center_ofPrime k F 𝔭

@[simp]
theorem heightOneSpectrumEquiv_apply
    (P : {P : Place k F // ∀ r : R, algebraMap R F r ∈ P.integers}) :
    heightOneSpectrumEquiv k F R P = P.val.center P.property := (rfl)

@[simp]
theorem coe_heightOneSpectrumEquiv_symm_apply (𝔭 : HeightOneSpectrum R) :
    ((heightOneSpectrumEquiv k F R).symm 𝔭).val = ofPrime k F 𝔭 := (rfl)

/-- *A place of $`F / k` is the place of a height one prime of an affine model {lean}`R` exactly
when it is finite on {lean}`R`*: the image of {name}`TauCeti.Place.ofPrime` is the finite chart of
the model. -/
theorem exists_eq_ofPrime_iff (P : Place k F) :
    (∃ 𝔭 : HeightOneSpectrum R, ofPrime k F 𝔭 = P) ↔ ∀ r : R, algebraMap R F r ∈ P.integers :=
  ⟨fun ⟨𝔭, h⟩ r ↦ h ▸ algebraMap_mem_integers_ofPrime k F 𝔭 r,
    fun hR ↦ ⟨P.center hR, ofPrime_center k F P hR⟩⟩

variable (R) in
/-- *The finite chart of an affine model, as a set of places*: the image of
{name}`TauCeti.Place.ofPrime` consists of the places finite on {lean}`R`. -/
theorem range_ofPrime :
    Set.range (ofPrime (R := R) k F) = {P : Place k F | ∀ r : R, algebraMap R F r ∈ P.integers} :=
  Set.ext fun P ↦ exists_eq_ofPrime_iff k F P

variable (R) in
/-- *The places infinite on an affine model* are the complement of its finite chart: a place
lies outside the image of {name}`TauCeti.Place.ofPrime` exactly when some element of the model has a
pole there. -/
theorem compl_range_ofPrime :
    (Set.range (ofPrime (R := R) k F))ᶜ =
      {P : Place k F | ∃ r : R, algebraMap R F r ∉ P.integers} := by
  rw [range_ofPrime]
  ext P
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]

end Correspondence

section ResidueField

variable (P : Place k F) (hR : ∀ r : R, algebraMap R F r ∈ P.integers)

include hR

/-- *Evaluation of an affine model at a place finite on it*, as a ring map $`R \to F_P`.
No algebra structure over the constant field of the place is required on {lean}`R`. -/
noncomputable def residueRingHom : R →+* P.ResidueField :=
  (IsLocalRing.residue P.integers).comp ((algebraMap R F).codRestrict P.integers hR)

@[simp]
theorem residueRingHom_apply (r : R) :
    P.residueRingHom hR r = IsLocalRing.residue P.integers ⟨algebraMap R F r, hR r⟩ := (rfl)

variable [IsFractionRing R F]

/-- *The kernel of evaluation at {lean}`P` is the centre of {lean}`P` on the model*: this is the
evaluation-map form of {name}`TauCeti.Place.mem_center_asIdeal`, which says the same thing about the
valuation of {lean}`P`. -/
@[simp]
theorem ker_residueRingHom : RingHom.ker (P.residueRingHom hR) = (P.center hR).asIdeal := by
  ext r
  rw [RingHom.mem_ker, residueRingHom_apply, P.residue_eq_zero_iff_valuation_lt_one,
    P.mem_center_asIdeal hR]

variable [IsDedekindDomain R]

/-- *Every residue at a place finite on an affine model is the residue of an element of the
model.* This is Mathlib's approximation theorem for the adic valuation of the centre, at the
accuracy $`1`: a function integral at the place is within $`1` of an element of the model, so the
two have the same residue. -/
theorem residueRingHom_surjective : Function.Surjective (P.residueRingHom hR) := by
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, hc⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer (P.center hR)
    (by rw [P.valuation_center hR]; exact P.mem_integers_iff.mp a.property) 1
  rw [Units.val_one, P.valuation_center hR] at hc
  refine ⟨c, ?_⟩
  rw [residueRingHom_apply, ← sub_eq_zero, ← map_sub, P.residue_eq_zero_iff_valuation_lt_one]
  push_cast
  exact hc

/-- *The residue field of a place finite on a Dedekind model is the model modulo its
centre*, as rings. The model need not carry an algebra structure over the place's constants. -/
noncomputable def quotientRingEquivResidueField :
    (R ⧸ (P.center hR).asIdeal) ≃+* P.ResidueField :=
  (Ideal.quotEquivOfEq (P.ker_residueRingHom hR).symm).trans
    (RingHom.quotientKerEquivOfSurjective (P.residueRingHom_surjective hR))

@[simp]
theorem quotientRingEquivResidueField_mk (r : R) :
    P.quotientRingEquivResidueField hR (Ideal.Quotient.mk (P.center hR).asIdeal r)
      = P.residueRingHom hR r := (rfl)

variable [Algebra k R] [IsScalarTower k R F]

/-- *Evaluation of an affine model at a place finite on it*, as a map of {lean}`k`-algebras.
Its underlying ring map is {name}`TauCeti.Place.residueRingHom`. -/
noncomputable def residueHom : R →ₐ[k] P.ResidueField :=
  { P.residueRingHom hR with
    -- The structure update presents evaluation through `toFun`; restate it as application
    -- of the bundled ring map so `residueRingHom_apply` can rewrite the argument.
    commutes' := fun c ↦ show
      P.residueRingHom hR (algebraMap k R c) = algebraMap k P.ResidueField c from by
        rw [residueRingHom_apply, IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
          IsLocalRing.ResidueField.algebraMap_eq]
        exact congrArg (IsLocalRing.residue _)
          (Subtype.ext (IsScalarTower.algebraMap_apply k R F c).symm) }

omit [IsFractionRing R F] [IsDedekindDomain R] in
@[simp]
theorem residueHom_apply (r : R) :
    P.residueHom hR r = IsLocalRing.residue P.integers ⟨algebraMap R F r, hR r⟩ := (rfl)

/-- *The residue field of a place finite on the model is the model modulo its centre*,
as {lean}`k`-algebras. Its underlying ring equivalence is
{name}`TauCeti.Place.quotientRingEquivResidueField`. -/
noncomputable def quotientAlgEquivResidueField :
    (R ⧸ (P.center hR).asIdeal) ≃ₐ[k] P.ResidueField :=
  .ofCommutes (P.quotientRingEquivResidueField hR) fun c ↦ by
    rw [← Ideal.Quotient.mk_comp_algebraMap, RingHom.comp_apply,
      quotientRingEquivResidueField_mk]
    exact (P.residueHom hR).commutes c

@[simp]
theorem quotientAlgEquivResidueField_mk (r : R) :
    P.quotientAlgEquivResidueField hR (Ideal.Quotient.mk (P.center hR).asIdeal r)
      = P.residueHom hR r := (rfl)

/-- *The degree of a place finite on an affine model is the residue degree of its centre*: the
weight a divisor attaches to a place of the finite chart is the one Mathlib's ideal theory
attaches to the corresponding prime. -/
theorem degree_eq_finrank_quotient_center :
    P.degree = Module.finrank k (R ⧸ (P.center hR).asIdeal) := by
  rw [P.degree_eq_finrank]
  exact ((P.quotientAlgEquivResidueField hR).toLinearEquiv.finrank_eq).symm

end ResidueField

end Place

/-! ### Holomorphy rings as affine models -/

section HolomorphyRing

universe u v

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F] {S : Set (Place k F)}
  [IsDedekindDomain ↥(holomorphyRing S)] [IsFractionRing ↥(holomorphyRing S) F]

/-- *The height one primes of the affine model $`\mathcal{O}_S` are the places of {lean}`S`.* Once
$`\mathcal{O}_S` is a Dedekind domain with fraction field {lean}`F` — which
{name}`TauCeti.isPrincipalIdealRing_holomorphyRing` and
{name}`TauCeti.isFractionRing_holomorphyRing` supply for a finite {lean}`S` avoiding at least one
place — the finite chart of the model $`\mathcal{O}_S` is exactly {lean}`S` by
{name}`TauCeti.forall_algebraMap_mem_integers_holomorphyRing_iff`, so this is
{name}`TauCeti.Place.heightOneSpectrumEquiv` for $`\mathcal{O}_S`, read along that identification of
subtypes. -/
noncomputable def holomorphyRingHeightOneSpectrumEquiv (hF : IsFunctionField k F) :
    S ≃ HeightOneSpectrum ↥(holomorphyRing S) :=
  (Equiv.subtypeEquivRight fun _ ↦
      (forall_algebraMap_mem_integers_holomorphyRing_iff hF).symm).trans
    (Place.heightOneSpectrumEquiv k F ↥(holomorphyRing S))

@[simp]
theorem holomorphyRingHeightOneSpectrumEquiv_apply (hF : IsFunctionField k F) (P : S) :
    holomorphyRingHeightOneSpectrumEquiv hF P =
      (P : Place k F).center
        ((forall_algebraMap_mem_integers_holomorphyRing_iff hF).mpr P.property) :=
  Place.heightOneSpectrumEquiv_apply k F _

@[simp]
theorem coe_holomorphyRingHeightOneSpectrumEquiv_symm_apply (hF : IsFunctionField k F)
    (𝔭 : HeightOneSpectrum ↥(holomorphyRing S)) :
    ((holomorphyRingHeightOneSpectrumEquiv hF).symm 𝔭 : Place k F) = Place.ofPrime k F 𝔭 :=
  Place.coe_heightOneSpectrumEquiv_symm_apply k F 𝔭

end HolomorphyRing

end TauCeti
