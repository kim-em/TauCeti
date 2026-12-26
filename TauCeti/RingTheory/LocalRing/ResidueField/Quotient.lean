/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
-- `Nat.card` occurs in the statement of `TauCeti.card_residueField_of_surjective`.
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The quotient by a maximal ideal of a local ring

A local ring $`R` has exactly one maximal ideal, so the quotient $`R / \mathfrak{m}` by any maximal
ideal $`\mathfrak{m}` is the residue field $`\kappa`, and the quotient by any ideal contained in
$`\mathfrak{m}` maps onto $`\kappa`. Likewise, any surjective $`R_0`-algebra map $`\psi` from $`R`
to $`L` onto a field $`L` has kernel $`\operatorname{maximalIdeal}(R)` and identifies
{name}`IsLocalRing.ResidueField` $`R` with $`L` as an $`R_0`-algebra.

## Main declarations

* {forward}`TauCeti.isLocalHom_algebraMap_residueField`: {name}`algebraMap` from $`R` to
  {name}`IsLocalRing.ResidueField` $`R` is a local homomorphism.
* {forward}`TauCeti.residue_eq_residue_iff`: two elements have the same residue exactly when
  their difference lies in the maximal ideal.
* {forward}`TauCeti.quotientEquivResidueField`: an $`R`-linear equivalence
  $`R / \mathfrak{m} \simeq_{R} \kappa` for a maximal ideal $`\mathfrak{m}`, sending the class of
  $`r` to $`\operatorname{residue}(R, r)`.
* {forward}`TauCeti.quotientToResidueField`: a ring homomorphism $`R / I \to_{+*} \kappa` for an
  ideal $`I \le \mathfrak{m}`, sending the class of $`r` to $`\operatorname{residue}(R, r)`; it is
  surjective, and injective when $`I = \mathfrak{m}`.
* {forward}`TauCeti.infinite_quotient_of_le_maximalIdeal`: if the residue field is infinite, so is
  $`R / I` for every ideal $`I \le \mathfrak{m}`.
* {forward}`TauCeti.residueFieldAlgEquivOfSurjective`: an $`R_0`-algebra isomorphism from
  {name}`IsLocalRing.ResidueField` $`R` to $`L` induced by a surjective $`R_0`-algebra map $`\psi`
  from $`R` to $`L` onto a field $`L`.
* {forward}`TauCeti.residueFieldEquivOfSurjective`: a ring isomorphism
  $`\operatorname{ResidueField}(A) \simeq_{+*} \operatorname{ResidueField}(B)` induced by a
  surjective ring homomorphism from $`A` to $`B` of local rings.
* {forward}`TauCeti.card_residueField_of_surjective`: along a surjective ring homomorphism of
  local rings, the residue fields have the same number of elements.
* {forward}`TauCeti.natCard_residueField_mem_maximalIdeal`: the cast cardinality of the residue
  field lies in the maximal ideal, including when the residue field is infinite.
* {forward}`TauCeti.dvd_natCard_residueField`: any element whose principal ideal contains the
  maximal ideal divides the cast cardinality of the residue field.
* {forward}`TauCeti.algebraMap_dvd_natCard_residueField`: the same divisibility in every
  $`R`-algebra.
-/

public section

noncomputable section

namespace TauCeti

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The canonical algebra map {lean}`R →+* ResidueField R` of a local ring is a local homomorphism.
-/
instance isLocalHom_algebraMap_residueField : IsLocalHom (algebraMap R (ResidueField R)) :=
  ResidueField.algebraMap_eq (R := R) ▸ inferInstance

/-- Two elements of a local ring have the same residue if and only if their difference lies in
the maximal ideal. -/
theorem residue_eq_residue_iff {x y : R} :
    residue R x = residue R y ↔ x - y ∈ maximalIdeal R := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]

/-- The cast cardinality of the residue field lies in the maximal ideal. When the residue field
is infinite, {name}`Nat.card` is zero. -/
theorem natCard_residueField_mem_maximalIdeal :
    (Nat.card (ResidueField R) : R) ∈ maximalIdeal R := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_natCast]
  exact Ideal.Quotient.index_eq_zero (maximalIdeal R)

/-- Every element whose principal ideal contains the maximal ideal divides the cast cardinality
of the residue field. -/
theorem dvd_natCard_residueField {π : R} (hπ : maximalIdeal R ≤ Ideal.span {π}) :
    π ∣ (Nat.card (ResidueField R) : R) :=
  Ideal.mem_span_singleton.1 (hπ natCard_residueField_mem_maximalIdeal)

/-- Every element whose principal ideal contains the maximal ideal divides the cast cardinality
of the residue field in every {lean}`R`-algebra. -/
theorem algebraMap_dvd_natCard_residueField {A : Type*} [Semiring A] [Algebra R A] {π : R}
    (hπ : maximalIdeal R ≤ Ideal.span {π}) :
    algebraMap R A π ∣ (Nat.card (ResidueField R) : A) := by
  simpa using map_dvd (algebraMap R A) (dvd_natCard_residueField hπ)

/-- The quotient of a local ring by a maximal ideal is its residue field, as an {lean}`R`-linear
equivalence sending the class of $`r` to $`\operatorname{residue}(R, r)`. -/
def quotientEquivResidueField {𝔪 : Ideal R} (h𝔪 : 𝔪.IsMaximal) :
    (R ⧸ 𝔪) ≃ₗ[R] ResidueField R :=
  -- `𝔪` is the maximal ideal, the kernel of `residue`.
  Submodule.quotEquivOfEq _ _ (by
      ext r
      simp [eq_maximalIdeal h𝔪, ResidueField.algebraMap_eq, residue_eq_zero_iff]) ≪≫ₗ
    (Algebra.linearMap R (ResidueField R)).quotKerEquivOfSurjective residue_surjective

/-- {name}`quotientEquivResidueField` sends the class of {lean}`r` to its residue. -/
@[simp]
theorem quotientEquivResidueField_mk {𝔪 : Ideal R} (h𝔪 : 𝔪.IsMaximal) (r : R) :
    quotientEquivResidueField h𝔪 (Ideal.Quotient.mk 𝔪 r) = residue R r :=
  (rfl)

/-- The quotient of a local ring by an ideal {lean}`I` contained in the maximal ideal maps onto the
residue field, sending the class of $`r` to $`\operatorname{residue}(R, r)`. -/
def quotientToResidueField {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    R ⧸ I →+* ResidueField R :=
  Ideal.Quotient.lift I (residue R) fun _ ha ↦ (residue_eq_zero_iff _).mpr (hI ha)

/-- {name}`quotientToResidueField` sends the class of {lean}`r` to its residue. -/
@[simp]
theorem quotientToResidueField_mk {I : Ideal R} (hI : I ≤ maximalIdeal R) (r : R) :
    quotientToResidueField hI (Ideal.Quotient.mk I r) = residue R r :=
  Ideal.Quotient.lift_mk _ _ _

/-- The map from $`R / I` to the residue field is surjective. -/
theorem quotientToResidueField_surjective {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    Function.Surjective (quotientToResidueField hI) :=
  Ideal.Quotient.lift_surjective_of_surjective _ _ residue_surjective

/-- The map from $`R / I` to the residue field is injective when {lean}`I` is the maximal ideal. -/
theorem quotientToResidueField_injective {I : Ideal R} (hI : I = maximalIdeal R) :
    Function.Injective (quotientToResidueField hI.le) :=
  RingHom.lift_injective_of_ker_le_ideal I _ (ker_residue.trans_le hI.ge)

/-- If the residue field of a local ring is infinite, then so is its quotient by any ideal
contained in the maximal ideal. -/
theorem infinite_quotient_of_le_maximalIdeal [Infinite (ResidueField R)] {I : Ideal R}
    (hI : I ≤ maximalIdeal R) : Infinite (R ⧸ I) :=
  Infinite.of_surjective _ (quotientToResidueField_surjective hI)

/-- A surjective {lean}`R₀`-algebra map {lean}`ψ : R →ₐ[R₀] L` from a local ring {lean}`R` onto a
field {lean}`L` has kernel {lean}`maximalIdeal R`, inducing an {lean}`R₀`-algebra isomorphism
{lean}`ResidueField R ≃ₐ[R₀] L`. -/
def residueFieldAlgEquivOfSurjective {R₀ L : Type*} [CommRing R₀] [Algebra R₀ R] [Field L]
    [Algebra R₀ L] {ψ : R →ₐ[R₀] L} (hψ : Function.Surjective ψ) :
    ResidueField R ≃ₐ[R₀] L :=
  (Ideal.quotientEquivAlgOfEq R₀ (ker_eq_maximalIdeal ψ.toRingHom hψ).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hψ)

/-- {name}`residueFieldAlgEquivOfSurjective` sends {lean}`residue R r` to {lean}`ψ r`. -/
@[simp]
theorem residueFieldAlgEquivOfSurjective_residue {R₀ L : Type*} [CommRing R₀] [Algebra R₀ R]
    [Field L] [Algebra R₀ L] {ψ : R →ₐ[R₀] L} (hψ : Function.Surjective ψ) (r : R) :
    residueFieldAlgEquivOfSurjective hψ (residue R r) = ψ r := by
  have hker : maximalIdeal R = RingHom.ker (ψ : R →+* L) :=
    (ker_eq_maximalIdeal ψ.toRingHom hψ).symm
  -- `ResidueField R` is the quotient by `maximalIdeal R` with quotient map `residue R`; rewriting
  -- with `residue_def` would alter the dependent type, so pass to the quotient form directly.
  change Ideal.quotientKerAlgEquivOfSurjective hψ
    (Ideal.quotientEquivAlgOfEq R₀ hker (Ideal.Quotient.mk _ r)) = ψ r
  rw [Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientKerAlgEquivOfSurjective_mk]

/-- The inverse of {name}`residueFieldAlgEquivOfSurjective` sends {lean}`ψ r` to
{lean}`residue R r`. -/
@[simp]
theorem residueFieldAlgEquivOfSurjective_symm_apply {R₀ L : Type*} [CommRing R₀] [Algebra R₀ R]
    [Field L] [Algebra R₀ L] {ψ : R →ₐ[R₀] L} (hψ : Function.Surjective ψ) (r : R) :
    (residueFieldAlgEquivOfSurjective hψ).symm (ψ r) = residue R r :=
  (residueFieldAlgEquivOfSurjective hψ).symm_apply_eq.mpr
    (residueFieldAlgEquivOfSurjective_residue hψ r).symm

section Surjective

variable {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  {f : A →+* B}

/-- A surjective ring homomorphism {lean}`f : A →+* B` of local rings induces an isomorphism of
residue fields {lean}`ResidueField A ≃+* ResidueField B`, sending $`\operatorname{residue}(A, a)` to
$`\operatorname{residue}(B, f(a))`; for instance, the residue field of a local quotient $`A / I` is
that of {lean}`A`. -/
def residueFieldEquivOfSurjective (hf : Function.Surjective f) :
    ResidueField A ≃+* ResidueField B :=
  haveI := IsLocalHom.of_surjective f hf
  -- A ring homomorphism out of a field is injective; it is onto as `residue B ∘ f` is.
  .ofBijective (ResidueField.map f) ⟨(ResidueField.map f).injective, fun y ↦ by
    obtain ⟨a, rfl⟩ := (residue_surjective.comp hf) y
    exact ⟨residue A a, ResidueField.map_residue f a⟩⟩

/-- {name}`residueFieldEquivOfSurjective` sends {lean}`residue A a` to {lean}`residue B (f a)`. -/
@[simp]
theorem residueFieldEquivOfSurjective_residue (hf : Function.Surjective f) (a : A) :
    residueFieldEquivOfSurjective hf (residue A a) = residue B (f a) :=
  haveI := IsLocalHom.of_surjective f hf
  ResidueField.map_residue f a

/-- The inverse of {name}`residueFieldEquivOfSurjective` sends {lean}`residue B (f a)` to
{lean}`residue A a`. -/
@[simp]
theorem residueFieldEquivOfSurjective_symm_residue (hf : Function.Surjective f) (a : A) :
    (residueFieldEquivOfSurjective hf).symm (residue B (f a)) = residue A a :=
  (residueFieldEquivOfSurjective hf).symm_apply_eq.mpr
    (residueFieldEquivOfSurjective_residue hf a).symm

/-- Along a surjective ring homomorphism of local rings, the residue fields have the same number
of elements, so the residue field of a quotient $`A / I` by a proper ideal has as many elements as
that of {lean}`A`. -/
theorem card_residueField_of_surjective (hf : Function.Surjective f) :
    Nat.card (ResidueField B) = Nat.card (ResidueField A) :=
  (Nat.card_congr (residueFieldEquivOfSurjective hf).toEquiv).symm

end Surjective

end TauCeti
