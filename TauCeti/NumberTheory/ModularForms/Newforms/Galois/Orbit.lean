/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
public import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.Realization
public import TauCeti.NumberTheory.ModularForms.Newforms.Fields
public import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Conjugate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.IsAlgClosed.AlgebraicEmbedding
import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois orbits of newforms

An automorphism $`\sigma` of $`\mathbb{C}`, continuous or not, sends a newform $`f` of level $`N`
and weight $`k` to the newform $`\sigma \cdot f` of the same level and weight whose $`q`-expansion
is that of $`f` with $`\sigma` applied to every coefficient, and whose nebentypus is
$`\sigma \circ \chi_f` ({name}`HeckeRing.GL2.Newform.exists_χ_eq_and_qExpansion_eq_map`,
Diamond–Shurman §6.5). This file turns these conjugates into an action of the automorphisms of
$`\mathbb{C}` over any base $`K`, and studies its orbits.

The conjugate $`\sigma \cdot f` depends only on the restriction of $`\sigma` to the coefficient
field $`K_f` ({forward}`HeckeRing.GL2.Newform.smul_eq_smul_iff`). More precisely, if $`L` is the
field generated over $`K` by the coefficients of $`f`, the conjugates of $`f` over $`K` correspond
to the $`K`-embeddings of $`L` into $`\mathbb{C}`
({forward}`HeckeRing.GL2.Newform.orbitEquivAlgHom`): every embedding extends to an automorphism of
$`\mathbb{C}`, and two automorphisms give the same conjugate exactly when they agree on $`L`. Hence
the Galois orbit of $`f` has $`[K_f : \mathbb{Q}]` elements, and its orbit under the automorphisms
fixing the character field $`\mathbb{Q}(\chi)` of its nebentypus has $`[K_f : \mathbb{Q}(\chi)]`
elements. These automorphisms preserve the nebentypus, so they permute the newforms of nebentypus
$`\chi`.

Over $`\mathbb{Q}`, the members of the Galois orbit of $`f` are the conjugates $`f^{\varphi}` of
$`f` by the embeddings $`\varphi : K_f \to \mathbb{C}`
({name}`HeckeRing.GL2.Newform.galoisConjugate`), each once. Every newform lies in exactly one Galois
orbit, and the newforms form a basis of the new subspace, so the degrees of the orbits sum to its
dimension.

## Main definitions

* {forward}`HeckeRing.GL2.Newform.instMulActionAlgEquiv`: the action of
  $`\mathbb{C} \simeq_{K\text{-alg}} \mathbb{C}` on the newforms of level $`N` and weight $`k`.
* {forward}`HeckeRing.GL2.Newform.instMulActionCharacterField`: the action of
  $`\mathbb{C} \simeq_{\mathbb{Q}(\chi)\text{-alg}} \mathbb{C}` on the newforms of nebentypus
  $`\chi`.
* {forward}`HeckeRing.GL2.Newform.orbitEquivAlgHom`: the orbit of $`f` over $`K` is in bijection
  with the $`K`-embeddings into $`\mathbb{C}` of the field generated over $`K` by the coefficients
  of $`f`.

## Main results

* {forward}`HeckeRing.GL2.Newform.qExpansion_coeff_smul`,
  {forward}`HeckeRing.GL2.Newform.coe_χ_smul_apply`: the coefficients and the nebentypus of
  $`\sigma \cdot f` are those of $`f`, transported by $`\sigma`.
* {forward}`HeckeRing.GL2.Newform.smul_eq_iff`: $`\sigma \cdot f` is the only newform with these
  coefficients.
* {forward}`HeckeRing.GL2.Newform.smul_eq_smul_iff`: $`\sigma \cdot f = \tau \cdot f` exactly when
  $`\sigma` and $`\tau` agree on the coefficient field.
* {forward}`HeckeRing.GL2.Newform.conjAe_smul`: complex conjugation acts as
  {name (full := HeckeRing.GL2.Newform.conj)}`Newform.conj`.
* {forward}`HeckeRing.GL2.Newform.natCard_orbit`: the Galois orbit of $`f` has $`[K_f : \mathbb{Q}]`
  elements.
* {forward}`HeckeRing.GL2.Newform.natCard_orbit_characterField`: the orbit of $`f` under the
  automorphisms fixing $`\mathbb{Q}(\chi)` has $`[K_f : \mathbb{Q}(\chi)]` elements.
* {forward}`HeckeRing.GL2.Newform.smul_eq_galoisConjugate`,
  {forward}`HeckeRing.GL2.Newform.orbit_eq_range_galoisConjugate`: the Galois orbit of $`f` consists
  of the conjugates $`f^{\varphi}` by the embeddings $`\varphi : K_f \to \mathbb{C}`, each once
  ({name}`HeckeRing.GL2.Newform.galoisConjugate_injective`).
* {forward}`HeckeRing.GL2.Newform.finrank_coefficientField_smul`: conjugate newforms have
  coefficient fields of the same degree.
* {forward}`HeckeRing.GL2.Newform.sum_natCard_orbit_eq_finrank_cuspFormsNew`: *completeness*, the
  degrees of the Galois orbits sum to the dimension of the new subspace;
  {forward}`HeckeRing.GL2.Newform.eq_univ_of_sum_natCard_orbit_eq`: so orbits whose degrees have
  that sum are all the orbits.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §6.5.
* P. Deligne and J.-P. Serre, [_Formes modulaires de poids 1_](https://doi.org/10.24033/asens.1277),
  §2.7.
-/

public section

open UpperHalfPlane TauCeti Module

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

section Action

variable {K : Type*} [CommSemiring K] [Algebra K ℂ]

/-- The Galois conjugate $`\sigma \cdot f` of a newform $`f` by an automorphism {name}`σ` of
$`\mathbb{C}` over {lean}`K`: the newform of the same level and weight whose $`q`-expansion is that
of $`f` with {name}`σ` applied to every coefficient. -/
noncomputable instance instSMulAlgEquiv : SMul (ℂ ≃ₐ[K] ℂ) (Newform N k) where
  smul σ f := (f.exists_χ_eq_and_qExpansion_eq_map σ.toRingEquiv).choose

-- `σ • f` is the conjugate chosen in `instSMulAlgEquiv`
private theorem smul_def (σ : ℂ ≃ₐ[K] ℂ) (f : Newform N k) :
    σ • f = (f.exists_χ_eq_and_qExpansion_eq_map σ.toRingEquiv).choose :=
  rfl

/-- The Fourier coefficients of $`\sigma \cdot f` are those of {lean}`f` with {name}`σ` applied. -/
@[simp]
theorem qExpansion_coeff_smul (σ : ℂ ≃ₐ[K] ℂ) (f : Newform N k) (n : ℕ) :
    (qExpansion 1 (σ • f).toCuspForm).coeff n = σ ((qExpansion 1 f.toCuspForm).coeff n) := by
  rw [smul_def, (f.exists_χ_eq_and_qExpansion_eq_map σ.toRingEquiv).choose_spec.2,
    PowerSeries.coeff_map]
  simp

/-- The $`q`-expansion of $`\sigma \cdot f` is that of {lean}`f` with {name}`σ` applied to every
coefficient. -/
theorem qExpansion_smul (σ : ℂ ≃ₐ[K] ℂ) (f : Newform N k) :
    qExpansion 1 (σ • f).toCuspForm =
      PowerSeries.map (σ : ℂ →+* ℂ) (qExpansion 1 f.toCuspForm) :=
  PowerSeries.ext fun n ↦ by simp

/-- *Transport of the character.* The nebentypus of $`\sigma \cdot f` takes the values of that of
{lean}`f` with {name}`σ` applied. -/
@[simp]
theorem coe_χ_smul_apply (σ : ℂ ≃ₐ[K] ℂ) (f : Newform N k) (u : (ZMod N)ˣ) :
    ((σ • f).χ u : ℂ) = σ (f.χ u) := by
  rw [smul_def, (f.exists_χ_eq_and_qExpansion_eq_map σ.toRingEquiv).choose_spec.1]
  simp

/-- The nebentypus of $`\sigma \cdot f` is $`\sigma \circ \chi_f`. -/
theorem χ_smul (σ : ℂ ≃ₐ[K] ℂ) (f : Newform N k) :
    (σ • f).χ = (Units.map (σ : ℂ →* ℂ)).comp f.χ := by
  ext u
  simp

/-- $`\sigma \cdot f` is the unique newform of level {lean}`N` and weight {lean}`k` whose Fourier
coefficients are those of {lean}`f` with {name}`σ` applied. -/
theorem smul_eq_iff {σ : ℂ ≃ₐ[K] ℂ} {f g : Newform N k} :
    σ • f = g ↔ ∀ n : ℕ+,
      (qExpansion 1 g.toCuspForm).coeff n = σ ((qExpansion 1 f.toCuspForm).coeff n) := by
  refine ⟨by rintro rfl n; exact qExpansion_coeff_smul σ f n, fun h ↦ ?_⟩
  exact injective_qExpansion_coeff_pnat
    (funext fun n ↦ (qExpansion_coeff_smul σ f n).trans (h n).symm)

/-- *The Galois action on newforms* (Diamond–Shurman §6.5). The automorphisms of $`\mathbb{C}` over
{lean}`K` act on the newforms of level {lean}`N` and weight {lean}`k` by conjugating their Fourier
coefficients. -/
noncomputable instance instMulActionAlgEquiv : MulAction (ℂ ≃ₐ[K] ℂ) (Newform N k) where
  smul := (· • ·)
  one_smul f := smul_eq_iff.mpr fun n ↦ by rw [AlgEquiv.one_apply]
  mul_smul σ τ f := smul_eq_iff.mpr fun n ↦ by
    rw [qExpansion_coeff_smul, qExpansion_coeff_smul, AlgEquiv.mul_apply]

/-- Restricting the scalars of an automorphism of $`\mathbb{C}` does not change its action on
newforms. -/
@[simp]
theorem restrictScalars_smul {L : Type*} [CommSemiring L] [Algebra K L] [Algebra L ℂ]
    [IsScalarTower K L ℂ] (σ : ℂ ≃ₐ[L] ℂ) (f : Newform N k) :
    σ.restrictScalars K • f = σ • f :=
  smul_eq_iff.mpr fun n ↦ by simp

/-- The conjugate $`\sigma \cdot f` depends only on {name}`σ` as a ring automorphism of
$`\mathbb{C}`: it is the conjugate by {name}`σ` viewed as an automorphism over $`\mathbb{Q}`. -/
theorem toRatAlgEquiv_smul (σ : ℂ ≃ₐ[K] ℂ) (f : Newform N k) :
    (σ : ℂ ≃+* ℂ).toRatAlgEquiv • f = σ • f :=
  smul_eq_iff.mpr fun n ↦ by simp

/-- Complex conjugation, as an automorphism of $`\mathbb{C}` over $`\mathbb{R}`, acts as
{name}`Newform.conj`. -/
theorem conjAe_smul (f : Newform N k) : Complex.conjAe • f = f.conj :=
  smul_eq_iff.mpr fun n ↦ by rw [qExpansion_coeff_conj, Complex.conjAe_coe]

/-- For a quartic nebentypus with `χ(u) = i`, complex conjugation sends `f` to `f.conj`, whose
nebentypus `conj ∘ χ` takes the value `-i` at `u`. This is a Galois conjugate of `χ`, so the Galois
orbit of the character is kept, but it is not `χ`, so the space of nebentypus `χ` is not. -/
example (f : Newform N k) (u : (ZMod N)ˣ) (hu : (f.χ u : ℂ) = Complex.I) :
    Complex.conjAe • f = f.conj ∧ ((Complex.conjAe • f).χ u : ℂ) = -Complex.I ∧
      (Complex.conjAe • f).χ = (Units.map (Complex.conjAe : ℂ →* ℂ)).comp f.χ ∧
      (Complex.conjAe • f).χ ≠ f.χ := by
  have h : ((Complex.conjAe • f).χ u : ℂ) = -Complex.I := by
    rw [coe_χ_smul_apply, hu, Complex.conjAe_coe, Complex.conj_I]
  refine ⟨conjAe_smul f, h, χ_smul _ f, fun he ↦ Complex.I_ne_zero ?_⟩
  rw [he, hu] at h
  linear_combination h / 2

end Action

section Orbit

variable {K : Type*} [Field K] [Algebra K ℂ] (f : Newform N k) {L : IntermediateField K ℂ}
  (hL : L = IntermediateField.adjoin K
    (Set.range fun n : ℕ+ ↦ (qExpansion 1 f.toCuspForm).coeff n))

include hL in
/-- The Fourier coefficients of {lean}`f` lie in the field {lean}`L` that they generate over
{lean}`K`. -/
theorem coeff_mem_of_eq_adjoin (n : ℕ+) : (qExpansion 1 f.toCuspForm).coeff n ∈ L :=
  hL.ge (IntermediateField.subset_adjoin K _ (Set.mem_range_self n))

include hL in
/-- The field {lean}`L` generated over {lean}`K` by the coefficients of {lean}`f` is
finite-dimensional over {lean}`K`: it lies in the field generated over {lean}`K` by a
$`\mathbb{Q}`-basis of the coefficient field $`K_f`. -/
theorem finiteDimensional_of_eq_adjoin : FiniteDimensional K L := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K ℂ).injective).mpr inferInstance
  let b := Module.finBasis ℚ (CoefficientField f)
  have : FiniteDimensional K (IntermediateField.adjoin K (Set.range fun i ↦ (b i : ℂ))) :=
    IntermediateField.finiteDimensional_adjoin <| by
      rintro _ ⟨i, rfl⟩
      exact (IntermediateField.isIntegral_iff.mp (Algebra.IsIntegral.isIntegral (b i))).tower_top
  -- every element of `K_f` is a `ℚ`-linear combination of the basis
  have hb (x : CoefficientField f) :
      (x : ℂ) ∈ IntermediateField.adjoin K (Set.range fun i ↦ (b i : ℂ)) := by
    rw [← b.sum_repr x, IntermediateField.coe_sum]
    exact sum_mem fun i _ ↦ by
      rw [IntermediateField.coe_smul]
      exact SubfieldClass.qsmul_mem _ _ (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
  have hle : L ≤ IntermediateField.adjoin K (Set.range fun i ↦ (b i : ℂ)) := by
    refine hL.trans_le (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro _ ⟨n, rfl⟩
    exact hb ⟨_, coeff_mem_CoefficientField f n⟩
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

include hL in
/-- Two automorphisms of $`\mathbb{C}` over {lean}`K` give the same conjugate of {lean}`f` exactly
when they agree on the field {lean}`L` generated over {lean}`K` by the coefficients of {lean}`f`. -/
theorem smul_eq_smul_iff_comp_val_eq {σ τ : ℂ ≃ₐ[K] ℂ} :
    σ • f = τ • f ↔ (σ : ℂ →ₐ[K] ℂ).comp L.val = (τ : ℂ →ₐ[K] ℂ).comp L.val := by
  refine ⟨fun h ↦ IntermediateField.algHom_ext_of_eq_adjoin K hL ?_,
    fun h ↦ smul_eq_iff.mpr fun n ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    simpa using congrArg (fun g : Newform N k ↦ (qExpansion 1 g.toCuspForm).coeff n) h
  · rw [qExpansion_coeff_smul]
    exact (DFunLike.congr_fun h ⟨_, coeff_mem_of_eq_adjoin f hL n⟩).symm

/-- *Conjugates and embeddings.* The conjugates of {lean}`f` over {lean}`K` correspond to the
{lean}`K`-embeddings into $`\mathbb{C}` of the field {lean}`L` generated over {lean}`K` by the
coefficients of {lean}`f`: $`\sigma \cdot f` corresponds to the restriction of {name}`σ` to
{lean}`L` ({forward}`orbitEquivAlgHom_smul`). Every embedding of {lean}`L` extends to an
automorphism of $`\mathbb{C}` since {lean}`L` is algebraic over {lean}`K`. -/
noncomputable def orbitEquivAlgHom : MulAction.orbit (ℂ ≃ₐ[K] ℂ) f ≃ (L →ₐ[K] ℂ) :=
  Equiv.ofBijective
    (fun g ↦ ((MulAction.mem_orbit_iff.mp g.property).choose : ℂ →ₐ[K] ℂ).comp L.val) <| by
    have : Algebra.IsAlgebraic K L := hL ▸ IntermediateField.isAlgebraic_adjoin
      (by rintro _ ⟨n, rfl⟩; exact (f.isIntegral_qExpansion_coeff n).tower_top)
    -- the automorphism chosen for `g` takes `f` to `g`
    have hσ (g : MulAction.orbit (ℂ ≃ₐ[K] ℂ) f) :
        (MulAction.mem_orbit_iff.mp g.property).choose • f = g :=
      (MulAction.mem_orbit_iff.mp g.property).choose_spec
    refine ⟨fun g g' h ↦ Subtype.ext ?_, fun φ ↦ ?_⟩
    · exact (hσ g).symm.trans (((smul_eq_smul_iff_comp_val_eq f hL).mpr h).trans (hσ g'))
    · obtain ⟨τ, hτ⟩ := IntermediateField.exists_algEquiv_apply_eq_of_isAlgebraic L φ
      exact ⟨⟨τ • f, MulAction.mem_orbit f τ⟩,
        ((smul_eq_smul_iff_comp_val_eq f hL).mp (hσ _)).trans (AlgHom.ext hτ)⟩

/-- The embedding corresponding to a conjugate {lean}`g` of {lean}`f` is the restriction to
{lean}`L` of the automorphism of $`\mathbb{C}` chosen to take {lean}`f` to {lean}`g`. -/
theorem orbitEquivAlgHom_apply (g : MulAction.orbit (ℂ ≃ₐ[K] ℂ) f) :
    orbitEquivAlgHom f hL g =
      ((MulAction.mem_orbit_iff.mp g.property).choose : ℂ →ₐ[K] ℂ).comp L.val :=
  Equiv.ofBijective_apply _ _ g

/-- The embedding corresponding to the conjugate $`\sigma \cdot f` is the restriction of {name}`σ`.
-/
theorem orbitEquivAlgHom_smul (σ : ℂ ≃ₐ[K] ℂ) :
    orbitEquivAlgHom f hL ⟨σ • f, MulAction.mem_orbit f σ⟩ = (σ : ℂ →ₐ[K] ℂ).comp L.val := by
  rw [orbitEquivAlgHom_apply]
  -- the chosen automorphism and `σ` both take `f` to `σ • f`
  exact (smul_eq_smul_iff_comp_val_eq f hL).mp
    (MulAction.mem_orbit_iff.mp (MulAction.mem_orbit f σ)).choose_spec

/-- The Fourier coefficients of a conjugate {lean}`g` of {lean}`f` are the images of those of
{lean}`f` under the embedding corresponding to {lean}`g`. -/
theorem qExpansion_coeff_eq_orbitEquivAlgHom (g : MulAction.orbit (ℂ ≃ₐ[K] ℂ) f) (n : ℕ+) :
    (qExpansion 1 g.val.toCuspForm).coeff n =
      orbitEquivAlgHom f hL g ⟨_, coeff_mem_of_eq_adjoin f hL n⟩ := by
  obtain ⟨_, σ, rfl⟩ := g
  rw [orbitEquivAlgHom_smul]
  simp

end Orbit

/-- *Independence of the extension.* The conjugate $`\sigma \cdot f` depends only on the restriction
of {name}`σ` to the coefficient field of {lean}`f`. -/
theorem smul_eq_smul_iff {K : Type*} [CommSemiring K] [Algebra K ℂ] {σ τ : ℂ ≃ₐ[K] ℂ}
    {f : Newform N k} : σ • f = τ • f ↔ ∀ x ∈ CoefficientField f, σ x = τ x := by
  rw [← toRatAlgEquiv_smul σ, ← toRatAlgEquiv_smul τ,
    smul_eq_smul_iff_comp_val_eq f (CoefficientField_def f), AlgHom.ext_iff, Subtype.forall]
  simp

/-- *Orbit cardinality.* The Galois orbit of a newform {lean}`f` has $`[K_f : \mathbb{Q}]` elements.
-/
theorem natCard_orbit (f : Newform N k) :
    Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) = finrank ℚ (CoefficientField f) := by
  rw [Nat.card_congr (orbitEquivAlgHom f (CoefficientField_def f)), Nat.card_eq_fintype_card,
    AlgHom.card]

/-- `Δ` has `K_f = ℚ`: every automorphism of `ℂ` fixes it, the identity being the only embedding
of `K_f`, and its Galois orbit has `[K_f : ℚ] = 1` element. -/
example : CoefficientField discriminantNewform = ⊥ ∧
    (∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ • discriminantNewform = discriminantNewform) ∧
    Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) discriminantNewform) = 1 := by
  have hcard : Nat.card (MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) discriminantNewform) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun g g' ↦ Subtype.ext ((eq_discriminantNewform _).trans
      (eq_discriminantNewform _).symm)⟩, ⟨⟨_, MulAction.mem_orbit_self _⟩⟩⟩
  refine ⟨?_, fun σ ↦ eq_discriminantNewform _, hcard⟩
  rw [← IntermediateField.finrank_eq_one_iff, ← natCard_orbit, hcard]

/-- *Relative orbit cardinality.* The orbit of a newform {lean}`f` of nebentypus {lean}`χ` under the
automorphisms of $`\mathbb{C}` fixing the character field $`\mathbb{Q}(\chi)` has
$`[K_f : \mathbb{Q}(\chi)]` elements. -/
theorem natCard_orbit_characterField (f : Newform N k) {χ : (ZMod N)ˣ →* ℂˣ} (hf : f.χ = χ) :
    Nat.card (MulAction.orbit (ℂ ≃ₐ[CharacterField χ] ℂ) f) =
      finrank (CharacterField χ)
        (IntermediateField.extendScalars (CharacterField_le_CoefficientField_of_χ_eq f hf)) := by
  rw [Nat.card_congr (orbitEquivAlgHom f (extendScalars_CoefficientField_eq_adjoin f hf)),
    Nat.card_eq_fintype_card, AlgHom.card]

/-- The automorphisms of $`\mathbb{C}` fixing the character field $`\mathbb{Q}(\chi)` preserve the
nebentypus {lean}`χ`. -/
theorem χ_smul_of_χ_eq {χ : (ZMod N)ˣ →* ℂˣ} (σ : ℂ ≃ₐ[CharacterField χ] ℂ) {f : Newform N k}
    (hf : f.χ = χ) : (σ • f).χ = χ := by
  ext u
  rw [coe_χ_smul_apply, hf]
  exact σ.commutes ⟨_, char_mem_CharacterField χ u⟩

/-- The automorphisms of $`\mathbb{C}` fixing the character field $`\mathbb{Q}(\chi)` permute the
newforms of nebentypus {lean}`χ`. -/
noncomputable instance instMulActionCharacterField (χ : (ZMod N)ˣ →* ℂˣ) :
    MulAction (ℂ ≃ₐ[CharacterField χ] ℂ) {f : Newform N k // f.χ = χ} where
  smul σ f := ⟨σ • f.val, χ_smul_of_χ_eq σ f.property⟩
  one_smul f := Subtype.ext (one_smul (ℂ ≃ₐ[CharacterField χ] ℂ) f.val)
  mul_smul σ τ f := Subtype.ext (mul_smul σ τ f.val)

/-- The action on the newforms of nebentypus {lean}`χ` is the action on all newforms. -/
@[simp]
theorem coe_smul_characterField {χ : (ZMod N)ˣ →* ℂˣ} (σ : ℂ ≃ₐ[CharacterField χ] ℂ)
    (f : {f : Newform N k // f.χ = χ}) :
    ((σ • f : {f : Newform N k // f.χ = χ}) : Newform N k) = σ • (f : Newform N k) :=
  rfl

/-! ### Conjugates by embeddings -/

/-- The conjugate $`\sigma \cdot f` of {lean}`f` by an automorphism {name}`σ` of $`\mathbb{C}` is
the conjugate $`f^{\varphi}` of {lean}`f` by the restriction $`\varphi` of {name}`σ` to the
coefficient field $`K_f`. -/
theorem smul_eq_galoisConjugate (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) :
    σ • f = f.galoisConjugate ((σ : ℂ →ₐ[ℚ] ℂ).comp (CoefficientField f).val) :=
  (galoisConjugate_eq_iff.mpr fun n ↦ by simp).symm

/-- The conjugate of {lean}`f` by the embedding that {name}`HeckeRing.GL2.Newform.orbitEquivAlgHom`
attaches to a member {lean}`g` of the Galois orbit of {lean}`f` is {lean}`g`. -/
@[simp]
theorem galoisConjugate_orbitEquivAlgHom (f : Newform N k)
    (g : MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f) :
    f.galoisConjugate (orbitEquivAlgHom f (CoefficientField_def f) g) = g :=
  galoisConjugate_eq_iff.mpr (qExpansion_coeff_eq_orbitEquivAlgHom f _ g)

/-- *The Galois orbit consists of the conjugates by embeddings* (Diamond–Shurman §6.5): the Galois
orbit of {lean}`f` is the set of its conjugates $`f^{\varphi}` by the embeddings $`\varphi` of
$`K_f` into $`\mathbb{C}`. -/
theorem orbit_eq_range_galoisConjugate (f : Newform N k) :
    MulAction.orbit (ℂ ≃ₐ[ℚ] ℂ) f = Set.range f.galoisConjugate := by
  refine Set.ext fun g ↦ ⟨fun hg ↦ ⟨_, f.galoisConjugate_orbitEquivAlgHom ⟨g, hg⟩⟩, ?_⟩
  rintro ⟨φ, rfl⟩
  obtain ⟨g, rfl⟩ := (orbitEquivAlgHom f (CoefficientField_def f)).surjective φ
  rw [galoisConjugate_orbitEquivAlgHom]
  exact g.property

/-- *Conjugate newforms have coefficient fields of the same degree*:
$`[K_{\sigma \cdot f} : \mathbb{Q}]` and $`[K_f : \mathbb{Q}]` are both the size of the common
Galois orbit. -/
@[simp]
theorem finrank_coefficientField_smul (σ : ℂ ≃ₐ[ℚ] ℂ) (f : Newform N k) :
    finrank ℚ (CoefficientField (σ • f)) = finrank ℚ (CoefficientField f) := by
  rw [← natCard_orbit, ← natCard_orbit, MulAction.orbit_smul]

/-! ### Completeness -/

/-- *Completeness* (Diamond–Shurman §6.5): the sizes of the Galois orbits of the newforms of level
{lean}`N` and weight {lean}`k`, which are their degrees $`[K_f : \mathbb{Q}]`
({name}`natCard_orbit`), sum to the dimension of the new subspace, of which the newforms form a
basis ({name}`MulAction.sum_natCard_orbit`). -/
theorem sum_natCard_orbit_eq_finrank_cuspFormsNew
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))] :
    ∑ ω : MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k), Nat.card ω.orbit =
      finrank ℂ (cuspFormsNew N k) := by
  rw [finrank_cuspFormsNew, MulAction.sum_natCard_orbit]

/-- *Orbits whose degrees fill the new subspace are all the orbits*: Galois orbits of newforms of
level {lean}`N` and weight {lean}`k` whose degrees sum to the dimension of the new subspace exhaust
the orbits, since every orbit is nonempty ({name}`MulAction.eq_univ_of_sum_natCard_orbit_eq`). -/
theorem eq_univ_of_sum_natCard_orbit_eq
    [Fintype (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))]
    {S : Finset (MulAction.orbitRel.Quotient (ℂ ≃ₐ[ℚ] ℂ) (Newform N k))}
    (h : ∑ ω ∈ S, Nat.card ω.orbit = finrank ℂ (cuspFormsNew N k)) : S = Finset.univ :=
  MulAction.eq_univ_of_sum_natCard_orbit_eq (h.trans (finrank_cuspFormsNew N k))

end HeckeRing.GL2.Newform
