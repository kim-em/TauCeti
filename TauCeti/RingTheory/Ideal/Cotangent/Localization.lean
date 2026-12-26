/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Localization.Integer
import scripts.DocRoles

set_option doc.verso true

/-!
# Cotangent spaces and localization at a maximal ideal

Let $`p` be a maximal ideal of a commutative ring $`R`, and let $`R_p` be a localization of $`R` at
$`p`. The map from $`R` to $`R_p` identifies the cotangent space $`p / p^2` with the cotangent space
$`pR_p / (pR_p)^2` of the local ring $`R_p`. This file constructs that identification and proves
that it is semilinear for the canonical equivalence between the two residue fields. So the two
cotangent spaces have the same dimension, and when $`R_p` is Noetherian its regularity can be read
off from the dimension of $`p / p^2` over $`R / p`.

This is the localization bridge used to compare the augmentation-ideal model of the tangent
space of an affine group with the Zariski tangent space of its spectrum at the identity.

The file also has a lemma at an arbitrary prime $`q` of a ring $`A`,
{forward}`Ideal.exists_lift_linearIndependent_toCotangent`: a finite family in the maximal ideal of
a localization of $`A` at $`q` can be cleared of denominators while preserving linear independence
of its cotangent classes and its product up to a unit.

## Main declarations

* {forward}`Ideal.exists_lift_linearIndependent_toCotangent`: clears denominators in a finite family
  with linearly independent cotangent classes.
* {forward}`Ideal.cotangentLocalizationEquiv`: localization at a maximal ideal preserves the
  cotangent space.
* {forward}`Ideal.cotangentLocalizationEquiv_smul`: the equivalence is semilinear for the canonical
  residue-field equivalence.
* {forward}`Ideal.finrank_cotangent_eq_finrank_cotangentSpace`: the two cotangent spaces have the
  same dimension over their residue fields.
* {forward}`Ideal.isRegularLocalRing_iff_finrank_cotangent`: a Noetherian $`R_p` is regular exactly
  when $`p / p^2` has dimension $`\dim R_p`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §10.a.
-/

public section

open IsLocalRing

namespace Ideal

/-- Let {lean}`L` be a localization of {lean}`A` at a prime {lean}`q`. A finite family in the
maximal ideal of {lean}`L` with linearly independent cotangent classes admits representatives in
{lean}`A` whose images still have linearly independent cotangent classes and whose product agrees
with the original product in {lean}`L` up to a unit. -/
theorem exists_lift_linearIndependent_toCotangent {A L : Type*} [CommRing A] [CommRing L]
    [Algebra A L] (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime L q] [IsLocalRing L]
    {ι : Type*} [Fintype ι] (f : ι → maximalIdeal L)
    (hli : LinearIndependent (IsLocalRing.ResidueField L)
      fun i ↦ (maximalIdeal L).toCotangent (f i)) :
    ∃ (b : ι → A) (hb : ∀ i, algebraMap A L (b i) ∈ maximalIdeal L),
      LinearIndependent (IsLocalRing.ResidueField L)
        (fun i ↦ (maximalIdeal L).toCotangent ⟨algebraMap A L (b i), hb i⟩) ∧
      ∃ u : L, IsUnit u ∧ algebraMap A L (∏ i, b i) = (∏ i, (f i : L)) * u := by
  choose s b hb using fun i ↦ IsLocalization.exists_integer_multiple' q.primeCompl (f i : L)
  have hu (i : ι) : IsUnit (algebraMap A L (s i)) := IsLocalization.map_units L (s i)
  have hbm (i : ι) : algebraMap A L (b i) ∈ maximalIdeal L :=
    hb i ▸ Ideal.mul_mem_right _ _ (f i).property
  refine ⟨b, hbm, ?_, ∏ i, algebraMap A L (s i), IsUnit.prod_univ_iff.mpr hu, ?_⟩
  · -- The classes of the `bᵢ` are unit multiples of those of the `fᵢ`.
    let w (i : ι) : (IsLocalRing.ResidueField L)ˣ := (hu i).unit.map (residue L)
    convert hli.units_smul w using 1
    ext i
    have : (⟨algebraMap A L (b i), hbm i⟩ : maximalIdeal L) = algebraMap A L (s i) • f i :=
      Subtype.ext <| (hb i).trans <| by rw [Submodule.coe_smul, smul_eq_mul, mul_comm]
    simp [this, ← toCotangentSpace_apply, w, Units.smul_def, ← ResidueField.algebraMap_eq]
  · rw [map_prod, Finset.prod_congr rfl fun i _ ↦ hb i, Finset.prod_mul_distrib]

variable {R : Type*} [CommRing R] (p : Ideal R) [p.IsMaximal]
variable (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p] [IsLocalRing Rₚ]

private theorem le_comap_maximalIdeal : p ≤ (maximalIdeal Rₚ).comap (Algebra.ofId R Rₚ) :=
  (IsLocalization.AtPrime.under_maximalIdeal Rₚ p).ge

/-- The cotangent map $`p / p^2 \to pR_p / (pR_p)^2` induced by localization is bijective. -/
private theorem mapCotangent_algebraMap_bijective :
    Function.Bijective (p.mapCotangent (maximalIdeal Rₚ) (Algebra.ofId R Rₚ)
      (le_comap_maximalIdeal p Rₚ)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    obtain ⟨x, rfl⟩ := p.toCotangent_surjective a
    rw [mapCotangent_toCotangent, toCotangent_eq_zero] at ha
    rw [toCotangent_eq_zero, ← IsLocalization.AtPrime.under_maximalIdeal_pow p Rₚ 2]
    exact ha
  · intro a
    obtain ⟨⟨z, hz⟩, rfl⟩ := (maximalIdeal Rₚ).toCotangent_surjective a
    obtain ⟨y, hy⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow p Rₚ 2).surjective
      (Ideal.Quotient.mk _ z)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk, Ideal.Quotient.eq] at hy
    have hx : x ∈ p := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p x]
      simpa using add_mem (Ideal.pow_le_self two_ne_zero hy) hz
    exact ⟨p.toCotangent ⟨x, hx⟩, (toCotangent_eq _).2 hy⟩

/-- The canonical linear equivalence $`p / p^2 \simeq pR_p / (pR_p)^2` induced by localization. -/
noncomputable def cotangentLocalizationEquiv :
    p.Cotangent ≃ₗ[R] (maximalIdeal Rₚ).Cotangent :=
  .ofBijective _ (mapCotangent_algebraMap_bijective p Rₚ)

/-- On a class represented by $`x \in p`, the cotangent localization equivalence is induced by the
ring localization map. -/
@[simp]
theorem cotangentLocalizationEquiv_toCotangent (x : p) :
    cotangentLocalizationEquiv p Rₚ (p.toCotangent x) =
      (maximalIdeal Rₚ).toCotangent
        ⟨algebraMap R Rₚ x, (IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p x).2 x.property⟩ :=
  (rfl)

/-- The cotangent localization equivalence is semilinear for the canonical equivalence between
the residue field $`R / p` and the residue field of {lean}`Rₚ`. -/
@[simp]
theorem cotangentLocalizationEquiv_smul (r : R ⧸ p) (x : p.Cotangent) :
    cotangentLocalizationEquiv p Rₚ (r • x) =
      IsLocalization.AtPrime.equivQuotMaximalIdeal p Rₚ r • cotangentLocalizationEquiv p Rₚ x := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  simp [← Ideal.Quotient.algebraMap_eq,
    IsScalarTower.algebraMap_apply R Rₚ (Rₚ ⧸ maximalIdeal Rₚ)]

/-- Localization at a maximal ideal {lean}`p` preserves the dimension of the cotangent space:
$`p / p^2` over $`R / p` has the dimension of the cotangent space of {lean}`Rₚ` over its residue
field. -/
theorem finrank_cotangent_eq_finrank_cotangentSpace :
    Module.finrank (R ⧸ p) p.Cotangent =
      Module.finrank (IsLocalRing.ResidueField Rₚ) (CotangentSpace Rₚ) := by
  have h := lift_rank_eq_of_equiv_equiv (R' := IsLocalRing.ResidueField Rₚ)
    (M' := CotangentSpace Rₚ) (IsLocalization.AtPrime.equivQuotMaximalIdeal p Rₚ)
    (cotangentLocalizationEquiv p Rₚ).toAddEquiv
    (IsLocalization.AtPrime.equivQuotMaximalIdeal p Rₚ).bijective
    (cotangentLocalizationEquiv_smul p Rₚ)
  rw [Module.finrank, Module.finrank, ← Cardinal.toNat_lift, h, Cardinal.toNat_lift]

/-- A Noetherian localization {lean}`Rₚ` at a maximal ideal {lean}`p` is a regular local ring if and
only if $`p / p^2` has dimension $`\dim R_p` over $`R / p`. -/
theorem isRegularLocalRing_iff_finrank_cotangent [IsNoetherianRing Rₚ] :
    IsRegularLocalRing Rₚ ↔
      (Module.finrank (R ⧸ p) p.Cotangent : WithBot ℕ∞) = ringKrullDim Rₚ := by
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace,
    finrank_cotangent_eq_finrank_cotangentSpace p Rₚ]

end Ideal
