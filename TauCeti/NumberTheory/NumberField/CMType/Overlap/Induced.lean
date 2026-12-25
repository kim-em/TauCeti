/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Overlap.Descent
import Mathlib.Algebra.BigOperators.Ring.Nat
import TauCeti.Algebra.Ring.Aut
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Overlap characters of induced CM types

Inducing a CM type $`\Phi` on $`E_0` along $`f`, a ring homomorphism from $`E_0` to $`E`
({name}`TauCeti.CMType.induced`) multiplies its overlap character by the number of extensions of
each complex embedding along $`f`. For a finite extension of fields $`K / F` every complex embedding
of $`F` has $`[K : F]` extensions, so the character of the induced type $`\Phi_K` is $`[K : F]`
times that of $`\Phi`: $`a^0_{\Phi_K} = [K : F] \cdot a^0_{\Phi}`. Together with product additivity
({name (scope := "TauCeti.NumberTheory.NumberField.CMType.Overlap.Prod")}`TauCeti.CMType.galoisAverageOverlap_prod`),
this computes the overlap character of a product of CM types induced from subfields in terms of the
characters of the original types.

## Main results

* {forward}`TauCeti.CMType.overlap_induced`, {forward}`TauCeti.CMType.averageOverlap_induced`: if
  every complex embedding of $`E_0` has exactly $`n` extensions along $`f`, then
  $`a_{\Phi_E} = n \cdot a_{\Phi}` and $`a^0_{\Phi_E} = n \cdot a^0_{\Phi}`.
* {forward}`TauCeti.CMType.overlap_induced_algebraMap`,
  {forward}`TauCeti.CMType.averageOverlap_induced_algebraMap`: for a finite field extension
  $`K / F`, the same with $`n = [K : F]`.
* {forward}`TauCeti.CMType.galoisAverageOverlap_induced`,
  {forward}`TauCeti.CMType.galoisAverageOverlap_induced_algebraMap`: the corresponding identities of
  CM class functions on the absolute Galois group of $`\mathbb{Q}`.

## References

* F. Andreatta, E. Z. Goren, B. Howard, K. Madapusi Pera, *Faltings heights of abelian varieties
  with complex multiplication*, Ann. of Math. 187 (2018), §9.
* P. Colmez, _Périodes des variétés abéliennes à multiplication complexe_, Ann. of Math. 138
  (1993), §0.
-/

public section

open Module _root_.NumberField Finset

namespace TauCeti.CMType

variable {E₀ E : Type*} [CommRing E₀] [CommRing E] [StarCompCommute E₀] [StarCompCommute E]

omit [StarCompCommute E₀] [StarCompCommute E] in
/-- If {lean}`E` has finitely many complex embeddings and each complex embedding of {lean}`E₀` has
exactly {lean}`n` extensions along {lean}`f`, then either $`n = 0` and {lean}`E` has no complex
embeddings, or {lean}`E₀` has finitely many complex embeddings. -/
private theorem isEmpty_or_finite_of_natCard_eq [Finite (E →+* ℂ)] {f : E₀ →+* E} {n : ℕ}
    (hf : ∀ φ : E₀ →+* ℂ, Nat.card {ψ : E →+* ℂ // ψ.comp f = φ} = n) :
    (n = 0 ∧ IsEmpty (E →+* ℂ)) ∨ Finite (E₀ →+* ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .inl ⟨rfl, ⟨fun ψ ↦ (Finite.card_eq_zero_iff.mp (hf (ψ.comp f))).false ⟨ψ, rfl⟩⟩⟩
  · exact .inr <| Finite.of_surjective (fun ψ : E →+* ℂ ↦ ψ.comp f) fun φ ↦
      have ⟨ψ, hψ⟩ := (Nat.card_pos_iff.mp ((hf φ).symm ▸ hn)).1.some
      ⟨ψ, hψ⟩

omit [StarCompCommute E₀] in
/-- Every overlap on a ring without complex embeddings vanishes. -/
private theorem overlap_eq_zero_of_isEmpty [IsEmpty (E →+* ℂ)] (Ψ : CMType E) (σ : RingAut ℂ) :
    Ψ.overlap σ = 0 := by
  rw [overlap_def, Set.eq_empty_of_isEmpty (_ ∩ _), Set.ncard_empty]

/-- *Overlaps of induced types.* If every complex embedding of {lean}`E₀` has exactly {lean}`n`
extensions along {lean}`f : E₀ →+* E`, then inducing along {lean}`f` multiplies the overlap by
{lean}`n`: $`a_{\Phi_E}(\sigma) = n \cdot a_{\Phi}(\sigma)`. -/
theorem overlap_induced [Finite (E →+* ℂ)] {f : E₀ →+* E} {n : ℕ}
    (hf : ∀ φ : E₀ →+* ℂ, Nat.card {ψ : E →+* ℂ // ψ.comp f = φ} = n) (Φ : CMType E₀)
    (σ : RingAut ℂ) : (Φ.induced f).overlap σ = n * Φ.overlap σ := by
  classical
  obtain ⟨rfl, _⟩ | _ := isEmpty_or_finite_of_natCard_eq hf
  · rw [overlap_eq_zero_of_isEmpty, zero_mul]
  have := Fintype.ofFinite (E₀ →+* ℂ)
  -- The embeddings counted on the left are those whose restriction along `f` is counted on the
  -- right; count them fibrewise over their restrictions.
  have h : {ψ : E →+* ℂ | ψ ∈ Φ.induced f ∧ (σ : ℂ →+* ℂ).comp ψ ∈ Φ.induced f} =
      (·.comp f) ⁻¹' {φ | φ ∈ Φ ∧ (σ : ℂ →+* ℂ).comp φ ∈ Φ}.toFinset := by
    ext ψ
    simp [RingHom.comp_assoc]
  rw [overlap_eq_ncard, overlap_eq_ncard, h, ← Nat.card_coe_set_eq,
    Finset.card_preimage_eq_sum_card_image_eq fun _ _ ↦ Set.toFinite _]
  simp [hf, Set.ncard_eq_toFinset_card', mul_comm]

/-- *Averaged overlaps of induced types.* If every complex embedding of {lean}`E₀` has exactly
{lean}`n` extensions along {lean}`f : E₀ →+* E`, then inducing along {lean}`f` multiplies the
conjugacy-averaged overlap by {lean}`n`: $`a^0_{\Phi_E}(\sigma) = n \cdot a^0_{\Phi}(\sigma)`. -/
theorem averageOverlap_induced [Finite (E →+* ℂ)] {f : E₀ →+* E} {n : ℕ}
    (hf : ∀ φ : E₀ →+* ℂ, Nat.card {ψ : E →+* ℂ // ψ.comp f = φ} = n) (Φ : CMType E₀)
    (σ : RingAut ℂ) : (Φ.induced f).averageOverlap σ = n * Φ.averageOverlap σ := by
  classical
  obtain ⟨rfl, _⟩ | _ := isEmpty_or_finite_of_natCard_eq hf
  · simp [averageOverlap_def, overlap_eq_zero_of_isEmpty]
  -- Average both sides over one finite quotient through which `Aut(ℂ)` acts on the embeddings
  -- of both `E₀` and `E`.
  let ρ := (RingAut.toPermRingHom E₀ ℂ).prod (RingAut.toPermRingHom E ℂ)
  let π := ρ.rangeRestrict
  let := Fintype.ofFinite ρ.range
  obtain ⟨s, hs⟩ := ρ.rangeRestrict_surjective.hasRightInverse
  have hker (τ : RingAut ℂ) (hτ : π τ = 1) :
      RingAut.toPermRingHom E₀ ℂ τ = 1 ∧ RingAut.toPermRingHom E ℂ τ = 1 :=
    Prod.ext_iff.mp (congrArg Subtype.val hτ)
  rw [averageOverlap_eq_inv_card_mul_sum π
      (fun τ hτ ↦ RingAut.comp_eq_of_toPermRingHom_eq_one (hker τ hτ).2) hs,
    averageOverlap_eq_inv_card_mul_sum π
      (fun τ hτ ↦ RingAut.comp_eq_of_toPermRingHom_eq_one (hker τ hτ).1) hs]
  simp only [overlap_induced hf, Nat.cast_mul, ← Finset.mul_sum]
  ring

/-! ### Induction along a finite field extension -/

section Field

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

variable [StarCompCommute F] [StarCompCommute K] [Finite (K →+* ℂ)]

/-- Inducing a CM type along a finite field extension $`K / F` multiplies its overlap by the
degree: $`a_{\Phi_K}(\sigma) = [K : F] \cdot a_{\Phi}(\sigma)`. -/
@[simp]
theorem overlap_induced_algebraMap (Φ : CMType F) (σ : RingAut ℂ) :
    (Φ.induced (algebraMap F K)).overlap σ = finrank F K * Φ.overlap σ :=
  overlap_induced (ComplexEmbedding.natCard_comp_algebraMap_eq K ·) Φ σ

/-- Inducing a CM type along a finite field extension $`K / F` multiplies its conjugacy-averaged
overlap by the degree: $`a^0_{\Phi_K}(\sigma) = [K : F] \cdot a^0_{\Phi}(\sigma)`. -/
@[simp]
theorem averageOverlap_induced_algebraMap (Φ : CMType F) (σ : RingAut ℂ) :
    (Φ.induced (algebraMap F K)).averageOverlap σ = finrank F K * Φ.averageOverlap σ :=
  averageOverlap_induced (ComplexEmbedding.natCard_comp_algebraMap_eq K ·) Φ σ

end Field

/-! ### The induced CM class function on the absolute Galois group -/

variable (Ω : Type*) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [Algebra Ω ℂ]

/-- If every complex embedding of {lean}`E₀` has exactly {lean}`n` extensions along
{lean}`f : E₀ →+* E`, the overlap character of the induced type on the absolute Galois group of
$`\mathbb{Q}` is {lean}`n` times that of {lean}`Φ`. -/
theorem galoisAverageOverlap_induced [Algebra ℚ E₀] [FiniteDimensional ℚ E₀] [Algebra ℚ E]
    [FiniteDimensional ℚ E] {f : E₀ →+* E} {n : ℕ}
    (hf : ∀ φ : E₀ →+* ℂ, Nat.card {ψ : E →+* ℂ // ψ.comp f = φ} = n) (Φ : CMType E₀) :
    galoisAverageOverlap Ω (Φ.induced f) = n • galoisAverageOverlap Ω Φ := by
  have : Finite (E →+* ℂ) := (RingHom.equivRatAlgHom E ℂ).finite_iff.mpr inferInstance
  ext g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective_of_isAlgClosed (Ω := ℂ) g
  simp only [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, Submodule.coe_smul_of_tower,
    Pi.smul_apply, galoisAverageOverlap_restrictNormal, averageOverlap_induced hf,
    nsmul_eq_mul (α := ℚ)]

/-- For number fields $`F \subseteq K`, the overlap character of the type induced from {lean}`Φ` on
the absolute Galois group of $`\mathbb{Q}` is $`[K : F]` times that of {lean}`Φ`. -/
@[simp]
theorem galoisAverageOverlap_induced_algebraMap {F K : Type*} [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] [StarCompCommute F] [StarCompCommute K]
    (Φ : CMType F) :
    galoisAverageOverlap Ω (Φ.induced (algebraMap F K)) =
      finrank F K • galoisAverageOverlap Ω Φ :=
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  galoisAverageOverlap_induced Ω (ComplexEmbedding.natCard_comp_algebraMap_eq K ·) Φ

end TauCeti.CMType
