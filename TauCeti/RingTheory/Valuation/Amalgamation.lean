/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.TensorProduct.LocalRing
import TauCeti.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Amalgamating valuation rings over a common subfield

Let $`K_1` and $`K_2` be field extensions of $`K_0`, and let $`V_1 \subseteq K_1`,
$`V_2 \subseteq K_2` be valuation subrings with $`V_1 \cap K_0 = V_2 \cap K_0`. Then some residue
field $`\kappa(P)` of $`K_1 \otimes_{K_0} K_2` has a valuation subring $`W` with $`W \cap K_1 = V_1`
and $`W \cap K_2 = V_2` ({forward}`ValuationSubring.exists_comap_eq_of_comap_eq`). This is the field
case of amalgamating two points of valuation spectra that agree on a common subring, which is how
points of fibre products of adic spaces are produced.

Write $`V_0 = V_1 \cap K_0`. Both $`V_1` and $`V_2` are torsion-free, hence flat, over the valuation
ring $`V_0`, so $`b \otimes 1` and $`1 \otimes c` are nonzerodivisors of $`V_1 \otimes_{V_0} V_2`
for nonzero $`b` and $`c`. The extensions of the two maximal ideals generate a proper ideal,
contained in a prime $`Q`, and a minimal prime $`P_0 \subseteq Q` consists of zerodivisors. Hence
$`V_1` and $`V_2`, and so $`K_1` and $`K_2`, embed in the fraction field $`L` of
$`(V_1 \otimes_{V_0} V_2) / P_0`. A valuation subring of $`L` whose nonunits contain the image of
$`Q` dominates the images of $`V_1` and $`V_2`, so it restricts to them.

## Main results

* {forward}`ValuationSubring.exists_residueField_of_ringHom`: two embeddings into a field $`L`
  agreeing on $`K_0` factor through a residue field of $`K_1 \otimes_{K_0} K_2`, which carries the
  pullback of any valuation subring of $`L`.
* {forward}`ValuationSubring.exists_comap_eq_of_comap_eq`: the amalgamation of valuation subrings.

## References

* R. Huber, _Étale cohomology of rigid analytic varieties and adic spaces_, Aspects of
  Mathematics E30, Vieweg, 1996, (1.1.14)(f).
* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217
  (1994), proof of Lemma 3.9(i).
* [Stacks Project, Tag 0539](https://stacks.math.columbia.edu/tag/0539) (torsion-free modules
  over valuation rings are flat) and [Tag 00IA](https://stacks.math.columbia.edu/tag/00IA)
  (valuation rings dominating a local ring).
-/

public section

open scoped TensorProduct nonZeroDivisors

open Algebra.TensorProduct IsLocalRing

namespace ValuationSubring

section Amalgamation

variable {K₀ K₁ K₂ : Type*} [Field K₀] [Field K₁] [Field K₂] [Algebra K₀ K₁] [Algebra K₀ K₂]

/-- Two embeddings of {lean}`K₁` and {lean}`K₂` into a field {lean}`L`, agreeing on {lean}`K₀`,
factor through a residue field of $`K_1 \otimes_{K_0} K_2`; a valuation subring of {lean}`L`
therefore pulls back to one of that residue field with the same restrictions to {lean}`K₁` and
{lean}`K₂`. -/
theorem exists_residueField_of_ringHom {L : Type*} [Field L] (W : ValuationSubring L)
    (g₁ : K₁ →+* L) (g₂ : K₂ →+* L) (hg : g₁.comp (algebraMap K₀ K₁) = g₂.comp (algebraMap K₀ K₂)) :
    ∃ (P : Ideal (K₁ ⊗[K₀] K₂)) (_ : P.IsPrime) (W' : ValuationSubring P.ResidueField),
      W'.comap ((algebraMap _ P.ResidueField).comp
          (includeLeftRingHom : K₁ →+* K₁ ⊗[K₀] K₂)) = W.comap g₁ ∧
        W'.comap ((algebraMap _ P.ResidueField).comp
          (includeRight : K₂ →ₐ[K₀] K₁ ⊗[K₀] K₂).toRingHom) = W.comap g₂ := by
  let : Algebra K₀ L := (g₁.comp (algebraMap K₀ K₁)).toAlgebra
  let G₁ : K₁ →ₐ[K₀] L := { g₁ with commutes' := fun _ ↦ rfl }
  let G₂ : K₂ →ₐ[K₀] L := { g₂ with commutes' := fun r ↦ (RingHom.congr_fun hg r).symm }
  let Φ : K₁ ⊗[K₀] K₂ →+* L := (lift G₁ G₂ fun _ _ ↦ .all _ _).toRingHom
  have : (RingHom.ker Φ).IsPrime := RingHom.ker_isPrime Φ
  let h : (RingHom.ker Φ).ResidueField →+* L :=
    IsFractionRing.lift (RingHom.kerLift_injective Φ)
  have hΦ (x : K₁ ⊗[K₀] K₂) : h (algebraMap _ _ x) = Φ x := by
    rw [IsScalarTower.algebraMap_apply _ (_ ⧸ RingHom.ker Φ), IsFractionRing.lift_algebraMap]
    exact RingHom.kerLift_mk Φ x
  refine ⟨RingHom.ker Φ, inferInstance, W.comap h, ?_, ?_⟩ <;>
  · rw [comap_comap]
    congr 1
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, hΦ]
    simp [Φ, G₁, G₂]

/-- *Amalgamation of valuation rings.* Let {lean}`K₁` and {lean}`K₂` be field extensions of
{lean}`K₀`, with valuation subrings $`V_1 \subseteq K_1` and $`V_2 \subseteq K_2` cutting out the
same valuation subring of {lean}`K₀`. Then some residue field $`\kappa(P)` of
$`K_1 \otimes_{K_0} K_2` carries a valuation subring $`W` whose restrictions to {lean}`K₁` and
{lean}`K₂` are {lean}`V₁` and {lean}`V₂`. -/
theorem exists_comap_eq_of_comap_eq (V₁ : ValuationSubring K₁) (V₂ : ValuationSubring K₂)
    (h : V₁.comap (algebraMap K₀ K₁) = V₂.comap (algebraMap K₀ K₂)) :
    ∃ (P : Ideal (K₁ ⊗[K₀] K₂)) (_ : P.IsPrime) (W : ValuationSubring P.ResidueField),
      W.comap ((algebraMap _ P.ResidueField).comp
          (includeLeftRingHom : K₁ →+* K₁ ⊗[K₀] K₂)) = V₁ ∧
        W.comap ((algebraMap _ P.ResidueField).comp
          (includeRight : K₂ →ₐ[K₀] K₁ ⊗[K₀] K₂).toRingHom) = V₂ := by
  -- `V₁` and `V₂` are local algebras over `V₀ = V₁ ∩ K₀ = V₂ ∩ K₀`, flat since torsion-free
  set V₀ := V₁.comap (algebraMap K₀ K₁)
  have h₂ (x) (hx : x ∈ V₀) : algebraMap K₀ K₂ x ∈ V₂ := by rw [h] at hx; exact hx
  let : Algebra V₀ V₁ := ((algebraMap K₀ K₁).restrict V₀ V₁ fun _ hx ↦ hx).toAlgebra
  let : Algebra V₀ V₂ := ((algebraMap K₀ K₂).restrict V₀ V₂ h₂).toAlgebra
  have : IsLocalHom (algebraMap V₀ V₁) := isLocalHom_restrict V₁ _ rfl
  have : IsLocalHom (algebraMap V₀ V₂) := isLocalHom_restrict V₂ _ h
  have : Module.Flat V₀ V₁ := Module.Flat.of_algebraMap_injective_of_isBezout fun _ _ hab ↦
    Subtype.ext ((algebraMap K₀ K₁).injective (congrArg Subtype.val hab))
  have : Module.Flat V₀ V₂ := Module.Flat.of_algebraMap_injective_of_isBezout fun _ _ hab ↦
    Subtype.ext ((algebraMap K₀ K₂).injective (congrArg Subtype.val hab))
  -- a minimal prime `P₀` of `V₁ ⊗[V₀] V₂` below a prime `Q` over both maximal ideals
  obtain ⟨Q, hQ, hJQ⟩ := Ideal.exists_le_maximal _
    (map_maximalIdeal_sup_map_maximalIdeal_ne_top (R := V₀) (A := V₁) (B := V₂))
  obtain ⟨P₀, hP₀, hP₀Q⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q)
  have := hP₀.1.1
  have hdisj := Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP₀
  -- `L = Frac((V₁ ⊗[V₀] V₂) ⧸ P₀)` receives `V₁` and `V₂` injectively, hence `K₁` and `K₂`
  let ψ : V₁ ⊗[V₀] V₂ →+* FractionRing (V₁ ⊗[V₀] V₂ ⧸ P₀) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk P₀)
  have hψ (x) : ψ x = 0 ↔ x ∈ P₀ := by
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨inj₁, inj₂⟩ := ψ.injective_comp_include_of_disjoint_nonZeroDivisors P₀ hψ hdisj
  let g₁ : K₁ →+* FractionRing (V₁ ⊗[V₀] V₂ ⧸ P₀) := IsFractionRing.lift inj₁
  let g₂ : K₂ →+* FractionRing (V₁ ⊗[V₀] V₂ ⧸ P₀) := IsFractionRing.lift inj₂
  have hg : g₁.comp (algebraMap K₀ K₁) = g₂.comp (algebraMap K₀ K₂) := by
    refine IsLocalization.ringHom_ext V₀⁰ (RingHom.ext fun a ↦ ?_)
    -- `algebraMap V₀ V₁` and `algebraMap V₀ V₂` are `RingHom.restrict`s of the field maps and
    -- `algebraMap V₁ K₁`, `algebraMap V₂ K₂` are subtype inclusions, so each side unfolds to
    -- the field map applied to `a`; restate it through `V₁` and `V₂`, where `g₁`, `g₂` compute
    change g₁ (algebraMap V₁ K₁ (algebraMap V₀ V₁ a)) = g₂ (algebraMap V₂ K₂ (algebraMap V₀ V₂ a))
    simp only [g₁, g₂, IsFractionRing.lift_algebraMap, RingHom.comp_apply,
      includeLeftRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, includeRight_apply]
    rw [← Algebra.TensorProduct.algebraMap_apply, algebraMap_apply']
  -- a valuation subring `W` of `L` containing the image of `V₁ ⊗[V₀] V₂`, with the image of `Q`
  -- among its nonunits
  obtain ⟨W, hmem, hnon'⟩ := ψ.exists_valuationSubring_mem_and_image_subset_nonunits hQ.ne_top
    fun x hx ↦ hP₀Q ((hψ x).mp hx)
  obtain ⟨P, _, W', h₁, h₂⟩ := W.exists_residueField_of_ringHom g₁ g₂ hg
  exact ⟨P, inferInstance, W',
    h₁.trans (comap_eq_of_map_maximalIdeal_le _ ψ (le_sup_left.trans hJQ) hmem hnon' g₁
      (IsFractionRing.lift_algebraMap inj₁)),
    h₂.trans (comap_eq_of_map_maximalIdeal_le _ ψ (le_sup_right.trans hJQ) hmem hnon' g₂
      (IsFractionRing.lift_algebraMap inj₂))⟩

end Amalgamation

end ValuationSubring
