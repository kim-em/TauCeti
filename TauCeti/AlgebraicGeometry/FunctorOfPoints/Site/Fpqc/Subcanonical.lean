/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import TauCeti.Algebra.Category.CommAlgCat.UniversalProduct
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Sheaf
import Mathlib.Algebra.Category.Ring.EqualizerPushout
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Sites.CoproductSheafCondition

/-!
# Product-preserving fpqc sheaves and subcanonicity

A presheaf on the affine site `(CommAlgCat R)ᵒᵖ` that preserves finite products is an fpqc sheaf
iff it satisfies the sheaf condition for every single faithfully flat map `φ : A ⟶ B`, that is,
iff `F(A) → F(B) ⇉ F(B ⊗_A B)` is an equalizer for every such `φ`
(`TauCeti.CommAlgCat.isSheafFor_singleton_op_iff`). Indeed a finite family `A ⟶ Bᵢ` covers iff
`A ⟶ ∏ Bᵢ` does, and since finite coproducts in the affine site are universal
(`TauCeti.CommAlgCat.isUniversalColimit_piCofan`), a product-preserving presheaf is a sheaf for the
family iff it is a sheaf for the single map (`Presieve.isSheafFor_sigmaDesc_iff`).

Representable presheaves preserve limits, and faithfully flat descent of elements
(`CommRingCat.isLimitForkPushoutSelfOfFaithfullyFlat`) shows that they satisfy the equalizer
condition, so the algebraic fpqc topology is subcanonical.

## Main declarations

* `TauCeti.CommAlgCat.isSheaf_fpqcTopology_iff_of_preservesFiniteProducts`: the fpqc sheaf
  condition for product-preserving presheaves.
* `TauCeti.CommAlgCat.existsUnique_of_pushout_inl_eq_inr`: faithfully flat descent of elements.
* `TauCeti.CommAlgCat.isSheaf_yoneda_obj_fpqcTopology`: the algebraic fpqc topology is
  subcanonical.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable {R : Type u} [CommRing R]

/-- The map out of the coproduct `op (∏ Bᵢ)` induced by a family `A ⟶ Bᵢ` is the opposite of the
product map `A ⟶ ∏ Bᵢ`. -/
theorem piCofanIsColimit_desc {n : ℕ} {A : CommAlgCat.{u} R} {B : Fin n → CommAlgCat.{u} R}
    (f : ∀ i, A ⟶ B i) :
    Cofan.IsColimit.desc (piCofanIsColimit B) (fun i ↦ (f i).op) =
      (ofHom (AlgHom.pi fun i ↦ (f i).hom)).op :=
  Cofan.IsColimit.hom_ext (piCofanIsColimit B) _ _ fun i ↦ by
    rw [Cofan.IsColimit.fac]
    rfl

theorem isSheaf_fpqcTopology_iff_of_preservesFiniteProducts
    (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v) [PreservesFiniteProducts F] :
    Presieve.IsSheaf (fpqcTopology R) F ↔
      ∀ (A B : CommAlgCat.{u} R) (φ : A ⟶ B), φ.hom.toRingHom.FaithfullyFlat →
        Presieve.IsSheafFor F (.singleton φ.op) := by
  refine ⟨fun hF A B φ hφ ↦ hF.isSheafFor _ (generate_singleton_op_mem_fpqcTopology φ hφ),
    fun h ↦ (isSheaf_fpqcTopology_iff_faithfullyFlat F).mpr fun A n B f hf ↦ ?_⟩
  rw [← Presieve.isSheafFor_sigmaDesc_iff (fun i ↦ (f i).op) (piCofanIsColimit B)
    (isUniversalColimit_piCofan B) F, piCofanIsColimit_desc]
  exact h _ _ _ hf

/-- **Descent of elements along a faithfully flat map.** If `φ : A ⟶ B` is faithfully flat and
`b : B` has the same image under both maps `B ⟶ B ⊗_A B`, then `b` comes from a unique `a : A`. -/
theorem existsUnique_of_pushout_inl_eq_inr {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (hφ : φ.hom.toRingHom.FaithfullyFlat) (b : B)
    (hb : pushout.inl φ φ b = pushout.inr φ φ b) : ∃! a, φ a = b := by
  let ψ : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (φ.hom : A →+* B)
  -- The pushout in `CommAlgCat R` is a pushout of rings.
  have hP := (IsPushout.of_hasPushout φ φ).map (forget₂ (_root_.CommAlgCat.{u} R) CommRingCat.{u})
  simp only [_root_.CommAlgCat.forget₂_commRingCat_map] at hP
  have hb' : (pushout.inl ψ ψ) b = (pushout.inr ψ ψ) b := by
    have h₁ := congrArg (fun g ↦ g.hom b) (hP.inl_isoPushout_hom)
    have h₂ := congrArg (fun g ↦ g.hom b) (hP.inr_isoPushout_hom)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h₁ h₂
    exact h₁.symm.trans ((congrArg hP.isoPushout.hom.hom hb).trans h₂)
  have hl := isLimitForkMapOfIsLimit (forget CommRingCat) _
    (CommRingCat.isLimitForkPushoutSelfOfFaithfullyFlat ψ hφ)
  exact Types.unique_of_type_equalizer _ _ hl b hb'

/-- For a faithfully flat `φ : A ⟶ B`, the functor of points `h_C` of an algebra `C` is a sheaf
for `φ`: algebra maps `C ⟶ B` whose two images in `B ⊗_A B` agree factor uniquely through `φ`. -/
theorem isSheafFor_yoneda_obj_singleton (C : CommAlgCat.{u} R) {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    Presieve.IsSheafFor (yoneda.obj (op C)) (.singleton φ.op) := by
  rw [Presieve.isSheafFor_singleton]
  intro x hx
  -- Test the compatibility of `x` on the two maps `B ⟶ B ⊗_A B`.
  have hcomp : x.unop ≫ pushout.inl φ φ = x.unop ≫ pushout.inr φ φ := by
    have := hx (pushout.inl φ φ).op (pushout.inr φ φ).op (by
      rw [← op_comp, ← op_comp, pushout.condition])
    exact Quiver.Hom.op_inj (by simpa using this)
  have hmem (c : C) : x.unop c ∈ φ.hom.range := by
    obtain ⟨a, ha, -⟩ := existsUnique_of_pushout_inl_eq_inr φ hφ (x.unop c)
      (by simpa using congrArg (fun g ↦ g c) hcomp)
    exact ⟨a, ha⟩
  have hinj : Function.Injective φ := hφ.injective
  let e := AlgEquiv.ofInjective φ.hom hinj
  let y : C ⟶ A := ofHom (e.symm.toAlgHom.comp (x.unop.hom.codRestrict _ hmem))
  have hy : y ≫ φ = x.unop := by
    ext c
    exact congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem c⟩)
  refine ⟨y.op, ?_, fun z hz ↦ ?_⟩
  · simpa using congrArg Quiver.Hom.op hy
  · apply Quiver.Hom.unop_inj
    ext c
    apply hinj
    have h₁ := congrArg (fun g ↦ g.unop c) hz
    have h₂ := congrArg (fun g ↦ g c) hy
    simp only [yoneda_obj_map, Quiver.Hom.unop_op, _root_.CommAlgCat.hom_comp,
      AlgHom.comp_apply] at h₁ h₂
    exact h₁.trans h₂.symm

/-- **The algebraic fpqc topology is subcanonical.** The functor of points `h_C` of every
`R`-algebra `C` is an fpqc sheaf, by faithfully flat descent of algebra maps. -/
theorem isSheaf_yoneda_obj_fpqcTopology (C : CommAlgCat.{u} R) :
    Presieve.IsSheaf (fpqcTopology R) (yoneda.obj (op C)) :=
  (isSheaf_fpqcTopology_iff_of_preservesFiniteProducts _).mpr fun _ _ φ hφ ↦
    isSheafFor_yoneda_obj_singleton C φ hφ

end TauCeti.CommAlgCat
