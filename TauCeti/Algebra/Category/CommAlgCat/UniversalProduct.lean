/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.VanKampen
public import TauCeti.Algebra.Category.CommAlgCat.ConnectedColimits
import TauCeti.Algebra.Category.Ring.Pushout

/-!
# Finite products of algebras are universal coproducts of affine test objects

In the affine site `(CommAlgCat k)ᵒᵖ`, the coproduct of finitely many objects `op Bᵢ` is
`op (∏ Bᵢ)`. This coproduct is universal (stable under pullback): pulling it back along
`op C ⟶ op (∏ Bᵢ)`, that is pushing out the product decomposition of `∏ Bᵢ` along an algebra map
`∏ Bᵢ → C`, gives a product decomposition `C ≅ ∏ (C ⊗_{∏ Bᵢ} Bᵢ)`
(`CommRingCat.bijective_pi_of_isPushout`).

## Main declarations

* `TauCeti.CommAlgCat.isColimitOfBijective`: a cocone in `(CommAlgCat k)ᵒᵖ` over a discrete
  diagram is a colimit as soon as its point maps bijectively onto the product of the components.
* `TauCeti.CommAlgCat.piCofan`, `TauCeti.CommAlgCat.piCofanIsColimit`: the product `∏ Bᵢ` as a
  coproduct in `(CommAlgCat k)ᵒᵖ`.
* `TauCeti.CommAlgCat.isUniversalColimit_piCofan`: for finitely many factors it is universal.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable {k : Type u} [CommRing k]

/-- The algebra map from the point of a cocone over a discrete diagram in `(CommAlgCat k)ᵒᵖ` to
the product of the components. -/
noncomputable abbrev coconePiAlgHom {ι : Type} {F : Discrete ι ⥤ (CommAlgCat.{u} k)ᵒᵖ}
    (c : Cocone F) : c.pt.unop →ₐ[k] ∀ j, (F.obj ⟨j⟩).unop :=
  AlgHom.pi fun j ↦ (c.ι.app ⟨j⟩).unop.hom

/-- A cocone in `(CommAlgCat k)ᵒᵖ` over a discrete diagram is a colimit if its point maps
bijectively onto the product of the components. -/
noncomputable def isColimitOfBijective {ι : Type} {F : Discrete ι ⥤ (CommAlgCat.{u} k)ᵒᵖ}
    (c : Cocone F) (h : Function.Bijective (coconePiAlgHom c)) : IsColimit c :=
  let e := AlgEquiv.ofBijective (coconePiAlgHom c) h
  { desc s := (ofHom (e.symm.toAlgHom.comp (coconePiAlgHom s))).op
    fac s j := by
      obtain ⟨j⟩ := j
      apply Quiver.Hom.unop_inj
      ext x
      -- The `j`-th component of `e (e.symm y)` is `y j`.
      exact congrFun (e.apply_symm_apply (coconePiAlgHom s x)) j
    uniq s m hm := by
      apply Quiver.Hom.unop_inj
      ext x
      apply e.injective
      change coconePiAlgHom c (m.unop.hom x) = e (e.symm (coconePiAlgHom s x))
      rw [e.apply_symm_apply]
      funext j
      have := congrArg (fun φ ↦ φ.unop.hom x) (hm ⟨j⟩)
      simp only [unop_comp, _root_.CommAlgCat.hom_comp, AlgHom.comp_apply] at this
      exact this }

variable {ι : Type} (B : ι → CommAlgCat.{u} k)

/-- The product `∏ Bᵢ` of commutative algebras, as a cofan in `(CommAlgCat k)ᵒᵖ`. -/
@[expose] noncomputable def piCofan : Cofan fun i ↦ op (B i) :=
  Cofan.mk (op (of k (∀ i, B i))) fun i ↦ (ofHom (Pi.evalAlgHom k (fun i ↦ B i) i)).op

/-- The product `∏ Bᵢ` is the coproduct of the `op Bᵢ` in `(CommAlgCat k)ᵒᵖ`. -/
noncomputable def piCofanIsColimit : IsColimit (piCofan B) :=
  isColimitOfBijective _ (by
    -- The components of the product cofan are the projections, so the map is the identity.
    have : (coconePiAlgHom (piCofan B) : (∀ i, B i) → ∀ i, B i) = id := rfl
    rw [this]
    exact Function.bijective_id)

/-- **Finite coproducts of affine test objects are universal.** Pulling the cofan
`op (∏ Bᵢ)` back along any `op C ⟶ op (∏ Bᵢ)` gives a coproduct cofan. -/
theorem isUniversalColimit_piCofan [_root_.Finite ι] : IsUniversalColimit (piCofan B) := by
  intro F' c' α f _ _ H
  refine ⟨isColimitOfBijective c' ?_⟩
  let π (j : ι) : CommRingCat.of (∀ i, B i) ⟶ CommRingCat.of (B j) :=
    CommRingCat.ofHom ((piCofan B).ι.app ⟨j⟩).unop.hom.toRingHom
  let inl (j : ι) : CommRingCat.of (B j) ⟶ CommRingCat.of (F'.obj ⟨j⟩).unop :=
    CommRingCat.ofHom (α.app ⟨j⟩).unop.hom.toRingHom
  let inr (j : ι) : CommRingCat.of c'.pt.unop ⟶ CommRingCat.of (F'.obj ⟨j⟩).unop :=
    CommRingCat.ofHom (c'.ι.app ⟨j⟩).unop.hom.toRingHom
  have hpo (j : ι) : IsPushout (π j) (CommRingCat.ofHom f.unop.hom.toRingHom) (inl j) (inr j) :=
    (isPushout_of_isPullback (H ⟨j⟩)).flip
  -- The components of the product cofan are the projections, so the first map is the identity.
  exact CommRingCat.bijective_pi_of_isPushout (π := π) Function.bijective_id hpo

end TauCeti.CommAlgCat
