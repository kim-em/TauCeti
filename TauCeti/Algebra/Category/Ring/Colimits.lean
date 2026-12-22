/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Filtered
public import TauCeti.Algebra.Category.Ring.Coequalizer

import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import scripts.DocRoles

set_option doc.verso true

/-!
# Colimits of commutative semirings

This file shows that {name}`CommSemiRingCat` has all small colimits, following the computation of
colimits of commutative semirings by tensor products, quotients by congruences and filtered
colimits on underlying sets (Borger–Jun, _Facets of module theory over semirings_, §2).

* {forward}`CommSemiRingCat.pushoutCocone`, {forward}`CommSemiRingCat.pushoutCoconeIsColimit`: for
  algebras $`A` and $`B` over a commutative semiring $`R`, the tensor product $`A \otimes_{R} B`
  with its two inclusions is a pushout. These generalise {name}`CommRingCat.pushoutCocone` and
  {name}`CommRingCat.pushoutCoconeIsColimit` to semirings and follow their construction.
* {forward}`CommSemiRingCat.coproductCocone`, {forward}`CommSemiRingCat.coproductCoconeIsColimit`:
  the binary coproduct is the tensor product over $`\mathbb{N}`, as
  {name}`CommRingCat.coproductCocone` is over $`\mathbb{Z}`.
* {forward}`CommSemiRingCat.isInitial`: {lean}`ULift ℕ` is initial;
  {forward}`CommSemiRingCat.natIsInitial` is the unlifted form in the lowest universe.
* {forward}`CommSemiRingCat.hasColimits`: combining the above with the coequalizers of
  {name}`CommSemiRingCat.hasCoequalizers`, finite coproducts become arbitrary coproducts as filtered
  colimits of finite ones, and every small diagram has a colimit.
* {forward}`CommRingCat.forget₂CommSemiRing_preservesPushouts` and
  {forward}`CommRingCat.forget₂CommSemiRing_preservesFilteredColimits`: the forgetful functor from
  commutative rings preserves pushouts and filtered colimits. It does not preserve the initial
  object, since $`\mathbb{Z}` is initial among rings and $`\mathbb{N}` among semirings.
-/

public section

open CategoryTheory Limits TensorProduct

universe u

namespace CommSemiRingCat

section Pushout

variable (R A B : Type u) [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B]

/-- The tensor product $`A \otimes_{R} B` with its two inclusions, as a cocone over the span
$`A \leftarrow R \to B` of algebra maps in {name}`CommSemiRingCat`. -/
@[expose] def pushoutCocone : PushoutCocone (ofHom (algebraMap R A)) (ofHom (algebraMap R B)) :=
  PushoutCocone.mk (W := of (A ⊗[R] B))
    (ofHom Algebra.TensorProduct.includeLeftRingHom)
    (ofHom Algebra.TensorProduct.includeRight.toRingHom) <| by
      ext r
      exact (Algebra.TensorProduct.includeLeft.commutes (R := R) r).trans
        (Algebra.TensorProduct.includeRight.commutes (R := R) r).symm

@[simp]
theorem pushoutCocone_pt : (pushoutCocone R A B).pt = of (A ⊗[R] B) := rfl

@[simp]
theorem pushoutCocone_inl :
    (pushoutCocone R A B).inl = ofHom (Algebra.TensorProduct.includeLeftRingHom (A := A)) :=
  rfl

@[simp]
theorem pushoutCocone_inr :
    (pushoutCocone R A B).inr = ofHom (Algebra.TensorProduct.includeRight.toRingHom (A := B)) :=
  rfl

variable {R A B}

/-- The universal map {lean}`fun (a : A) (b : B) => s.inl a * s.inr b` (sending $`a \otimes b` to
the product) out of $`A \otimes_{R} B` towards a pushout cocone {lean}`s`, computed by
{name}`Algebra.TensorProduct.productMap` for the {lean}`R`-algebra structure on {lean}`s.pt` given
by {lean}`s.inl` after {lean}`algebraMap R A`. -/
private def pushoutCoconeDesc
    (s : PushoutCocone (ofHom (algebraMap R A)) (ofHom (algebraMap R B))) :
    of (A ⊗[R] B) ⟶ s.pt :=
  letI := (s.inl.hom.comp (algebraMap R A)).toAlgebra
  ofHom (Algebra.TensorProduct.productMap
    ({ s.inl.hom with commutes' := fun _ ↦ rfl } : A →ₐ[R] s.pt)
    ({ s.inr.hom with
      commutes' := fun r ↦ (ConcreteCategory.congr_hom s.condition r).symm } : B →ₐ[R] s.pt)
    ).toRingHom

private theorem pushoutCoconeDesc_tmul
    (s : PushoutCocone (ofHom (algebraMap R A)) (ofHom (algebraMap R B))) (a : A) (b : B) :
    (pushoutCoconeDesc s).hom (a ⊗ₜ b) = s.inl.hom a * s.inr.hom b :=
  letI := (s.inl.hom.comp (algebraMap R A)).toAlgebra
  Algebra.TensorProduct.productMap_apply_tmul _ _ a b

variable (R A B)

/-- The tensor product $`A \otimes_{R} B` is the pushout of $`A \leftarrow R \to B` in
{name}`CommSemiRingCat`. -/
def pushoutCoconeIsColimit : IsColimit (pushoutCocone R A B) :=
  have inl_desc (s : PushoutCocone (ofHom (algebraMap R A)) (ofHom (algebraMap R B))) :
      (pushoutCocone R A B).inl ≫ pushoutCoconeDesc s = s.inl := by
    ext a
    exact (pushoutCoconeDesc_tmul s a 1).trans (by rw [map_one, mul_one])
  have inr_desc (s : PushoutCocone (ofHom (algebraMap R A)) (ofHom (algebraMap R B))) :
      (pushoutCocone R A B).inr ≫ pushoutCoconeDesc s = s.inr := by
    ext b
    exact (pushoutCoconeDesc_tmul s 1 b).trans (by rw [map_one, one_mul])
  PushoutCocone.IsColimit.mk _ pushoutCoconeDesc inl_desc inr_desc fun s m h₁ h₂ ↦ by
    ext1
    apply Algebra.TensorProduct.ringHom_ext
    · exact congr(Hom.hom $(h₁.trans (inl_desc s).symm))
    · exact congr(Hom.hom $(h₂.trans (inr_desc s).symm))

/-- The universal map out of the tensor product pushout sends $`a \otimes b` to
{lean}`s.inl a * s.inr b`. -/
@[simp]
theorem pushoutCoconeIsColimit_desc_tmul
    (s : PushoutCocone (ofHom (algebraMap R A)) (ofHom (algebraMap R B))) (a : A) (b : B) :
    Hom.hom (R := of (A ⊗[R] B)) ((pushoutCoconeIsColimit R A B).desc s) (a ⊗ₜ b) =
      s.inl.hom a * s.inr.hom b :=
  pushoutCoconeDesc_tmul s a b

/-- The square of algebra maps through $`A \otimes_{R} B` is a pushout square in
{name}`CommSemiRingCat`. -/
theorem isPushout_tensorProduct :
    IsPushout (ofHom (algebraMap R A)) (ofHom (algebraMap R B))
      (ofHom (S := A ⊗[R] B) Algebra.TensorProduct.includeLeftRingHom)
      (ofHom (S := A ⊗[R] B) Algebra.TensorProduct.includeRight.toRingHom) :=
  IsPushout.of_isColimit (pushoutCoconeIsColimit R A B)

end Pushout

section BinaryCoproduct

variable (A B : CommSemiRingCat.{u})

/-- The tensor product $`A \otimes_{\mathbb{N}} B` with its two inclusions, as a binary cofan. -/
@[expose] def coproductCocone : BinaryCofan A B :=
  BinaryCofan.mk (P := of (A ⊗[ℕ] B))
    (ofHom (Algebra.TensorProduct.includeLeft (S := ℕ)).toRingHom)
    (ofHom (Algebra.TensorProduct.includeRight (R := ℕ)).toRingHom)

@[simp]
theorem coproductCocone_pt : (coproductCocone A B).pt = of (A ⊗[ℕ] B) := rfl

@[simp]
theorem coproductCocone_inl :
    (coproductCocone A B).inl = ofHom (Algebra.TensorProduct.includeLeft (S := ℕ)).toRingHom :=
  rfl

@[simp]
theorem coproductCocone_inr :
    (coproductCocone A B).inr = ofHom (Algebra.TensorProduct.includeRight (R := ℕ)).toRingHom :=
  rfl

/-- The tensor product $`A \otimes_{\mathbb{N}} B` is the binary coproduct of {lean}`A` and
{lean}`B` in {name}`CommSemiRingCat`. -/
def coproductCoconeIsColimit : IsColimit (coproductCocone A B) :=
  let desc {T : CommSemiRingCat.{u}} (f : A ⟶ T) (g : B ⟶ T) : (coproductCocone A B).pt ⟶ T :=
    ofHom (Algebra.TensorProduct.lift f.hom.toNatAlgHom g.hom.toNatAlgHom
      fun _ _ ↦ Commute.all _ _).toRingHom
  have inl_desc {T : CommSemiRingCat.{u}} (f : A ⟶ T) (g : B ⟶ T) :
      (coproductCocone A B).inl ≫ desc f g = f := by
    ext a
    simp [desc]
  have inr_desc {T : CommSemiRingCat.{u}} (f : A ⟶ T) (g : B ⟶ T) :
      (coproductCocone A B).inr ≫ desc f g = g := by
    ext b
    simp [desc]
  BinaryCofan.IsColimit.mk _ desc inl_desc inr_desc fun f g m h₁ h₂ ↦ by
    ext1
    apply Algebra.TensorProduct.ringHom_ext
    · exact congr(Hom.hom $(h₁.trans (inl_desc f g).symm))
    · exact congr(Hom.hom $(h₂.trans (inr_desc f g).symm))

/-- The universal map out of the tensor product coproduct sends $`a \otimes b` to
{lean}`s.inl a * s.inr b`. -/
@[simp]
theorem coproductCoconeIsColimit_desc_tmul (s : BinaryCofan A B) (a : A) (b : B) :
    Hom.hom (R := of (A ⊗[ℕ] B)) ((coproductCoconeIsColimit A B).desc s) (a ⊗ₜ b) =
      s.inl.hom a * s.inr.hom b :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) a b

end BinaryCoproduct

section Initial

/-- $`\mathbb{N}` is the initial object of {lean}`CommSemiRingCat.{0}`. -/
def natIsInitial : IsInitial (of ℕ) :=
  IsInitial.ofUnique (h := fun R ↦ ⟨⟨ofHom (Nat.castRingHom R)⟩,
    fun _ ↦ hom_ext (ext_nat _ _)⟩)

/-- {lean}`ULift.{u} ℕ` is the initial object of {lean}`CommSemiRingCat.{u}`. -/
def isInitial : IsInitial (of (ULift.{u} ℕ)) :=
  IsInitial.ofUnique (h := fun R ↦ ⟨⟨ofHom ((Nat.castRingHom R).comp ULift.ringEquiv.toRingHom)⟩,
    fun _ ↦ hom_ext <| (RingHom.cancel_right (f := (ULift.ringEquiv (R := ℕ)).symm.toRingHom)
      ULift.ringEquiv.symm.surjective).mp (ext_nat _ _)⟩)

end Initial

section Colimits

/-- {lean}`CommSemiRingCat.{u}` has all small colimits. Binary coproducts are tensor products over
$`\mathbb{N}` and the initial object is {lean}`ULift ℕ`, so with coequalizers there are finite
colimits; filtered colimits are computed on underlying sets
({name}`CommSemiRingCat.FilteredColimits.colimitCocone`), and arbitrary coproducts are filtered
colimits of finite ones. -/
instance hasColimits : HasColimits CommSemiRingCat.{u} :=
  have : HasBinaryCoproducts CommSemiRingCat.{u} :=
    let _ : ∀ {A B : CommSemiRingCat.{u}}, HasColimit (pair A B) :=
      fun {A B} ↦ ⟨⟨⟨_, coproductCoconeIsColimit A B⟩⟩⟩
    hasBinaryCoproducts_of_hasColimit_pair _
  have : HasInitial CommSemiRingCat.{u} := isInitial.hasInitial
  have : HasFiniteCoproducts CommSemiRingCat.{u} := hasFiniteCoproducts_of_has_binary_and_initial
  have : HasFiniteColimits CommSemiRingCat.{u} :=
    hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
  have : HasFilteredColimits CommSemiRingCat.{u} :=
    ⟨fun _ _ _ ↦ ⟨fun F ↦ ⟨⟨_, FilteredColimits.colimitCoconeIsColimit.{u, u} F⟩⟩⟩⟩
  has_colimits_of_finite_and_filtered

end Colimits

end CommSemiRingCat

namespace CommRingCat

/-- The forgetful functor from commutative rings to commutative semirings preserves pushouts:
both are computed by the tensor product. -/
instance forget₂CommSemiRing_preservesPushouts :
    PreservesColimitsOfShape WalkingSpan (forget₂ CommRingCat CommSemiRingCat.{u}) where
  preservesColimit {K} := by
    let := (K.map WalkingSpan.Hom.fst).hom.toAlgebra
    let := (K.map WalkingSpan.Hom.snd).hom.toAlgebra
    -- Both `pushoutCoconeIsColimit` lemmas are about the span of `ofHom (algebraMap _ _)`.
    -- With the `toAlgebra` instances above, `algebraMap _ _` unfolds to `(K.map _).hom`, and
    -- `ofHom f.hom = f` by structure eta, so that span is definitionally the span of `K.map _`.
    have : PreservesColimit (span (K.map WalkingSpan.Hom.fst) (K.map WalkingSpan.Hom.snd))
        (forget₂ CommRingCat CommSemiRingCat) :=
      preservesColimit_of_preserves_colimit_cocone (pushoutCoconeIsColimit _ _ _)
        ((isColimitMapCoconePushoutCoconeEquiv _ _).symm
          (CommSemiRingCat.pushoutCoconeIsColimit _ _ _))
    exact preservesColimit_of_iso_diagram _ (diagramIsoSpan K).symm

/-- The forgetful functor from commutative rings to commutative semirings preserves filtered
colimits: after forgetting commutativity, this is
{name}`RingCat.FilteredColimits.forget₂SemiRing_preservesFilteredColimits`. -/
instance forget₂CommSemiRing_preservesFilteredColimits :
    PreservesFilteredColimits (forget₂ CommRingCat CommSemiRingCat.{u}) where
  preserves_filtered_colimits J _ _ :=
    -- Both composites send a ring to its underlying semiring, so they agree definitionally.
    have : PreservesColimitsOfShape J
        (forget₂ CommRingCat CommSemiRingCat.{u} ⋙ forget₂ CommSemiRingCat SemiRingCat) :=
      preservesColimitsOfShape_of_natIso
        (Iso.refl (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat SemiRingCat))
    preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ CommSemiRingCat SemiRingCat)

end CommRingCat
