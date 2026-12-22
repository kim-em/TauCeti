/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.CategoryTheory.Monoidal.Epi
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products of presentations of sheaves of modules

Let $`R` be a sheaf of commutative rings on a small site. If $`M` is the cokernel of
$`f : \operatorname{free}(\iota) \longrightarrow \operatorname{free}(\sigma)` and $`N` is the
cokernel of $`g : \operatorname{free}(\kappa) \longrightarrow \operatorname{free}(\tau)`, then
$`M \otimes N` is the cokernel of the morphism

$`(\operatorname{free}(\iota) \otimes \operatorname{free}(\tau)) \amalg (\operatorname{free}(\sigma) \otimes \operatorname{free}(\kappa)) \longrightarrow \operatorname{free}(\sigma) \otimes \operatorname{free}(\tau)`

given by $`f \triangleright \operatorname{free}(\tau)` and
$`\operatorname{free}(\sigma) \triangleleft g`, and the tensor product of two free sheaves of
modules is free on the product of the index types. Hence a presentation of $`M` and a presentation
of $`N` give a presentation of $`M \otimes N`, with generators indexed by $`\sigma \times \tau` and
relations indexed by $`\iota \times \tau \oplus \sigma \times \kappa`. This is the local input for
the tensor product of quasi-coherent sheaves.

The right exactness of the tensor product comes from its closed structure, and the cokernel
computation is Mathlib's {name}`CategoryTheory.Limits.CokernelCofork.isColimitTensor`. The
generator-and-relation construction is the sheaf-level analogue of Mathlib's
{name (scope := "Mathlib.Algebra.Module.Presentation.Tensor")}`Module.Presentation.tensor` in
{module -checked}`Mathlib.Algebra.Module.Presentation.Tensor`, by Joël Riou.

## Main declarations

* {forward}`TauCeti.SheafOfModules.freeTensorFreeIso`:
  $`\operatorname{free}(I) \otimes \operatorname{free}(I') \cong \operatorname{free}(I \times I')`;
* {forward}`SheafOfModules.GeneratingSections.tensor`: generating sections of a tensor product,
  indexed by pairs of generating sections; they are finite when both factors are, and their
  generating morphism is an isomorphism when both generating morphisms are
  ({forward}`SheafOfModules.GeneratingSections.isIso_tensor_π`);
* {forward}`SheafOfModules.Presentation.tensor`: the presentation of $`M \otimes N` built from
  presentations of $`M` and $`N`, with generating sections
  {forward}`SheafOfModules.GeneratingSections.tensor` of the generators of $`P` and the generators
  of $`Q` ({forward}`SheafOfModules.Presentation.tensor_generators`); it is finite when both
  presentations are finite.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti

universe u

noncomputable section

namespace SheafOfModules

open _root_.SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {R : Sheaf J CommRingCat.{u}}

/-- The tensor product of the free sheaves of modules on {lean}`I` and on {lean}`I'` is the free
sheaf of modules on $`I \times I'`. The generator indexed by $`(i, i')` corresponds to the tensor
product of the generators indexed by $`i` and $`i'` ({forward}`ιFree_freeTensorFreeIso_inv`). -/
def freeTensorFreeIso (I I' : Type u) :
    free (R := ringCatSheaf R) I ⊗ free I' ≅ free (I × I') :=
  (isColimitFreeCofan (R := ringCatSheaf R) (I × I')).coconePointsIsoOfNatIso
    (Cofan.IsColimit.prod
      (fun _ ↦ Cofan.mk (unit _ ⊗ free I') fun j ↦ unit _ ◁ ιFree j)
      (fun _ ↦ isColimitCofanMkObjOfIsColimit (tensorLeft (unit _)) _ _
        (isColimitFreeCofan (R := ringCatSheaf R) I'))
      (Cofan.mk (free I ⊗ free I') fun i ↦ ιFree i ▷ free I')
      (isColimitCofanMkObjOfIsColimit (tensorRight (free I')) _ _
        (isColimitFreeCofan (R := ringCatSheaf R) I)))
    (Discrete.natIso fun _ ↦ (λ_ (unit (ringCatSheaf R))).symm)
  |>.symm

/-- Under {name}`freeTensorFreeIso`, the generator indexed by $`(i, i')` is the tensor product of
the generators indexed by {lean}`i` and {lean}`i'`. -/
@[reassoc (attr := simp)]
theorem ιFree_freeTensorFreeIso_inv {I I' : Type u} (i : I) (i' : I') :
    ιFree (i, i') ≫ (freeTensorFreeIso (R := R) I I').inv =
      (λ_ (unit (ringCatSheaf R))).inv ≫ (ιFree i ⊗ₘ ιFree i') := by
  rw [tensorHom_def', freeTensorFreeIso, Iso.symm_inv]
  exact IsColimit.comp_coconePointsIsoOfNatIso_hom _ _ _ (Discrete.mk (i, i'))

variable {M N : SheafOfModules.{u} (ringCatSheaf R)}

/-- Generating sections of two sheaves of modules give generating sections of their tensor
product, indexed by pairs of generators. -/
-- Expose the index type so the generating morphism has source `free (G.I × H.I)`.
@[expose, simps I]
def _root_.SheafOfModules.GeneratingSections.tensor (G : M.GeneratingSections)
    (H : N.GeneratingSections) : (M ⊗ N).GeneratingSections where
  I := G.I × H.I
  s := (M ⊗ N).freeHomEquiv ((freeTensorFreeIso (R := R) G.I H.I).inv ≫ (G.π ⊗ₘ H.π))
  epi := by
    rw [Equiv.symm_apply_apply]
    infer_instance

/-- The generating morphism of the tensor product is the tensor product of the generating
morphisms, read through {name}`freeTensorFreeIso`. -/
@[simp]
theorem _root_.SheafOfModules.GeneratingSections.tensor_π (G : M.GeneratingSections)
    (H : N.GeneratingSections) :
    (G.tensor H).π = (freeTensorFreeIso (R := R) G.I H.I).inv ≫ (G.π ⊗ₘ H.π) :=
  (M ⊗ N).freeHomEquiv.symm_apply_apply _

/-- The tensor product of finite generating sections is finite. -/
instance _root_.SheafOfModules.GeneratingSections.isFiniteType_tensor (G : M.GeneratingSections)
    (H : N.GeneratingSections) [G.IsFiniteType] [H.IsFiniteType] : (G.tensor H).IsFiniteType where
  finite := inferInstanceAs (Finite (G.I × H.I))

/-- If the generating morphisms of {lean}`G` and {lean}`H` are isomorphisms, that is, {lean}`G` and
{lean}`H` exhibit {lean}`M` and {lean}`N` as free, then so is the generating morphism of
{lean}`G.tensor H`. -/
instance _root_.SheafOfModules.GeneratingSections.isIso_tensor_π (G : M.GeneratingSections)
    (H : N.GeneratingSections) [IsIso G.π] [IsIso H.π] : IsIso (G.tensor H).π := by
  rw [GeneratingSections.tensor_π]
  exact IsIso.comp_isIso' (Iso.isIso_inv _) inferInstance

/-- The tensor product of presentations of {lean}`M` and {lean}`N` is a presentation of
$`M \otimes N`. Its generators are indexed by pairs of generators, and its relations by a relation
of {lean}`M` paired with a generator of {lean}`N`, or a generator of {lean}`M` paired with a
relation of {lean}`N`. -/
@[expose, simps! relations_I relations_s]
def _root_.SheafOfModules.Presentation.tensor (P : M.Presentation) (Q : N.Presentation) :
    (M ⊗ N).Presentation :=
  presentationOfIsCokernelFree
    (ι := P.relations.I × Q.generators.I ⊕ P.generators.I × Q.relations.I)
    (σ := P.generators.I × Q.generators.I)
    ((freeSumIso _ _).inv ≫ coprod.map (freeTensorFreeIso _ _).inv (freeTensorFreeIso _ _).inv ≫
      coprod.desc
        (((freeHomEquiv _).symm P.relations.s ≫ kernel.ι _) ▷ free Q.generators.I)
        (free P.generators.I ◁ ((freeHomEquiv _).symm Q.relations.s ≫ kernel.ι _)) ≫
      (freeTensorFreeIso _ _).hom)
    ((freeTensorFreeIso _ _).inv ≫ (P.generators.π ⊗ₘ Q.generators.π))
    (by
      have h := ((CokernelCofork.ofπ (f := (freeHomEquiv _).symm P.relations.s ≫ kernel.ι _)
        P.generators.π (by simp)).tensor
        (CokernelCofork.ofπ (f := (freeHomEquiv _).symm Q.relations.s ≫ kernel.ι _)
          Q.generators.π (by simp))).condition
      simp only [CokernelCofork.π_ofπ] at h
      simp only [Category.assoc, Iso.hom_inv_id_assoc, h, comp_zero]) <|
  IsCokernel.ofIso _ (CokernelCofork.isColimitTensor P.isColimit Q.isColimit) _
    (coprod.mapIso (freeTensorFreeIso _ _) (freeTensorFreeIso _ _) ≪≫ freeSumIso _ _)
    (freeTensorFreeIso _ _) (Iso.refl _) (by simp) (by simp)

/-- The generating sections of the tensor presentation are the tensor product of the generating
sections. -/
@[simp]
theorem _root_.SheafOfModules.Presentation.tensor_generators (P : M.Presentation)
    (Q : N.Presentation) : (P.tensor Q).generators = P.generators.tensor Q.generators :=
  rfl

/-- The tensor product of two finite presentations is finite. -/
instance _root_.SheafOfModules.Presentation.isFinite_tensor (P : M.Presentation)
    (Q : N.Presentation) [P.IsFinite] [Q.IsFinite] :
    (P.tensor Q).IsFinite where
  isFiniteType_generators := inferInstanceAs (P.generators.tensor Q.generators).IsFiniteType
  isFiniteType_relations := ⟨by simp only [Presentation.tensor_relations_I]; infer_instance⟩

end SheafOfModules

end

end TauCeti
