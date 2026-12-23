/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cone.Basic
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import TauCeti.CategoryTheory.Monoidal.Cartesian.SMulVAddDistrib
import scripts.DocRoles

set_option doc.verso true

/-!
# Actions of vector bundles on cones

Let $`X` be a scheme. A cone $`C = \operatorname{Spec}_X(\bigoplus_n A_n)` over $`X` carries the
contraction action of the multiplicative monoid of the affine line $`\mathbb{A}^1_X`
({name}`TauCeti.AlgebraicGeometry.gradedRelativeSpecSMul`), and so does the linear scheme
$`E = \mathbb{V}(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` of a quasicoherent sheaf $`F`,
which is moreover a commutative group scheme over $`X`; when $`F` is finite locally free, $`E` is
the vector bundle with sheaf of sections $`F\lor`. Following Behrend and Fantechi, an *action of
$`E` on the cone $`C`* is an action $`E \times_X C \longrightarrow C` of the group scheme $`E` which
is a morphism of cones, that is, which commutes with the contractions:
$`c \cdot (e + x) = c \cdot e + c \cdot x`. In the language of
{name}`TauCeti.CategoryTheory.SMulVAddDistribClass`, it is an action of the additive monoid object
$`E` of $`\operatorname{Over}(X)` on $`C` that distributes over the actions of $`\mathbb{A}^1_X`.
Cones with such an action are the local building blocks $`[C/E]` of the cone stacks of
Behrend–Fantechi, such as the intrinsic normal cone.

The basic examples, translation of $`\mathbb{V}(F)` on itself and, more generally, translation of
$`\mathbb{V}(F)` on $`\mathbb{V}(G)` through the linear map induced by $`G \longrightarrow F`, are
actions by morphisms of cones
({name}`TauCeti.AlgebraicGeometry.smulVAddDistribClass_relativeSpecSymmetricAlgebra` and
{name}`TauCeti.AlgebraicGeometry.smulVAddDistribClass_relativeSpecSymmetricAlgebra_map`, in
{module}`TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module`).

This file supplies the constructions:
* a closed subcone
  $`\operatorname{Spec}_X(\bigoplus_n B_n) \longrightarrow \operatorname{Spec}_X(\bigoplus_n A_n)`
  that is invariant under an action by a morphism of cones inherits such an action
  ({forward}`TauCeti.AlgebraicGeometry.smulVAddDistribClass_ofMono_relativeSpec_map`). In particular
  a cone $`C` that is invariant under the translation of $`\mathbb{V}(F)` on its abelian hull
  $`\mathbb{V}(A_1)` through a linear map $`\mathbb{V}(F) \longrightarrow \mathbb{V}(A_1)` inherits
  an action of $`\mathbb{V}(F)`
  ({forward (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.IsConeAlgebra.smulVAddDistribClass_ofMono)}`GradedQuasicoherentAlgebra.IsConeAlgebra.smulVAddDistribClass_ofMono`);
* for an action by a morphism of cones, the orbit morphism $`E \longrightarrow C`,
  $`e \mapsto e + 0` of the vertex $`0` of $`C` is a morphism of cones
  ({forward}`TauCeti.AlgebraicGeometry.isModHom_vadd_gradedRelativeSpecVertex`).

## References

* K. Behrend and B. Fantechi, _The intrinsic normal cone_, Invent. Math. 128 (1997), §1.
* W. Fulton, _Intersection Theory_, 2nd ed., Appendix B.5 (cones).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

open scoped MonObj AddMonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry GradedQuasicoherentAlgebra TauCeti.CategoryTheory

universe u

noncomputable section

variable {X : Scheme.{u}}

section Subcone

variable {A B : GradedQuasicoherentAlgebra X}
  {E : Over X} [AddMonObj E] [ModObj (𝔸(PUnit.{u + 1}; X).asOver X) E]
  [AddModObj E ((MorphismProperty.Over.forget _ _ X).obj
    ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))]

/-- *Invariant closed subcones.* Let {lean}`E` act on $`\operatorname{Spec}_X(\bigoplus_n A_n)` by a
morphism of cones, and let $`g : A \longrightarrow B` be a graded quotient, an epimorphism in every
positive degree with $`\mathcal{O}_X \longrightarrow B_0` an epimorphism, so that
$`\operatorname{Spec}_X(\bigoplus_n B_n)` is a closed subcone. If the subcone is invariant under
{lean}`E`, that is, the action restricts to a morphism
$`v : E \times_X \operatorname{Spec}_X(\bigoplus_n B_n) \longrightarrow \operatorname{Spec}_X(\bigoplus_n B_n)`,
then the induced action of {lean}`E` on the subcone
({name}`TauCeti.CategoryTheory.AddModObj.ofMono`) is again a morphism of cones. -/
theorem smulVAddDistribClass_ofMono_relativeSpec_map
    [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) E
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))]
    (g : A ⟶ B) [Epi B.obj.toMon.one] (hg : ∀ n, 0 < n → Epi (g.hom.hom.hom n))
    (v : E ⊗ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj B))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj B))))
    (hv : v ≫ (MorphismProperty.Over.forget _ _ X).map
        ((relativeSpec X).map (toQuasicoherentAlgebra.map g).op) =
      E ◁ (MorphismProperty.Over.forget _ _ X).map
        ((relativeSpec X).map (toQuasicoherentAlgebra.map g).op) ≫ AddModObj.vadd (M := E)) :
    letI := mono_relativeSpec_map_toQuasicoherentAlgebra_map g hg
    letI := AddModObj.ofMono (C := Over X) (D := Over X) _ v hv
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) E
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj B)))) :=
  letI := mono_relativeSpec_map_toQuasicoherentAlgebra_map g hg
  letI := AddModObj.ofMono (C := Over X) (D := Over X) _ v hv
  have := AddModObj.isAddModHom_ofMono (C := Over X) (D := Over X) _ v hv
  SMulVAddDistribClass.of_mono ((MorphismProperty.Over.forget _ _ X).map
    ((relativeSpec X).map (toQuasicoherentAlgebra.map g).op))

/-- *Cones invariant under translation in their abelian hull.* Let
$`C = \operatorname{Spec}_X(\bigoplus_n A_n)` be a cone, a closed subcone of its abelian hull
$`\mathbb{V}(A_1)`, and let $`a : A_1 \longrightarrow F` be a map of quasicoherent sheaves, so that
$`\mathbb{V}(F)` acts on $`\mathbb{V}(A_1)` by translation through
$`\mathbb{V}(a) : \mathbb{V}(F) \longrightarrow \mathbb{V}(A_1)`. If $`C` is invariant under this
action, that is, $`(e, x) \mapsto \mathbb{V}(a)(e) + x` restricts to a morphism
$`v : \mathbb{V}(F) \times_X C \longrightarrow C`, then the induced action of $`\mathbb{V}(F)` on
$`C` is a morphism of cones. -/
theorem GradedQuasicoherentAlgebra.IsConeAlgebra.smulVAddDistribClass_ofMono (hA : A.IsConeAlgebra)
    {F : QuasicoherentSheaf X} (a : degreeOne.obj A ⟶ F)
    (v : (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))) ⊗
        (MorphismProperty.Over.forget _ _ X).obj
          ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))
    (hv : v ≫ (MorphismProperty.Over.forget _ _ X).map ((relativeSpec X).map
        (toQuasicoherentAlgebra.map (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A)))).op) =
      _ ◁ (MorphismProperty.Over.forget _ _ X).map ((relativeSpec X).map
        (toQuasicoherentAlgebra.map (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A)))).op) ≫
        (MorphismProperty.Over.forget _ _ X).map
          ((relativeSpec X).map ((symmetricAlgebra X).map a).op) ▷ _ ≫ AddMonObj.add) :
    -- the abelian hull `𝕍(A₁)` is written `Spec_X (⨁ₙ Symⁿ A₁)`, the relative spectrum of the
    -- graded algebra `Sym A₁`, which is the codomain of the closed embedding of `C`; it is
    -- `𝕍(A₁)` because `symmetricAlgebra` is the abbreviation
    -- `gradedSymmetricAlgebra ⋙ toQuasicoherentAlgebra`
    letI : AddModObj ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (degreeOne.obj A)))))
        ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
          (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A)))))) :=
      AddModObj.regular _
    letI := AddMod.scalarRestriction ((MorphismProperty.Over.forget _ _ X).map
      ((relativeSpec X).map ((symmetricAlgebra X).map a).op))
      ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
        (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A))))))
    letI := hA.isIso_one
    letI := mono_relativeSpec_map_toQuasicoherentAlgebra_map
      (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A)))
      fun n _ ↦ hA.epi_gradedSymmetricAlgebraLift n
    letI := AddModObj.ofMono (C := Over X) (D := Over X) _ v hv
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X)
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A)))) :=
  letI : AddModObj ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj (degreeOne.obj A)))))
      ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
        (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A)))))) :=
    AddModObj.regular _
  letI := AddMod.scalarRestriction ((MorphismProperty.Over.forget _ _ X).map
    ((relativeSpec X).map ((symmetricAlgebra X).map a).op))
    ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
      (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A))))))
  letI := hA.isIso_one
  have : SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X)
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))
      ((MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj
        (op (toQuasicoherentAlgebra.obj ((gradedSymmetricAlgebra X).obj (degreeOne.obj A)))))) :=
    smulVAddDistribClass_relativeSpecSymmetricAlgebra_map a
  smulVAddDistribClass_ofMono_relativeSpec_map
    (gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A)))
    (fun n _ ↦ hA.epi_gradedSymmetricAlgebraLift n) v hv

end Subcone

section Vertex

variable (A : GradedQuasicoherentAlgebra X) [IsIso A.obj.toMon.one] {E : Over X} [AddMonObj E]
  [ModObj (𝔸(PUnit.{u + 1}; X).asOver X) E]
  [AddModObj E ((MorphismProperty.Over.forget _ _ X).obj
    ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))]
  [SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X) E
    ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))))]

/-- *The orbit of the vertex.* If {lean}`E` acts on $`C = \operatorname{Spec}_X(\bigoplus_n A_n)` by
a morphism of cones, the orbit morphism $`E \longrightarrow C`, $`e \mapsto e + 0`, of the vertex
$`0` of $`C` commutes with the contractions, so it is a morphism of cones. -/
instance isModHom_vadd_gradedRelativeSpecVertex :
    IsModHom (𝔸(PUnit.{u + 1}; X).asOver X)
      (𝟙 E +ᵥ (toUnit E ≫ gradedRelativeSpecVertex A)) :=
  SMulVAddDistribClass.isModHom_vadd _ fun _ c ↦ by
    rw [Hom.smul_def, smul_gradedRelativeSpec,
      lift_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecSMul]

end Vertex

end

end TauCeti.AlgebraicGeometry
