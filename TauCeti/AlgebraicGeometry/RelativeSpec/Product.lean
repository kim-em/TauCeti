/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.RelativeSpec.Equivalence
public import TauCeti.CategoryTheory.Monoidal.CommMon
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative spectra of tensor products

For quasi-coherent commutative algebras $`A` and $`B` on a scheme $`X`, the tensor product
$`A \otimes B` is again quasi-coherent, and it is the coproduct of $`A` and $`B` among
quasi-coherent algebras. Since relative Spec is an anti-equivalence onto affine schemes over $`X`,
it turns this coproduct into a product of affine $`X`-schemes, which is the fibre product over $`X`:

$`\operatorname{Spec}_X(A \otimes B) \cong \operatorname{Spec}_X A \times_X \operatorname{Spec}_X B`,

with projections the relative spectra of the inclusions
$`A \longrightarrow A \otimes B \longleftarrow B`. This identification is how fibrewise operations
on affine schemes over $`X`, such as the addition map of a linear scheme
$`\operatorname{Spec}_X A \times_X \operatorname{Spec}_X A \longrightarrow \operatorname{Spec}_X A`,
are encoded by comultiplications $`A \longrightarrow A \otimes A`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.QuasicoherentAlgebra.binaryCofanIsColimit`: the tensor product
  of quasi-coherent algebras is their coproduct;
* {forward}`TauCeti.AlgebraicGeometry.relativeSpecBinaryFanIsLimit`: the relative spectrum of a
  tensor product is the product of the relative spectra in affine schemes over $`X`;
* {forward}`CategoryTheory.CommMon.isPullback_relativeSpecMap_inl_inr`: the relative spectrum of
  $`A \otimes B` is the fibre product of the relative spectra of $`A` and $`B` over $`X`.

## References

* The Stacks Project, Tag 01LQ (relative spectrum as a functor).
* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique II_, §1.5.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

namespace QuasicoherentAlgebra

/-- The tensor product of two quasi-coherent commutative algebras. -/
abbrev tensorObj (A B : QuasicoherentAlgebra X) : QuasicoherentAlgebra X :=
  ⟨CommMon.tensorObj A.obj B.obj, inferInstanceAs ((A.obj.X ⊗ B.obj.X).IsQuasicoherent)⟩

/-- The binary cofan $`A \longrightarrow A \otimes B \longleftarrow B` of quasi-coherent algebras.
-/
abbrev binaryCofan (A B : QuasicoherentAlgebra X) : BinaryCofan A B :=
  BinaryCofan.mk (P := tensorObj A B) (ObjectProperty.homMk (CommMon.inl A.obj B.obj))
    (ObjectProperty.homMk (CommMon.inr A.obj B.obj))

/-- The tensor product of quasi-coherent algebras is their coproduct. -/
def binaryCofanIsColimit (A B : QuasicoherentAlgebra X) : IsColimit (binaryCofan A B) :=
  isColimitOfReflectsOfMapIsColimit (ObjectProperty.ι _) _ _
    (CommMon.binaryCofanIsColimit A.obj B.obj)

instance : HasBinaryCoproducts (QuasicoherentAlgebra X) :=
  @hasBinaryCoproducts_of_hasColimit_pair _ _ fun {A B} ↦
    ⟨⟨⟨_, binaryCofanIsColimit A B⟩⟩⟩

end QuasicoherentAlgebra

/-- The relative spectrum of a tensor product $`A \otimes B` of quasi-coherent algebras, with the
relative spectra of the two inclusions, is the product of $`\operatorname{Spec}_X A` and
$`\operatorname{Spec}_X B` in affine schemes over {lean}`X`. -/
def relativeSpecBinaryFanIsLimit (A B : QuasicoherentAlgebra X) :
    IsLimit (BinaryFan.mk ((relativeSpec X).map (QuasicoherentAlgebra.binaryCofan A B).inl.op)
      ((relativeSpec X).map (QuasicoherentAlgebra.binaryCofan A B).inr.op)) :=
  mapIsLimitOfPreservesOfIsLimit (relativeSpec X) _ _
    (BinaryCofan.IsColimit.op (QuasicoherentAlgebra.binaryCofanIsColimit A B))

/-- The relative spectrum of the tensor product $`A \otimes B` of quasi-coherent algebras is the
fibre product $`\operatorname{Spec}_X A \times_X \operatorname{Spec}_X B`, with projections the
relative spectra of the inclusions $`A \longrightarrow A \otimes B \longleftarrow B`. -/
theorem _root_.CategoryTheory.CommMon.isPullback_relativeSpecMap_inl_inr
    (A B : CommMon X.Modules) [A.X.IsQuasicoherent] [B.X.IsQuasicoherent] :
    IsPullback (CommMon.relativeSpecMap (CommMon.inl A B))
      (CommMon.relativeSpecMap (CommMon.inr A B)) A.relativeSpecToBase B.relativeSpecToBase :=
  have : PreservesFiniteLimits (MorphismProperty.Over.forget @IsAffineHom ⊤ X) := by
    -- Mathlib's instance for `MorphismProperty.Over.forget` does not unify with this goal at
    -- instance transparency, so it is applied directly.
    apply MorphismProperty.Over.instPreservesFiniteLimitsTopOverForget
  Over.isPullback_of_binaryFan_isLimit _
    (mapIsLimitOfPreservesOfIsLimit (MorphismProperty.Over.forget _ _ X) _ _
      (relativeSpecBinaryFanIsLimit ⟨A, inferInstance⟩ ⟨B, inferInstance⟩))

end

end TauCeti.AlgebraicGeometry
