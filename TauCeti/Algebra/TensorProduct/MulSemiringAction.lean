/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
import scripts.DocRoles

set_option doc.verso true

/-!
# The factorwise action of a product of monoids on a tensor product

If a monoid $`G` acts on an $`R`-algebra $`A` and a monoid $`H` acts on an $`R`-algebra $`B`, both
by $`R`-algebra endomorphisms, then $`G \times H` acts on $`A \otimes_{R} B` factorwise, by
$`(g, h) \cdot (a \otimes b) = (g \cdot a) \otimes (h \cdot b)`. Geometrically, the product
$`\operatorname{Spec} A \times_{\operatorname{Spec} R} \operatorname{Spec} B` carries the product of
the two actions. This is the action under which the tensor product of a $`G`-torsor and an
$`H`-torsor is a $`(G \times H)`-torsor.

## Main definitions

* {forward}`Algebra.TensorProduct.prodMulSemiringAction`: the factorwise action of $`G \times H` on
  $`A \otimes_{R} B`, by $`R`-algebra endomorphisms.

## Implementation notes

The action is not a global instance: when $`G \times H` also acts on $`A`, Mathlib's action through
the left factor would make the action of $`G \times H` on $`A \otimes_{R} B` ambiguous. This follows
{name (scope := "TauCeti.Algebra.TensorProduct.BaseChange")}`Algebra.TensorProduct.rightMulSemiringAction`,
the action through the right factor alone.
-/

public section

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {R : Type*} [CommSemiring R] (A B G H : Type*) [Semiring A] [Algebra R A] [Semiring B]
  [Algebra R B] [Monoid G] [Monoid H] [MulSemiringAction G A] [SMulCommClass G R A]
  [MulSemiringAction H B] [SMulCommClass H R B]

/-- Monoids {lean}`G` acting on {lean}`A` and {lean}`H` acting on {lean}`B` by {lean}`R`-algebra
endomorphisms give an action of $`G \times H` on $`A \otimes_{R} B` by {lean}`R`-algebra
endomorphisms: $`(g, h) \cdot (a \otimes b) = (g \cdot a) \otimes (h \cdot b)`.

This is not a global instance: when $`G \times H` also acts on {lean}`A`, Mathlib's action through
the left factor would make the action of $`G \times H` on $`A \otimes_{R} B` ambiguous. -/
noncomputable abbrev prodMulSemiringAction : MulSemiringAction (G × H) (A ⊗[R] B) where
  smul k := Algebra.TensorProduct.map (MulSemiringAction.toAlgHom R A k.1)
    (MulSemiringAction.toAlgHom R B k.2)
  one_smul := DFunLike.congr_fun (f := Algebra.TensorProduct.map
    (MulSemiringAction.toAlgHom R A (1 : G)) (MulSemiringAction.toAlgHom R B (1 : H)))
    (g := AlgHom.id R _) (Algebra.TensorProduct.ext' fun _ _ ↦ by simp)
  mul_smul k l := DFunLike.congr_fun (f := Algebra.TensorProduct.map
    (MulSemiringAction.toAlgHom R A (k * l).1) (MulSemiringAction.toAlgHom R B (k * l).2))
    (g := (Algebra.TensorProduct.map (MulSemiringAction.toAlgHom R A k.1)
        (MulSemiringAction.toAlgHom R B k.2)).comp
      (Algebra.TensorProduct.map (MulSemiringAction.toAlgHom R A l.1)
        (MulSemiringAction.toAlgHom R B l.2)))
    (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [mul_smul])
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

attribute [local instance] prodMulSemiringAction

variable {A B G H}

/-- The factorwise action of $`k : G \times H` is the {lean}`R`-algebra map {lean}`k.1` $`\otimes`
{lean}`k.2`. -/
theorem prodMulSemiringAction_smul_def (k : G × H) (z : A ⊗[R] B) :
    k • z = Algebra.TensorProduct.map (MulSemiringAction.toAlgHom R A k.1)
      (MulSemiringAction.toAlgHom R B k.2) z :=
  rfl

/-- The factorwise action on a pure tensor. -/
@[simp]
theorem prodMulSemiringAction_smul_tmul (k : G × H) (a : A) (b : B) :
    k • (a ⊗ₜ[R] b) = (k.1 • a) ⊗ₜ (k.2 • b) :=
  rfl

/-- The factorwise action is by {lean}`R`-linear maps. -/
instance prodMulSemiringAction_smulCommClass : SMulCommClass (G × H) R (A ⊗[R] B) where
  smul_comm k r z := by
    simp only [prodMulSemiringAction_smul_def, map_smul]

end Algebra.TensorProduct
