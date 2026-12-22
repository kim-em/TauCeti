/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of diagonalizable group schemes over a ring

For finitely generated commutative groups $`G`, $`H` and $`K`, homomorphisms
$`i : G \longrightarrow K` and $`j : H \longrightarrow K` such that
$`(g, h) \mapsto i(g) \cdot j(h)` is a bijection $`G \times H \simeq K` exhibit
$`D(K) = \operatorname{Spec} R[K]` as the product of $`D(G)` and $`D(H)` in group schemes over
$`\operatorname{Spec} R`, the projections being the homomorphisms $`D(i)` and $`D(j)`. On coordinate
rings this is the isomorphism $`R[G] \otimes_{R} R[H] \simeq R[G \times H]` of
{name}`TauCeti.MonoidAlgebra.prodTensorBialgEquiv`, followed by the identification of $`G \times H`
with $`K`. For instance $`D(\mathbb{Z} \times \mathbb{Z}/n) = \mathbb{G}_m \times \mu_n`.

## Main declarations

* {forward}`TauCeti.DiagonalizableGroup.isIso_lift_groupSchemeMap`: the morphism
  $`D(K) \longrightarrow D(G) \times D(H)` with components $`D(i)` and $`D(j)` is an isomorphism.
-/

public section

open CategoryTheory CartesianMonoidalCategory

namespace TauCeti

universe u

namespace DiagonalizableGroup

variable (R : Type u) [CommRing R]

/-- *Products of diagonalizable group schemes.* If $`i : G \longrightarrow K` and
$`j : H \longrightarrow K` are homomorphisms of finitely generated commutative groups such that
$`(g, h) \mapsto i(g) \cdot j(h)` is a bijection $`G \times H \to K`, then the morphism
$`D(K) \longrightarrow D(G) \times D(H)` with components $`D(i)` and $`D(j)` is an isomorphism of
group schemes over $`\operatorname{Spec} R`. -/
theorem isIso_lift_groupSchemeMap {G H K : FGCommGrpCat.{u}} (i : G ⟶ K) (j : H ⟶ K)
    (hij : Function.Bijective (i.hom.hom.coprod j.hom.hom)) :
    IsIso (lift (groupSchemeMap R i) (groupSchemeMap R j)) := by
  have := isIso_lift_hopfSpec_map (coordinateMap R i).hom (coordinateMap R j).hom ?_
  · rw [groupSchemeMap_def, groupSchemeMap_def, ← Category.assoc, ← Category.assoc, ← lift_map,
      ← comp_lift]
    infer_instance
  · -- On coordinate rings, the map `R[G] ⊗[R] R[H] → R[K]` is `R[G] ⊗[R] R[H] ≃ R[G × H]`
    -- followed by the map induced by the bijection `G × H ≃ K`.
    convert ((MonoidAlgebra.prodTensorBialgEquiv R).symm.toAlgEquiv.trans
      (_root_.MonoidAlgebra.domCongr R R (MulEquiv.ofBijective _ hij))).bijective using 1
    rw [← AlgEquiv.coe_toAlgHom]
    congr 1
    apply Algebra.TensorProduct.ext <;> apply _root_.MonoidAlgebra.algHom_ext
    · intro x
      simp [_root_.MonoidAlgebra.one_def]
    · exact Subsingleton.elim _ _
    · intro x
      simp [_root_.MonoidAlgebra.one_def]
    · exact Subsingleton.elim _ _

end DiagonalizableGroup

end TauCeti
