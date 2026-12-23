/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.KoszulBraiding
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.Basic
public import TauCeti.AlgebraicTopology.Singular.Shuffle
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The singular Alexander–Whitney and shuffle maps and the interchange of factors

For spaces $`X` and $`Y`, the Alexander–Whitney map
$`C(X \times Y; R \otimes S) \longrightarrow C(X; R) \otimes C(Y; S)` on singular chains, followed
by the Koszul braiding $`x \otimes y \mapsto (-1)^{p \cdot q} y \otimes x`, is chain homotopic to
the map induced by the swap $`X \times Y \longrightarrow Y \times X` and the coefficient braiding,
followed by the Alexander–Whitney map of $`Y \times X`
({forward}`TopCat.alexanderWhitneyKoszulBraidingHomotopy`). Precomposing with the diagonal, the
Alexander–Whitney diagonal of a coefficient morphism $`u : T \longrightarrow R \otimes S` followed
by the Koszul braiding is chain homotopic to the Alexander–Whitney diagonal of $`u` followed by the
braiding $`\beta_{R, S} : R \otimes S \longrightarrow S \otimes R`
({forward}`TopCat.alexanderWhitneyDiagonalKoszulBraidingHomotopy`). This is the chain-level form of
the graded commutativity of the cup product. Both homotopies are natural in the spaces
({forward}`TopCat.alexanderWhitneyKoszulBraidingHomotopy_hom_naturality` and
{forward}`TopCat.alexanderWhitneyDiagonalKoszulBraidingHomotopy_hom_naturality`), so they descend to
relative chains.

Both homotopies are transported from the simplicial statement
{name}`SSet.alexanderWhitneyKoszulBraidingHomotopy` along the comparison map
$`\operatorname{Sing}(X \times Y) \longrightarrow \operatorname{Sing}(X) \times \operatorname{Sing}(Y)`,
which commutes with the swaps ({name}`CategoryTheory.Functor.map_braiding_hom_comp_prodComparison`).

The shuffle map commutes with the interchange of factors on the nose: the Koszul braiding followed
by the shuffle map of $`Y \times X` is the shuffle map of $`X \times Y` followed by the coefficient
braiding and the swap ({forward}`TopCat.tensorBraiding_hom_comp_shuffle`), transported from the
simplicial statement {name}`SSet.tensorBraiding_hom_comp_shuffle` along the comparison map
$`\operatorname{Sing}(X) \times \operatorname{Sing}(Y) \longrightarrow \operatorname{Sing}(X \times Y)`.
This is the chain-level form of the graded commutativity of the homology cross product.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.2, Theorem 3.11.
* S. Eilenberg and S. Mac Lane, _On the groups $`H(\Pi, n)`, I_, Ann. of Math. 58 (1953), on the
  commutativity of the shuffle product.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft X)]
  [∀ (X : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight X)]

/-- *The singular Alexander–Whitney map commutes with the interchange of factors up to homotopy*:
the Alexander–Whitney map $`C(X \times Y; R \otimes S) \longrightarrow C(X; R) \otimes C(Y; S)`
followed by the Koszul braiding, $`x \otimes y \mapsto (-1)^{p \cdot q} y \otimes x` in bidegree
$`(p, q)`, is chain homotopic to the coefficient braiding $`R \otimes S \longrightarrow S \otimes R`
followed by the map induced by the swap $`X \times Y \longrightarrow Y \times X` and the
Alexander–Whitney map of $`Y \times X`. -/
def alexanderWhitneyKoszulBraidingHomotopy (X Y : TopCat.{w}) (R S : C) :
    Homotopy (alexanderWhitney X Y R S ≫ (HomologicalComplex.tensorBraiding
        ((toSSet.obj X).chainComplex R) ((toSSet.obj Y).chainComplex S)).hom)
      (((SSet.chainComplexFunctor C).map (β_ R S).hom).app (toSSet.obj (X ⊗ Y)) ≫
        SSet.chainComplexMap (toSSet.map (β_ X Y).hom) (S ⊗ R) ≫ alexanderWhitney Y X S R) :=
  (Homotopy.ofEq (by rw [alexanderWhitney_def, Category.assoc])).trans <|
    ((SSet.alexanderWhitneyKoszulBraidingHomotopy (toSSet.obj X) (toSSet.obj Y) R S).compLeft
      (SSet.chainComplexMap (CartesianMonoidalCategory.prodComparison toSSet X Y)
        (R ⊗ S))).trans <|
      Homotopy.ofEq <| by
        rw [alexanderWhitney_def, ← NatTrans.naturality_assoc, ← Functor.map_comp_assoc,
          ← toSSet.map_braiding_hom_comp_prodComparison, Functor.map_comp_assoc,
          NatTrans.naturality_assoc, NatTrans.naturality_assoc]

/-- The homotopy of {name}`TopCat.alexanderWhitneyKoszulBraidingHomotopy` is natural in both spaces:
maps $`f : X \longrightarrow X'` and $`g : Y \longrightarrow Y'` intertwine it with the homotopy for
{lean}`X'` and {lean}`Y'`, the chains of the target being mapped by {lean}`g` and {lean}`f` in the
interchanged order. -/
@[reassoc]
lemma alexanderWhitneyKoszulBraidingHomotopy_hom_naturality {X X' Y Y' : TopCat.{w}}
    (f : X ⟶ X') (g : Y ⟶ Y') (R S : C) (i j : ℕ) :
    (SSet.chainComplexMap (toSSet.map (f ⊗ₘ g)) (R ⊗ S)).f i ≫
        (alexanderWhitneyKoszulBraidingHomotopy X' Y' R S).hom i j =
      (alexanderWhitneyKoszulBraidingHomotopy X Y R S).hom i j ≫
        (SSet.chainComplexMap (toSSet.map g) S ⊗ₘ SSet.chainComplexMap (toSSet.map f) R).f j := by
  simp only [alexanderWhitneyKoszulBraidingHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom,
    Homotopy.compLeft_hom, Pi.zero_apply, zero_add, add_zero, Category.assoc]
  rw [SSet.chainComplexMap_f_comp_assoc, CartesianMonoidalCategory.prodComparison_natural,
    ← SSet.chainComplexMap_f_comp_assoc,
    SSet.alexanderWhitneyKoszulBraidingHomotopy_hom_naturality]

/-- *The singular shuffle map is graded commutative*: the Koszul braiding
$`C(X; R) \otimes C(Y; S) \longrightarrow C(Y; S) \otimes C(X; R)`,
$`x \otimes y \mapsto (-1)^{p \cdot q} y \otimes x` in bidegree $`(p, q)`, followed by the shuffle
map of $`Y \times X`, is the shuffle map of $`X \times Y` followed by the maps induced by the
coefficient braiding $`R \otimes S \longrightarrow S \otimes R` and the swap
$`X \times Y \longrightarrow Y \times X`. This is an equality of chain maps, transported from
{name}`SSet.tensorBraiding_hom_comp_shuffle`. -/
@[reassoc]
lemma tensorBraiding_hom_comp_shuffle (X Y : TopCat.{w}) (R S : C) :
    (HomologicalComplex.tensorBraiding ((toSSet.obj X).chainComplex R)
        ((toSSet.obj Y).chainComplex S)).hom ≫ shuffle Y X S R =
      shuffle X Y R S ≫ ((SSet.chainComplexFunctor C).map (β_ R S).hom).app (toSSet.obj (X ⊗ Y)) ≫
        SSet.chainComplexMap (toSSet.map (β_ X Y).hom) (S ⊗ R) := by
  -- the comparison `Sing X × Sing Y ⟶ Sing (X × Y)` commutes with the swaps
  have hμ : (β_ (toSSet.obj X) (toSSet.obj Y)).hom ≫ Functor.LaxMonoidal.μ toSSet Y X =
      Functor.LaxMonoidal.μ toSSet X Y ≫ toSSet.map (β_ X Y).hom := by
    let := Functor.Braided.ofChosenFiniteProducts toSSet
    exact (Functor.LaxBraided.braided X Y).symm
  rw [shuffle_def, shuffle_def, SSet.tensorBraiding_hom_comp_shuffle_assoc, Category.assoc,
    ← Functor.map_comp, hμ, Functor.map_comp]
  simp only [NatTrans.naturality_assoc]

variable {R S T : C}

/-- *The Alexander–Whitney diagonal commutes with the interchange of factors up to homotopy*: the
Alexander–Whitney diagonal $`C(X; T) \longrightarrow C(X; R) \otimes C(X; S)` of
$`u : T \longrightarrow R \otimes S` followed by the Koszul braiding is chain homotopic to the
Alexander–Whitney diagonal of {lean}`u ≫ (β_ R S).hom`. -/
def alexanderWhitneyDiagonalKoszulBraidingHomotopy (X : TopCat.{w}) (u : T ⟶ R ⊗ S) :
    Homotopy (X.alexanderWhitneyDiagonal u ≫ (HomologicalComplex.tensorBraiding
        ((toSSet.obj X).chainComplex R) ((toSSet.obj X).chainComplex S)).hom)
      (X.alexanderWhitneyDiagonal (u ≫ (β_ R S).hom)) :=
  (Homotopy.ofEq (by simp only [TauCeti.alexanderWhitneyDiagonal_def, Category.assoc])).trans <|
    ((alexanderWhitneyKoszulBraidingHomotopy X X R S).compLeft
      (((SSet.chainComplexFunctor C).map u).app _ ≫
        SSet.chainComplexMap (toSSet.map (lift (𝟙 X) (𝟙 X))) (R ⊗ S))).trans <|
      Homotopy.ofEq <| by
        rw [TauCeti.alexanderWhitneyDiagonal_def, Category.assoc, NatTrans.naturality_assoc,
          ← Functor.map_comp_assoc, ← Functor.map_comp, lift_braiding_hom, Functor.map_comp,
          NatTrans.comp_app,
          Category.assoc]

/-- The homotopy of {name}`TopCat.alexanderWhitneyDiagonalKoszulBraidingHomotopy` is natural in the
space: a map $`f : X \longrightarrow Y` intertwines it with the homotopy for {lean}`Y`. -/
@[reassoc]
lemma alexanderWhitneyDiagonalKoszulBraidingHomotopy_hom_naturality {X Y : TopCat.{w}}
    (f : X ⟶ Y) (u : T ⟶ R ⊗ S) (i j : ℕ) :
    (SSet.chainComplexMap (toSSet.map f) T).f i ≫
        (alexanderWhitneyDiagonalKoszulBraidingHomotopy Y u).hom i j =
      (alexanderWhitneyDiagonalKoszulBraidingHomotopy X u).hom i j ≫
        (SSet.chainComplexMap (toSSet.map f) S ⊗ₘ SSet.chainComplexMap (toSSet.map f) R).f j := by
  simp only [alexanderWhitneyDiagonalKoszulBraidingHomotopy, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Homotopy.compLeft_hom, Pi.zero_apply, zero_add, add_zero,
    HomologicalComplex.comp_f, Category.assoc]
  -- Naturality of the diagonal: `f ≫ Δ_Y = Δ_X ≫ (f ⊗ f)`.
  have hΔ : f ≫ lift (𝟙 Y) (𝟙 Y) = lift (𝟙 X) (𝟙 X) ≫ (f ⊗ₘ f) := by simp
  rw [SSet.chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
    SSet.chainComplexMap_f_comp_assoc, ← Functor.map_comp, hΔ, Functor.map_comp,
    ← SSet.chainComplexMap_f_comp_assoc, alexanderWhitneyKoszulBraidingHomotopy_hom_naturality]

end TopCat
