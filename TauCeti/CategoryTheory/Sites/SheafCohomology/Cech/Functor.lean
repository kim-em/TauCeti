/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech complexes along a functor preserving products

Let $`G \colon C \to D` be a functor between categories with finite products. For a family
$`U : \iota \to C` and a presheaf $`Q \colon D^{\mathrm{op}} \to A`, the Čech complex of
$`G^{\mathrm{op}} \mathbin{⋙} Q` for $`U` has terms $`Q(G(U(a(0)) \times \cdots \times U(a(n))))`,
whereas the Čech complex of $`Q` for $`G \circ U` has terms
$`Q(G(U(a(0))) \times \cdots \times G(U(a(n))))`. If the canonical product comparison maps are
invertible, these complexes are isomorphic
({forward (full := TauCeti.CategoryTheory.cechComplexCompIso)}`cechComplexCompIso`). This applies to
limit-preserving functors, such as
{forward_lean (ns := CategoryTheory)}`coyoneda.obj (Opposite.op W)`, and compares Čech complexes
of representables with those of sets. If $`G` also sends a terminal object to a terminal object,
the isomorphism commutes with the augmentations.

The construction uses Mathlib's
{name (full := CategoryTheory.Limits.piComparison)}`Limits.piComparison` and its product projection
identities.

For open covers this compares the restriction of a cover to an open with a cover in a smaller poset:
for an open $`Y \subseteq W`, the presheaf $`F(Y \cap -)` on the opens contained in $`W` is pulled
back from the opens contained in $`Y` along $`V \mapsto Y \cap V`, which preserves intersections.

## Main definitions

* {forward}`TauCeti.CategoryTheory.cechComplexCompIso`: the isomorphism between the Čech complex of
  $`Q` for $`G \circ U` and the Čech complex of $`G^{\mathrm{op}} \mathbin{⋙} Q` for $`U`.

## Main results

* {forward}`TauCeti.CategoryTheory.cechComplexFunctor_map_comp_cechComplexCompIso_hom`: this
  isomorphism is natural in the presheaf.
* {forward}`TauCeti.CategoryTheory.cechComplexMap_comp_cechComplexCompIso_hom`: this isomorphism
  commutes with refinement maps, retaining their actual index functions.
* {forward}`TauCeti.CategoryTheory.cechComplexMapHomotopy_hom_comp_cechComplexCompIso_hom`: for a
  thin target, this isomorphism carries the homotopy between two refinement maps to the
  corresponding homotopy.
* {forward}`TauCeti.CategoryTheory.cechAugmentation_comp_cechComplexCompIso_hom`: this isomorphism
  is compatible with the augmentations.
* {forward}`CategoryTheory.Functor.exactAt_cechComplexFunctor_obj_comp_iff`: the unaugmented
  complexes are exact in the same degrees.
* {forward}`TauCeti.CategoryTheory.quasiIso_cechAugmentation_op_comp_iff`: the augmented Čech
  complex of $`G^{\mathrm{op}} \mathbin{⋙} Q` for $`U` is exact if and only if the one of $`Q` for
  $`G \circ U` is.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology

universe w v v' v'' u u' u''

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {A : Type u'} [Category.{v'} A]
  [Preadditive A] [HasProducts.{w} A] {ι : Type w}

/-! ### The two Čech complexes are isomorphic

The degree $`n` term of a Čech complex is, up to unfolding, a product indexed by
$`a : \operatorname{Fin}(n + 1) \to \iota` ({name}`cechXIso`); the differential is the alternating
sum of the restrictions along the coface maps ({name}`cechComplexFunctor_obj_d_comp_π`). The
isomorphism of Čech complexes acts on the factor indexed by $`a` through $`Q` applied to the
comparison isomorphism
$`G(U(a(0)) \times \cdots \times U(a(n))) \cong G(U(a(0))) \times \cdots \times G(U(a(n)))`
({forward}`TauCeti.CategoryTheory.prodIso`); it commutes with the differentials by the naturality of
the product comparison maps. -/

variable {D : Type u''} [Category.{v''} D] [HasFiniteProducts D]
  (G : C ⥤ D) (U : ι → C) (Q : Dᵒᵖ ⥤ A)
  (hG : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
    IsIso (piComparison G fun j ↦ U (a j)))

/-- The comparison isomorphism from the image of a product to the product of the images. -/
private def prodIso (n : ℕ) (a : Fin (n + 1) → ι) :
    G.obj (∏ᶜ fun j ↦ U (a j)) ≅ ∏ᶜ fun j ↦ G.obj (U (a j)) :=
  letI := hG n a
  asIso (piComparison G fun j ↦ U (a j))

/-- The degree {lean}`n` component of the isomorphism of Čech complexes. -/
private def compXIso (n : ℕ) :
    ((cechComplexFunctor (fun i ↦ G.obj (U i))).obj Q).X n ≅
      ((cechComplexFunctor U).obj (G.op ⋙ Q)).X n :=
  cechXIso _ Q n ≪≫ (Pi.mapIso fun a : Fin (n + 1) → ι ↦ Q.mapIso (prodIso G U hG n a).op) ≪≫
    (cechXIso U (G.op ⋙ Q) n).symm

/-- The factors of {name}`compXIso` are given by {name}`prodIso`. -/
private lemma compXIso_hom_π (n : ℕ) (a : Fin (n + 1) → ι) :
    (compXIso G U Q hG n).hom ≫ (cechXIso U (G.op ⋙ Q) n).hom ≫ Pi.π _ a =
      (cechXIso _ Q n).hom ≫ Pi.π _ a ≫ Q.map (prodIso G U hG n a).hom.op := by
  simp [compXIso]

/-- The components {name}`compXIso` commute with the differentials. -/
private lemma compXIso_hom_comp_d (n : ℕ) :
    (compXIso G U Q hG n).hom ≫ ((cechComplexFunctor U).obj (G.op ⋙ Q)).d n (n + 1) =
      ((cechComplexFunctor (fun i ↦ G.obj (U i))).obj Q).d n (n + 1) ≫
        (compXIso G U Q hG (n + 1)).hom := by
  rw [← cancel_mono (cechXIso U (G.op ⋙ Q) (n + 1)).hom]
  refine Pi.hom_ext _ _ fun k ↦ ?_
  simp only [Category.assoc]
  rw [cechComplexFunctor_obj_d_comp_cechXIso_hom_π, compXIso_hom_π,
    cechComplexFunctor_obj_d_comp_cechXIso_hom_π_assoc,
    Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    ← Category.assoc (cechXIso U (G.op ⋙ Q) n).hom, ← Category.assoc (compXIso G U Q hG n).hom,
    compXIso_hom_π]
  simp only [Category.assoc, Functor.comp_map, Functor.op_map, ← Functor.map_comp, ← op_comp]
  congr 2
  apply congrArg (_ ≫ ·)
  apply congrArg Q.map
  apply congrArg Quiver.Hom.op
  refine Pi.hom_ext _ _ fun x ↦ ?_
  simp only [prodIso, asIso_hom, Quiver.Hom.unop_op, Function.comp_def, Category.assoc,
    Pi.lift_comp_π, piComparison_comp_π, ← G.map_comp]

/-- The Čech complex of {lean}`Q` for the family $`G \circ U` is isomorphic to the Čech complex of
{lean}`G.op ⋙ Q` for {lean}`U`, provided the canonical product comparison maps are isomorphisms. In
degree $`n` it acts on the factor indexed by $`a` through {lean}`Q` applied to the canonical map
$`G(U(a(0)) \times \cdots \times U(a(n))) \to G(U(a(0))) \times \cdots \times G(U(a(n)))`
({forward}`cechComplexCompIso_hom_f_π`).
-/
def cechComplexCompIso :
    (cechComplexFunctor (fun i ↦ G.obj (U i))).obj Q ≅ (cechComplexFunctor U).obj (G.op ⋙ Q) :=
  HomologicalComplex.Hom.isoOfComponents (compXIso G U Q hG) fun n _ h ↦ by
    obtain rfl : n + 1 = _ := h
    exact compXIso_hom_comp_d G U Q hG n

/-- The factor of {lean}`(cechComplexCompIso G U Q hG).hom.f n` indexed by {lean}`a` is {lean}`Q`
applied to the canonical map
$`G(U(a(0)) \times \cdots \times U(a(n))) \to G(U(a(0))) \times \cdots \times G(U(a(n)))`. -/
@[reassoc]
theorem cechComplexCompIso_hom_f_π (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechComplexCompIso G U Q hG).hom.f n ≫ Pi.π _ a =
      Pi.π _ a ≫ Q.map (Pi.lift fun j ↦ G.map (Pi.π (fun j ↦ U (a j)) j)).op :=
  (_ ≫= (cechXIso_hom_π U (G.op ⋙ Q) n a).symm).trans <|
    (compXIso_hom_π G U Q hG n a).trans (cechXIso_hom_π_assoc _ Q n a _)

/-- The isomorphism of Čech complexes {name}`cechComplexCompIso` is natural in the presheaf
{lean}`Q`. -/
@[reassoc]
theorem cechComplexFunctor_map_comp_cechComplexCompIso_hom {Q' : Dᵒᵖ ⥤ A} (β : Q ⟶ Q') :
    (cechComplexFunctor (fun i ↦ G.obj (U i))).map β ≫ (cechComplexCompIso G U Q' hG).hom =
      (cechComplexCompIso G U Q hG).hom ≫
        (cechComplexFunctor U).map (Functor.whiskerLeft G.op β) := by
  ext n : 1
  rw [← cancel_mono (cechXIso U (G.op ⋙ Q') n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, cechComplexCompIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, Category.assoc]
  rw [compXIso_hom_π, cechComplexFunctor_map_f_comp_cechXIso_hom_π_assoc,
    cechComplexFunctor_map_f_comp_cechXIso_hom_π]
  conv_rhs =>
    rw [← Category.assoc (cechXIso U (G.op ⋙ Q) n).hom, ← Category.assoc, compXIso_hom_π]
  simp

/-- The comparison along {lean}`G` commutes with actual refinement functions, including ones that
repeat or identify indices. -/
@[reassoc]
theorem cechComplexMap_comp_cechComplexCompIso_hom {κ : Type w} {V : κ → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (hV : ∀ (n : ℕ) (a : Fin (n + 1) → κ),
      IsIso (piComparison G fun j ↦ V (a j))) :
    cechComplexMap Q (⟨φ.f, fun i ↦ G.map (φ.φ i)⟩ :
      FormalCoproduct.mk _ (fun i ↦ G.obj (U i)) ⟶
        FormalCoproduct.mk _ (fun i ↦ G.obj (V i))) ≫
        (cechComplexCompIso G U Q hG).hom =
      (cechComplexCompIso G V Q hV).hom ≫ cechComplexMap (G.op ⋙ Q) φ := by
  ext n : 1
  -- Give the product explicitly: the native Čech term is this product only after unfolding.
  refine Pi.hom_ext (f := fun a : Fin (n + 1) → ι ↦
    Q.obj (op (G.obj (∏ᶜ fun j ↦ U (a j))))) _ _ fun a ↦ ?_
  let ψ : FormalCoproduct.mk _ (fun i ↦ G.obj (U i)) ⟶
      FormalCoproduct.mk _ (fun i ↦ G.obj (V i)) := ⟨φ.f, fun i ↦ G.map (φ.φ i)⟩
  have hleft := (Category.assoc _ _ _).trans
    (((cechComplexMap Q ψ).f n) ≫= cechComplexCompIso_hom_f_π G U Q hG n a)
  have hright := (Category.assoc _ _ _).trans
    (((cechComplexCompIso G V Q hV).hom.f n) ≫= cechComplexMap_f_π (G.op ⋙ Q) φ n a)
  refine hleft.trans (Eq.trans ?_ hright.symm)
  -- Compose the projection formulas as terms: their native Čech product wrappers prevent
  -- rewriting associativity at the intermediate objects.
  refine ((Category.assoc _ _ _).symm.trans
    (cechComplexMap_f_π Q ψ n a =≫ _)).trans ?_
  refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans
    (cechComplexCompIso_hom_f_π G V Q hV n (φ.f ∘ a) =≫ _))).symm
  have hm :
      Q.map (Limits.Pi.map (fun j ↦ G.map (φ.φ (a j)))).op ≫
          Q.map (Pi.lift fun j ↦ G.map (Pi.π (fun j ↦ U (a j)) j)).op =
        Q.map (Pi.lift fun j ↦ G.map (Pi.π (fun j ↦ V (φ.f (a j))) j)).op ≫
          Q.map (G.map (Limits.Pi.map fun j ↦ φ.φ (a j))).op := by
    rw [← Q.map_comp, ← Q.map_comp]
    apply congrArg Q.map
    apply congrArg Quiver.Hom.op
    refine Pi.hom_ext _ _ fun x ↦ ?_
    simp only [Quiver.Hom.unop_op, Category.assoc, Pi.map_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      ← G.map_comp]
  exact (Category.assoc _ _ _).trans ((_ ≫= hm).trans (Category.assoc _ _ _).symm)

section ThinHomotopy

variable [Quiver.IsThin D]

omit [Preadditive A] in
/-- In the thin category {lean}`D`, the restrictions to the same object from two factors of a Čech
term indexed by equal tuples agree. -/
private lemma π_comp_map_eq_of_eq {κ : Type w} {W : κ → D} {m : ℕ} {b b' : Fin (m + 1) → κ}
    (h : b = b') {X : D} (f : X ⟶ ∏ᶜ fun j ↦ W (b j)) (f' : X ⟶ ∏ᶜ fun j ↦ W (b' j)) :
    Pi.π (fun c : Fin (m + 1) → κ ↦ Q.obj (op (∏ᶜ fun j ↦ W (c j)))) b ≫ Q.map f.op =
      Pi.π (fun c : Fin (m + 1) → κ ↦ Q.obj (op (∏ᶜ fun j ↦ W (c j)))) b' ≫ Q.map f'.op := by
  subst h
  rw [Subsingleton.elim f f']

omit [HasProducts A] in
/-- An identity between composites with negated alternating sums, as in the prism formula
({name}`cechComplexMapHomotopy_hom_π`), follows from the identities between the summands. -/
private lemma neg_sum_zsmul_comp_eq_comp_neg_sum_zsmul {X Y Y' Z : A} {m : ℕ}
    {f : Fin m → (X ⟶ Y)} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Fin m → (Y' ⟶ Z)}
    (h : ∀ k, f k ≫ g = f' ≫ g' k) :
    (-∑ k : Fin m, ((-1 : ℤ) ^ (k : ℕ)) • f k) ≫ g =
      f' ≫ (-∑ k : Fin m, ((-1 : ℤ) ^ (k : ℕ)) • g' k) := by
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, h]

/-- For a thin target, the comparison along {lean}`G` carries the homotopy between the maps induced
by two refinement maps {lean}`φ` and {lean}`ψ` ({name}`cechComplexMapHomotopy`) for {lean}`Q` and
the family $`G \circ U` to the corresponding homotopy for {lean}`G.op ⋙ Q` and the family {lean}`U`.
-/
@[reassoc]
theorem cechComplexMapHomotopy_hom_comp_cechComplexCompIso_hom {κ : Type w} {V : κ → C}
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (hV : ∀ (n : ℕ) (a : Fin (n + 1) → κ),
      IsIso (piComparison G fun j ↦ V (a j))) (i j : ℕ) :
    (cechComplexMapHomotopy Q
      (⟨φ.f, fun i ↦ G.map (φ.φ i)⟩ : FormalCoproduct.mk _ (fun i ↦ G.obj (U i)) ⟶
        FormalCoproduct.mk _ (fun i ↦ G.obj (V i)))
      ⟨ψ.f, fun i ↦ G.map (ψ.φ i)⟩).hom i j ≫ (cechComplexCompIso G U Q hG).hom.f j =
      (cechComplexCompIso G V Q hV).hom.f i ≫
        (cechComplexMapHomotopy (G.op ⋙ Q) φ ψ).hom i j := by
  obtain rfl | h := eq_or_ne i (j + 1)
  swap
  · have hji : ¬ (ComplexShape.up ℕ).Rel j i := fun h' ↦ h h'.symm
    rw [Homotopy.zero _ i j hji, Homotopy.zero _ i j hji, zero_comp, comp_zero]
  -- Give the product explicitly: the native Čech term is this product only after unfolding.
  refine Pi.hom_ext (f := fun a : Fin (j + 1) → ι ↦
    Q.obj (op (G.obj (∏ᶜ fun l ↦ U (a l))))) _ _ fun a ↦ ?_
  refine ((Category.assoc _ _ _).trans (_ ≫= cechComplexCompIso_hom_f_π G U Q hG j a)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (cechComplexMapHomotopy_hom_π_assoc Q _ _ j a _)).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (_ ≫= cechComplexMapHomotopy_hom_π (G.op ⋙ Q) φ ψ j a)).symm
  refine neg_sum_zsmul_comp_eq_comp_neg_sum_zsmul fun k ↦ ?_
  -- both sides restrict along morphisms in the thin category `D` from factors indexed by the
  -- same prism tuple
  refine ((Category.assoc _ _ _).trans (_ ≫= (Q.map_comp _ _).symm)).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (cechComplexCompIso_hom_f_π G V Q hV (j + 1) _ =≫ _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (_ ≫= (Q.map_comp _ _))
  exact π_comp_map_eq_of_eq Q (funext fun l ↦ by split_ifs <;> rfl) _ _

end ThinHomotopy

variable [HasZeroObject A] {T : C} (hT : IsTerminal T) (hGT : IsTerminal (G.obj T))

/-- If {lean}`G` sends the terminal object {lean}`T` of {lean}`C` to a terminal object, the
isomorphism of Čech complexes {name}`cechComplexCompIso` is compatible with the augmentations. -/
@[reassoc]
theorem cechAugmentation_comp_cechComplexCompIso_hom :
    cechAugmentation (fun i ↦ G.obj (U i)) hGT Q ≫ (cechComplexCompIso G U Q hG).hom =
      cechAugmentation U hT (G.op ⋙ Q) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [← cancel_mono (cechXIso U (G.op ⋙ Q) 0).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, cechComplexCompIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, Category.assoc, compXIso_hom_π]
  rw [← Category.assoc (cechXIso _ Q 0).hom, cechXIso_hom_π, cechXIso_hom_π]
  -- The restrictions have the same composite to the terminal object.
  exact (Category.assoc _ _ _).symm.trans <|
    (cechAugmentation_f_zero_comp_π _ hGT Q a =≫ _).trans <| (Q.map_comp _ _).symm.trans <|
      (congrArg (fun g ↦ Q.map (Quiver.Hom.op g)) (hGT.hom_ext _ _)).trans
        (cechAugmentation_f_zero_comp_π U hT (G.op ⋙ Q) a).symm

variable [CategoryWithHomology A]

omit [HasZeroObject A] in
include hG in
/-- If {lean}`G` preserves the products of members of {lean}`U`, exactness of the Čech complex of
{lean}`G.op ⋙ Q` for {lean}`U` is equivalent to exactness of the Čech complex of {lean}`Q` for
$`G \circ U`. -/
theorem _root_.CategoryTheory.Functor.exactAt_cechComplexFunctor_obj_comp_iff (n : ℕ) :
    ((cechComplexFunctor U).obj (G.op ⋙ Q)).ExactAt n ↔
      ((cechComplexFunctor (fun i ↦ G.obj (U i))).obj Q).ExactAt n :=
  (exactAt_iff_of_quasiIsoAt (cechComplexCompIso G U Q hG).hom n).symm

include hG in
/-- *Čech complexes along a functor preserving products.* Let {lean}`G : C ⥤ D` be a functor between
categories with finite products, let {lean}`U` be a family in {lean}`C` and let {lean}`Q` be a
presheaf on {lean}`D` with values in an abelian category. Suppose that {lean}`G` sends the terminal
object {lean}`T` of {lean}`C` to a terminal object, and that the canonical product comparison maps
are invertible. Then the augmented Čech complex of {lean}`G.op ⋙ Q` for {lean}`U` is exact if and
only if the augmented Čech complex of {lean}`Q` for the family $`G \circ U` is. -/
theorem quasiIso_cechAugmentation_op_comp_iff :
    QuasiIso (cechAugmentation U hT (G.op ⋙ Q)) ↔
      QuasiIso (cechAugmentation (fun i ↦ G.obj (U i)) hGT Q) := by
  rw [← cechAugmentation_comp_cechComplexCompIso_hom G U Q hG hT hGT]
  exact quasiIso_iff_comp_right _ _

end TauCeti.CategoryTheory
