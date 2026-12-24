/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Equivalence
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Terminal
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Binary products and the diagonal in DblCat

{forward (full := TauCeti.DblCat.prod)}`DblCat.prod` bundles the Cartesian product $`D \times E` as
an object of the strict 2-category {forward_lean (ns := TauCeti.DblCat)}`DblCat` of pseudo double
categories, pseudo double functors, and tight transformations. It comes equipped with strict
projection morphisms {forward (full := TauCeti.DblCat.fst)}`DblCat.fst` and
{forward (full := TauCeti.DblCat.snd)}`DblCat.snd`, the strict diagonal
{forward (full := TauCeti.DblCat.diag)}`DblCat.diag`, and the hom-category isomorphism
{forward (full := TauCeti.DblCat.prodHomIso)}`DblCat.prodHomIso`, of type
{forward_lean (ns := TauCeti.DblCat)}`CategoryTheory.IsoCat (K ⟶ prod D E) ((K ⟶ D) × (K ⟶ E))`.

For the terminal double category {name (full := TauCeti.DblCat.terminal)}`DblCat.terminal`, the
diagonal {forward_lean (ns := TauCeti.DblCat)}`diag terminal` is a strict isomorphism of pseudo
double categories ({forward (full := TauCeti.DblCat.diagTerminalIso)}`DblCat.diagTerminalIso`) with
inverse {forward_lean (ns := TauCeti.DblCat)}`fst terminal terminal` (which equals
{name (full := TauCeti.StrictPseudoDoubleFunctor.toTerminal)}`toTerminal`). The induced adjoint
equivalence
{forward (full := TauCeti.DblCat.diagTerminalEquivalence)}`DblCat.diagTerminalEquivalence` shows
that {forward_lean (ns := TauCeti.DblCat)}`fst terminal terminal` is both a right adjoint
({forward (full := TauCeti.DblCat.diagTerminalRightAdj)}`DblCat.diagTerminalRightAdj`) and a left
adjoint ({forward (full := TauCeti.DblCat.diagTerminalLeftAdj)}`DblCat.diagTerminalLeftAdj`) to
{forward_lean (ns := TauCeti.DblCat)}`diag terminal` in
{forward_lean (ns := TauCeti.DblCat)}`DblCat`.

## References

* M. Shulman, _Framed bicategories and monoidal fibrations_, Theory and Applications of Categories
  *20* (2008), no. 18, 650–738, §2 and Proposition 6.8
  ([arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Proposition 6.17).
* M. Grandis and R. Paré, _Limits in double categories_, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques *40* (1999), no. 3, 162–220, §1.
-/

public section

universe u v w x

namespace TauCeti

open CategoryTheory Bicategory

namespace DblCat

/-- The binary product of two pseudo double categories, bundled as an object of {name}`DblCat`. -/
-- Exposed to recover the tight and pseudo double category instances from the bundled object.
@[expose, implicit_reducible]
def prod (D E : DblCat.{u, v, w, x}) : DblCat.{u, v, w, x} := of (D × E)

@[simp]
theorem coe_prod (D E : DblCat.{u, v, w, x}) : (prod D E : Type u) = (D × E) := (rfl)

/-- First projection from a product double category in {name}`DblCat`. -/
-- Exposed so the projected hom-category objects in `prodHomIso_functor_map` identify
-- the endpoints of the whiskered transformations in its statement.
@[expose] def fst (D E : DblCat.{u, v, w, x}) : prod D E ⟶ D :=
  (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor

@[simp]
theorem fst_def (D E : DblCat.{u, v, w, x}) :
    fst D E = (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor := (rfl)

/-- Second projection from a product double category in {name}`DblCat`. -/
-- Exposed so the projected hom-category objects in `prodHomIso_functor_map` identify
-- the endpoints of the whiskered transformations in its statement.
@[expose] def snd (D E : DblCat.{u, v, w, x}) : prod D E ⟶ E :=
  (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor

@[simp]
theorem snd_def (D E : DblCat.{u, v, w, x}) :
    snd D E = (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor := (rfl)

/-- The diagonal double functor {lean}`D ⟶ prod D D` in {name}`DblCat`. -/
def diag (D : DblCat.{u, v, w, x}) : D ⟶ prod D D :=
  (StrictPseudoDoubleFunctor.diag D).toPseudoDoubleFunctor

@[simp]
theorem diag_def (D : DblCat.{u, v, w, x}) :
    diag D = (StrictPseudoDoubleFunctor.diag D).toPseudoDoubleFunctor := (rfl)

/-- The binary product universal property, including tight transformations, as an isomorphism of
hom-categories in {name}`DblCat`. -/
-- Exposed so `functor` and `inverse` compute via `PseudoDoubleFunctor.prodHomIso`.
@[expose] def prodHomIso (K D E : DblCat.{u, v, w, x}) :
    IsoCat (K ⟶ prod D E) ((K ⟶ D) × (K ⟶ E)) :=
  PseudoDoubleFunctor.prodHomIso K D E

@[simp]
theorem prodHomIso_functor_obj {K D E : DblCat.{u, v, w, x}} (H : K ⟶ prod D E) :
    (prodHomIso K D E).functor.obj H = (H ≫ fst D E, H ≫ snd D E) := (rfl)

@[simp]
theorem prodHomIso_functor_map {K D E : DblCat.{u, v, w, x}} {H₁ H₂ : K ⟶ prod D E}
    (ρ : H₁ ⟶ H₂) :
    (prodHomIso K D E).functor.map ρ = (ρ ▷ fst D E, ρ ▷ snd D E) := (rfl)

@[simp]
theorem prodHomIso_inverse_obj {K D E : DblCat.{u, v, w, x}} (p : (K ⟶ D) × (K ⟶ E)) :
    (prodHomIso K D E).inverse.obj p = PseudoDoubleFunctor.prod' p.1 p.2 := (rfl)

@[simp]
theorem prodHomIso_inverse_map {K D E : DblCat.{u, v, w, x}} {p q : (K ⟶ D) × (K ⟶ E)}
    (α : p ⟶ q) :
    (prodHomIso K D E).inverse.map α = PseudoDoubleFunctor.prodTrans α.1 α.2 := (rfl)

-- Simplify composites before the projection/diagonal definitions and `comp_def` unfold.
@[simp↓]
theorem prod'_comp_fst {K D E : DblCat.{u, v, w, x}} (F : K ⟶ D) (G : K ⟶ E) :
    PseudoDoubleFunctor.prod' F G ≫ fst D E = F := by
  rw [comp_def, fst_def, PseudoDoubleFunctor.prod'_comp_fst]

@[simp↓]
theorem prod'_comp_snd {K D E : DblCat.{u, v, w, x}} (F : K ⟶ D) (G : K ⟶ E) :
    PseudoDoubleFunctor.prod' F G ≫ snd D E = G := by
  rw [comp_def, snd_def, PseudoDoubleFunctor.prod'_comp_snd]

/-- Maps into a bundled product agree when both their projections agree. -/
theorem prod_ext {K D E : DblCat.{u, v, w, x}} {H₁ H₂ : K ⟶ prod D E}
    (h₁ : H₁ ≫ fst D E = H₂ ≫ fst D E)
    (h₂ : H₁ ≫ snd D E = H₂ ≫ snd D E) : H₁ = H₂ :=
  PseudoDoubleFunctor.prod_ext (by simpa only [comp_def, fst_def] using h₁)
    (by simpa only [comp_def, snd_def] using h₂)

@[simp↓]
theorem diag_comp_fst (D : DblCat.{u, v, w, x}) : diag D ≫ fst D D = 𝟙 D :=
  StrictPseudoDoubleFunctor.toPseudoDoubleFunctor_comp_eq_id
    StrictPseudoDoubleFunctor.diag_comp_fst

@[simp↓]
theorem diag_comp_snd (D : DblCat.{u, v, w, x}) : diag D ≫ snd D D = 𝟙 D :=
  StrictPseudoDoubleFunctor.toPseudoDoubleFunctor_comp_eq_id
    StrictPseudoDoubleFunctor.diag_comp_snd

@[simp↓]
theorem comp_diag {K D : DblCat.{u, v, w, x}} (F : K ⟶ D) :
    F ≫ diag D = PseudoDoubleFunctor.prod' F F :=
  PseudoDoubleFunctor.comp_diag F

/-! ### The diagonal of the terminal double category -/

/-- The diagonal of the terminal double category {name}`terminal` is a strict isomorphism of pseudo
double categories with inverse {lean}`fst terminal terminal`. -/
-- Exposed so `hom` and `inv` reduce to `diag` and `fst` in equivalence and adjunction types.
@[expose] def diagTerminalIso :
    PseudoDoubleIso terminal.{u, w, x} (prod terminal.{u, w, x} terminal.{u, w, x}) :=
  StrictPseudoDoubleFunctor.diagIsoOfFstEqSnd
    (StrictPseudoDoubleFunctor.ext_toPseudo
      ((PseudoDoubleFunctor.subsingletonToTerminal
        (terminal.{u, w, x} × terminal.{u, w, x})).elim _ _))

@[simp]
theorem diagTerminalIso_hom :
    diagTerminalIso.{u, w, x}.hom = StrictPseudoDoubleFunctor.diag terminal.{u, w, x} :=
  (rfl)

@[simp]
theorem diagTerminalIso_inv :
    diagTerminalIso.{u, w, x}.inv =
      StrictPseudoDoubleFunctor.fst terminal.{u, w, x} terminal.{u, w, x} :=
  (rfl)

/-- The adjoint equivalence in {name}`DblCat` induced by {name}`diagTerminalIso`. -/
-- Exposed so `hom` and `inv` reduce to `diag` and `fst` in the induced adjunctions.
@[expose] def diagTerminalEquivalence :
    Bicategory.Equivalence terminal.{u, w, x} (prod terminal.{u, w, x} terminal.{u, w, x}) :=
  diagTerminalIso.toDoubleEquivalence

@[simp]
theorem diagTerminalEquivalence_hom :
    diagTerminalEquivalence.{u, w, x}.hom = diag terminal.{u, w, x} := (rfl)

@[simp]
theorem diagTerminalEquivalence_inv :
    diagTerminalEquivalence.{u, w, x}.inv = fst terminal.{u, w, x} terminal.{u, w, x} := (rfl)

/-- Composing {lean}`fst terminal terminal` with {lean}`diag terminal` is the identity on
{lean}`prod terminal terminal`. -/
theorem fst_comp_diag_terminal :
    fst terminal.{u, w, x} terminal.{u, w, x} ≫ diag terminal.{u, w, x} =
      𝟙 (prod terminal.{u, w, x} terminal.{u, w, x}) :=
  StrictPseudoDoubleFunctor.toPseudoDoubleFunctor_comp_eq_id
    diagTerminalIso.{u, w, x}.inv_hom_id

/-- {lean}`fst terminal terminal` is right adjoint to {lean}`diag terminal` in {name}`DblCat`. -/
def diagTerminalRightAdj :
    diag terminal.{u, w, x} ⊣ fst terminal.{u, w, x} terminal.{u, w, x} :=
  diagTerminalEquivalence.adj

@[simp]
theorem diagTerminalRightAdj_unit :
    diagTerminalRightAdj.{u, w, x}.unit =
      eqToHom (diag_comp_fst terminal.{u, w, x}).symm := by
  simp only [diagTerminalRightAdj, diagTerminalEquivalence,
    Bicategory.Equivalence.adj_unit, PseudoDoubleIso.toDoubleEquivalence_unit, eqToIso.hom]
  -- Both sides are `eqToHom` between definitionally equal composites.
  rfl

@[simp]
theorem diagTerminalRightAdj_counit :
    diagTerminalRightAdj.{u, w, x}.counit =
      eqToHom fst_comp_diag_terminal.{u, w, x} := by
  simp only [diagTerminalRightAdj, diagTerminalEquivalence,
    Bicategory.Equivalence.adj_counit, PseudoDoubleIso.toDoubleEquivalence_counit, eqToIso.hom]
  -- Both sides are `eqToHom` between definitionally equal composites.
  rfl

/-- {lean}`fst terminal terminal` is left adjoint to {lean}`diag terminal` in {name}`DblCat`. -/
def diagTerminalLeftAdj :
    fst terminal.{u, w, x} terminal.{u, w, x} ⊣ diag terminal.{u, w, x} :=
  diagTerminalEquivalence.symm.adj

@[simp]
theorem diagTerminalLeftAdj_unit :
    diagTerminalLeftAdj.{u, w, x}.unit =
      eqToHom fst_comp_diag_terminal.{u, w, x}.symm := by
  rw [diagTerminalLeftAdj, Bicategory.Equivalence.adj_unit, Bicategory.Equivalence.symm_unit,
    Iso.symm_hom]
  simp only [diagTerminalEquivalence, PseudoDoubleIso.toDoubleEquivalence_counit, eqToIso.inv]
  -- Both sides are `eqToHom` between definitionally equal composites.
  rfl

@[simp]
theorem diagTerminalLeftAdj_counit :
    diagTerminalLeftAdj.{u, w, x}.counit =
      eqToHom (diag_comp_fst terminal.{u, w, x}) := by
  rw [diagTerminalLeftAdj, Bicategory.Equivalence.adj_counit, Bicategory.Equivalence.symm_counit,
    Iso.symm_hom]
  simp only [diagTerminalEquivalence, PseudoDoubleIso.toDoubleEquivalence_unit, eqToIso.inv]
  -- Both sides are `eqToHom` between definitionally equal composites.
  rfl

theorem fst_terminal_eq_toTerminal :
    fst terminal.{u, w, x} terminal.{u, w, x} =
      (StrictPseudoDoubleFunctor.toTerminal
        (prod terminal.{u, w, x} terminal.{u, w, x})).toPseudoDoubleFunctor :=
  (PseudoDoubleFunctor.subsingletonToTerminal
    (prod terminal.{u, w, x} terminal.{u, w, x})).elim _ _

end DblCat

end TauCeti
