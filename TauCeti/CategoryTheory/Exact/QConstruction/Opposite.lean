/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# The Q-construction of the opposite exact category

The inflations of the opposite exact structure $`E^{\mathrm{op}}` are the opposites of the
deflations of $`E`, and its deflations are the opposites of the inflations of $`E`. Consequently a
span $`X \twoheadleftarrow M \rightarrowtail Y` of $`E^{\mathrm{op}}` is a cospan
$`X \rightarrowtail M \twoheadleftarrow Y` of $`E`. Pushing a span of $`E` out to a cospan, and
pulling a cospan of $`E` back to a span, interchanges admissible subobjects and admissible quotient
objects. This file shows that it identifies Quillen's Q-construction of $`E^{\mathrm{op}}` with that
of $`E`: the two categories are isomorphic, by functors which are the identity on objects and do not
reverse the direction of morphisms.

Both functors are built with the universal property of the Q-construction,
{name}`TauCeti.ExactStructure.QConstruction.lift`. The Q-morphism of an inflation $`i` of $`E` goes
to the reversed Q-morphism of the deflation $`\operatorname{op}(i)` of $`E^{\mathrm{op}}`, and the
reversed Q-morphism of a deflation $`p` of $`E` goes to the Q-morphism of the inflation
$`\operatorname{op}(p)` of $`E^{\mathrm{op}}`. A bicartesian square of $`E` becomes a bicartesian
square of $`E^{\mathrm{op}}` with the roles of its sides exchanged, which gives the relations of the
universal property.

## Main definitions

* {forward}`TauCeti.ExactStructure.QConstruction.opFunctor`: the functor
  $`Q(E) \to Q(E^{\mathrm{op}})`.
* {forward}`TauCeti.ExactStructure.QConstruction.unopFunctor`: the functor
  $`Q(E^{\mathrm{op}}) \to Q(E)`.
* {forward}`TauCeti.ExactStructure.QConstruction.opIsoCat`: the isomorphism of categories
  $`Q(E) \cong Q(E^{\mathrm{op}})` they form.
* {forward}`TauCeti.ExactStructure.QConstruction.opEquiv`: the underlying equivalence
  $`Q(E) \simeq Q(E^{\mathrm{op}})`.

## Main results

* {forward}`TauCeti.ExactStructure.QConstruction.opFunctor_comp_unopFunctor` and
  {forward}`TauCeti.ExactStructure.QConstruction.unopFunctor_comp_opFunctor`: the two functors are
  mutually inverse on the nose, so $`Q(E)` and $`Q(E^{\mathrm{op}})` are isomorphic categories.
* {forward}`TauCeti.ExactStructure.QConstruction.opFunctor_map_homMk`: the image of the Q-morphism
  of a span $`X \twoheadleftarrow M \rightarrowtail Y` is represented by the opposite of any pushout
  cospan $`X \rightarrowtail P \twoheadleftarrow Y` of it.
* {forward}`TauCeti.ExactStructure.QConstruction.unopFunctor_map_homMk`: dually, the image of a
  Q-morphism of $`E^{\mathrm{op}}` is represented by any pullback span of the underlying cospan of
  $`E`.
* {forward}`TauCeti.ExactStructure.QConstruction.opFunctor_comp_map` and
  {forward}`TauCeti.ExactStructure.QConstruction.unopFunctor_comp_map`: the identification commutes
  with the functors induced by conflation-exact functors.

## References

* Daniel Quillen, _Higher algebraic K-theory: I_, in _Algebraic K-theory I_, Lecture Notes in
  Mathematics *341* (1973), 85--147, §2, pp. 99--104.
* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter IV,
  Definition 6.1, p. IV.53, and Elementary properties 6.4, pp. IV.55--IV.56.
-/

public section

namespace TauCeti

open _root_.CategoryTheory Limits

universe v v' u u'

namespace ExactStructure.QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- The functor $`Q(E) \to Q(E^{\mathrm{op}})`, sending {lean}`fun X : C => mk E X` to
{lean}`fun X : C => mk E.op (Opposite.op X)`. It sends the Q-morphism of an inflation $`i` to the
reversed Q-morphism of the deflation $`\operatorname{op}(i)` of {lean}`E.op`, and the reversed
Q-morphism of a deflation $`p` to the Q-morphism of the inflation $`\operatorname{op}(p)` of
{lean}`E.op`. -/
-- Exposed, like `TauCeti.ExactStructure.QConstruction.map`, so that `(opFunctor E).obj (mk E X)`
-- reduces to `mk E.op (Opposite.op X)`: the statements below about its values on morphisms
-- need this to elaborate.
@[expose] noncomputable def opFunctor : E.QConstruction ⥤ E.op.QConstruction :=
  lift
    { obj X := mk E.op (Opposite.op X)
      mapInflation i hi := ofDeflation i.op ((E.op_isDeflation_iff i.op).2 hi)
      mapDeflation p hp := ofInflation p.op ((E.op_isInflation_iff p.op).2 hp)
      mapInflation_id X := ofDeflation_id (E := E.op) (Opposite.op X)
      mapInflation_comp i j hi hj := by
        rw [← ofDeflation_comp, ofDeflation_inj, op_comp]
      mapDeflation_id X := ofInflation_id (E := E.op) (Opposite.op X)
      mapDeflation_comp p q hp hq := by
        rw [← ofInflation_comp, ofInflation_inj, op_comp]
      mapInflation_comp_mapDeflation hp hj _ _ sq :=
        (ofInflation_comp_ofDeflation ((E.op_isInflation_iff _).2 hp)
          ((E.op_isDeflation_iff _).2 hj) sq.toIsPushout.op.flip).symm }

/-- The functor $`Q(E^{\mathrm{op}}) \to Q(E)`, sending {lean}`fun X : Cᵒᵖ => mk E.op X` to
{lean}`fun X : Cᵒᵖ => mk E X.unop`. It sends the Q-morphism of an inflation $`f` of {lean}`E.op` to
the reversed Q-morphism of the deflation $`\operatorname{unop}(f)` of {lean}`E`, and the reversed
Q-morphism of a deflation $`f` of {lean}`E.op` to the Q-morphism of the inflation
$`\operatorname{unop}(f)` of {lean}`E`. -/
-- Exposed for the same reason as `opFunctor`.
@[expose] noncomputable def unopFunctor : E.op.QConstruction ⥤ E.QConstruction :=
  lift
    { obj X := mk E X.unop
      mapInflation f hf := ofDeflation f.unop ((E.op_isInflation_iff f).1 hf)
      mapDeflation f hf := ofInflation f.unop ((E.op_isDeflation_iff f).1 hf)
      mapInflation_id X := ofDeflation_id X.unop
      mapInflation_comp f g hf hg := by
        rw [← ofDeflation_comp, ofDeflation_inj, unop_comp]
      mapDeflation_id X := ofInflation_id X.unop
      mapDeflation_comp f g hf hg := by
        rw [← ofInflation_comp, ofInflation_inj, unop_comp]
      mapInflation_comp_mapDeflation hp hj _ _ sq :=
        (ofInflation_comp_ofDeflation ((E.op_isDeflation_iff _).1 hp)
          ((E.op_isInflation_iff _).1 hj) sq.toIsPushout.unop.flip).symm }

/-- The functor {lean}`opFunctor E` sends {lean}`mk E X` to {lean}`mk E.op (Opposite.op X)`. -/
@[simp]
theorem opFunctor_obj_mk (X : C) : (opFunctor E).obj (mk E X) = mk E.op (Opposite.op X) :=
  rfl

/-- The functor {lean}`unopFunctor E` sends {lean}`mk E.op X` to {lean}`mk E X.unop`. -/
@[simp]
theorem unopFunctor_obj_mk (X : Cᵒᵖ) : (unopFunctor E).obj (mk E.op X) = mk E X.unop :=
  rfl

variable {E}

/-- The functor {lean}`opFunctor E` sends the Q-morphism of an inflation {lean}`i` to the reversed
Q-morphism of the deflation {lean}`i.op` of {lean}`E.op`. In particular it does not reverse the
direction of morphisms. -/
@[simp]
theorem opFunctor_map_ofInflation {X Y : C} (i : X ⟶ Y) (hi : E.IsInflation i) :
    (opFunctor E).map (ofInflation i hi) =
      ofDeflation i.op ((E.op_isDeflation_iff i.op).2 hi) :=
  lift_map_ofInflation _ i hi

/-- The functor {lean}`opFunctor E` sends the reversed Q-morphism of a deflation {lean}`p` to the
Q-morphism of the inflation {lean}`p.op` of {lean}`E.op`. -/
@[simp]
theorem opFunctor_map_ofDeflation {X Y : C} (p : X ⟶ Y) (hp : E.IsDeflation p) :
    (opFunctor E).map (ofDeflation p hp) =
      ofInflation p.op ((E.op_isInflation_iff p.op).2 hp) :=
  lift_map_ofDeflation _ p hp

/-- The functor {lean}`unopFunctor E` sends the Q-morphism of an inflation {lean}`f` of {lean}`E.op`
to the reversed Q-morphism of the deflation {lean}`f.unop` of {lean}`E`. -/
@[simp]
theorem unopFunctor_map_ofInflation {X Y : Cᵒᵖ} (f : X ⟶ Y) (hf : E.op.IsInflation f) :
    (unopFunctor E).map (ofInflation f hf) =
      ofDeflation f.unop ((E.op_isInflation_iff f).1 hf) :=
  lift_map_ofInflation _ f hf

/-- The functor {lean}`unopFunctor E` sends the reversed Q-morphism of a deflation {lean}`f` of
{lean}`E.op` to the Q-morphism of the inflation {lean}`f.unop` of {lean}`E`. -/
@[simp]
theorem unopFunctor_map_ofDeflation {X Y : Cᵒᵖ} (f : X ⟶ Y) (hf : E.op.IsDeflation f) :
    (unopFunctor E).map (ofDeflation f hf) =
      ofInflation f.unop ((E.op_isDeflation_iff f).1 hf) :=
  lift_map_ofDeflation _ f hf

/-- *Subobjects and quotient objects interchanged.* Let $`X \twoheadleftarrow M \rightarrowtail Y`
be a span with deflation leg {lean}`p` and inflation leg {lean}`i`, and let
$`X \rightarrowtail P \twoheadleftarrow Y` be a pushout of it. The functor {lean}`opFunctor E` sends
the Q-morphism of the span to the Q-morphism of the opposite span
$`\operatorname{op}(X) \twoheadleftarrow \operatorname{op}(P) \rightarrowtail \operatorname{op}(Y)`
of {lean}`E.op`. -/
theorem opFunctor_map_homMk {X Y M P : C} {p : M ⟶ X} (hp : E.IsDeflation p) {i : M ⟶ Y}
    (hi : E.IsInflation i) {i' : X ⟶ P} {p' : Y ⟶ P} (sq : IsPushout p i i' p') :
    (opFunctor E).map (homMk p hp i hi) =
      homMk i'.op
        ((E.op_isDeflation_iff i'.op).2 (E.isStableUnderCobaseChange_inflations.of_isPushout sq hi))
        p'.op ((E.op_isInflation_iff p'.op).2 (E.isDeflation_of_isPushout sq.flip hi hp)) := by
  rw [← ofDeflation_comp_ofInflation, Functor.map_comp, opFunctor_map_ofDeflation,
    opFunctor_map_ofInflation]
  -- The composite is first formed between `mk E.op (Opposite.op X)` and
  -- `mk E.op (Opposite.op Y)`, to which the objects of `opFunctor E` reduce only by unfolding.
  exact (ofInflation_comp_ofDeflation ((E.op_isInflation_iff _).2 hp)
    ((E.op_isDeflation_iff _).2 hi) sq.op.flip).trans (ofDeflation_comp_ofInflation _ _)

/-- *Quotient objects and subobjects interchanged.* Let $`X \twoheadleftarrow M \rightarrowtail Y`
be a span of {lean}`E.op`, so that its legs {lean}`f` and {lean}`g` are the opposites of an
inflation {lean}`(f.unop : X.unop ⟶ M.unop)` and a deflation {lean}`(g.unop : Y.unop ⟶ M.unop)` of
{lean}`E`, and let
$`\operatorname{unop}(X) \twoheadleftarrow P \rightarrowtail \operatorname{unop}(Y)` be a pullback
of this cospan. The functor {lean}`unopFunctor E` sends the Q-morphism of the span to the Q-morphism
of the pullback span of {lean}`E`. -/
theorem unopFunctor_map_homMk {X Y M : Cᵒᵖ} {P : C} {f : M ⟶ X} (hf : E.op.IsDeflation f)
    {g : M ⟶ Y} (hg : E.op.IsInflation g) {a : P ⟶ X.unop} {b : P ⟶ Y.unop}
    (sq : IsPullback a b f.unop g.unop) :
    (unopFunctor E).map (homMk f hf g hg) =
      homMk a (E.isStableUnderBaseChange_deflations.of_isPullback sq.flip
          ((E.op_isInflation_iff g).1 hg))
        b (E.isInflation_of_isPullback sq.flip ((E.op_isDeflation_iff f).1 hf)
          ((E.op_isInflation_iff g).1 hg)) := by
  rw [← ofDeflation_comp_ofInflation, Functor.map_comp, unopFunctor_map_ofDeflation,
    unopFunctor_map_ofInflation]
  -- The composite is first formed between `mk E X.unop` and `mk E Y.unop`, to which the objects
  -- of `unopFunctor E` reduce only by unfolding.
  exact (ofInflation_comp_ofDeflation _ _ sq).trans (ofDeflation_comp_ofInflation _ _)

variable (E)

/-- Passing to the Q-construction of the opposite exact category and back is the identity. -/
theorem opFunctor_comp_unopFunctor : opFunctor E ⋙ unopFunctor E = 𝟭 E.QConstruction :=
  Functor.ext_of_iso (mkNatIso (fun X => Iso.refl (mk E X)) (by simp) (by simp)) (fun _ => rfl)
    fun _ => rfl

/-- Passing from the Q-construction of the opposite exact category to that of the original one
and back is the identity. -/
theorem unopFunctor_comp_opFunctor : unopFunctor E ⋙ opFunctor E = 𝟭 E.op.QConstruction :=
  Functor.ext_of_iso (mkNatIso (fun X => Iso.refl (mk E.op X)) (by simp) (by simp))
    (fun _ => rfl) fun _ => rfl

/-- *The Q-construction of the opposite exact category.* The isomorphism of categories
$`Q(E) \cong Q(E^{\mathrm{op}})` formed by {lean}`opFunctor E` and {lean}`unopFunctor E`, which are
mutually inverse on the nose by {name}`opFunctor_comp_unopFunctor` and
{name}`unopFunctor_comp_opFunctor`. -/
@[expose, simps]
noncomputable def opIsoCat : IsoCat E.QConstruction E.op.QConstruction where
  functor := opFunctor E
  inverse := unopFunctor E
  unit_eq := (opFunctor_comp_unopFunctor E).symm
  counit_eq := unopFunctor_comp_opFunctor E

/-- The equivalence $`Q(E) \simeq Q(E^{\mathrm{op}})` underlying the isomorphism of categories
{lean}`opIsoCat E`. -/
@[expose, simps! functor inverse]
noncomputable def opEquiv : E.QConstruction ≌ E.op.QConstruction :=
  (opIsoCat E).toEquivalence

section Map

variable {E} {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]
  (hF : E.IsConflationExact E' F)

/-- The identification of $`Q(E)` with $`Q(E^{\mathrm{op}})` commutes with the functors induced by a
conflation-exact functor {lean}`F` and its opposite. -/
theorem opFunctor_comp_map : opFunctor E ⋙ map hF.op = map hF ⋙ opFunctor E' :=
  Functor.ext_of_iso
    (mkNatIso (fun X => Iso.refl (mk E'.op (Opposite.op (F.obj X)))) (by simp) (by simp))
    (fun _ => rfl) fun _ => rfl

/-- The identification of $`Q(E^{\mathrm{op}})` with $`Q(E)` commutes with the functors induced by a
conflation-exact functor {lean}`F` and its opposite. -/
theorem unopFunctor_comp_map : unopFunctor E ⋙ map hF = map hF.op ⋙ unopFunctor E' :=
  Functor.ext_of_iso
    (mkNatIso (fun X => Iso.refl (mk E' (F.obj X.unop))) (by simp) (by simp))
    (fun _ => rfl) fun _ => rfl

end Map

end ExactStructure.QConstruction

end TauCeti
