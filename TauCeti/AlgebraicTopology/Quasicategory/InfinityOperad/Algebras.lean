/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Assoc
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Functors
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Cancellation
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutative and associative algebra objects

For maps $`p : O^{\otimes} \to N(\mathrm{Fin}_*)` and $`q : C^{\otimes} \to N(\mathrm{Fin}_*)`, the
maps of $`\infty`-operads from $`p` to $`q` are the maps over $`N(\mathrm{Fin}_*)` that send the
$`p`-coCartesian edges over inert maps to $`q`-coCartesian edges. They form the full subcomplex
{forward_lean}`SSet.InfinityOperad.functors p q` of the relative functor complex. The $`O`-algebras
$`\operatorname{Alg}_O(C)` of Lurie in an $`O`-monoidal quasicategory $`C^{\otimes} \to O^{\otimes}`
are {name}`SSet.InfinityOperad.algebras`. When $`C^{\otimes}` is the base change along $`p` of a
symmetric monoidal quasicategory $`q`, {name}`SSet.InfinityOperad.algebras.isoOfIsPullback`
identifies them with {forward_lean}`SSet.InfinityOperad.functors p q`.

This file adds the commutative and associative algebra objects, their forgetful functors, and the
restriction of commutative algebra objects to associative ones. Evaluation at a color,
{forward_lean}`SSet.InfinityOperad.functors.evalColor p q x`, and the algebras in a left fibration
or an isomorphism ({name}`SSet.InfinityOperad.functors.eq_top_of_leftFibration`,
{name}`SSet.InfinityOperad.functors.isTerminalOfIsIso`) are stated for arbitrary maps of
$`\infty`-operads in {module}`TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Functors`.

* {forward_lean}`SSet.InfinityOperad.commAlgebras q`: the commutative algebra objects
  $`\operatorname{CAlg}(C)` of $`q`, the algebras over the identity of $`N(\mathrm{Fin}_*)`, the
  commutative $`\infty`-operad. It is the full subcomplex of the sections
  {forward_lean}`SSet.coherentSections q` on the sections that send every edge over an inert map to
  a $`q`-coCartesian edge ({forward}`SSet.InfinityOperad.commAlgebras_eq_fullEnhancedSubcategory`),
  and it contains the coCartesian sections
  ({forward}`SSet.InfinityOperad.coCartesianSections_le_commAlgebras`). It is a quasicategory when
  $`q` is an inner fibration.
* {forward_lean}`SSet.InfinityOperad.commAlgebras.forget q`: the forgetful functor
  $`\operatorname{CAlg}(C) \to C`, evaluation at the unique color $`\langle1\rangle` of the
  commutative $`\infty`-operad.
* {forward_lean}`SSet.InfinityOperad.commAlgebras.restrict q g`: for any
  $`g : O^{\otimes} \to N(\mathrm{Fin}_*)`, the restriction
  $`\operatorname{CAlg}(C) \to \operatorname{Fun}_{N(\mathrm{Fin}_*)}(O^{\otimes}, C^{\otimes})` of
  commutative algebra objects to maps of $`\infty`-operads from $`g` to $`q`, precomposition with
  $`g`. Through {name}`SSet.InfinityOperad.algebras.ofIsPullback` it gives the $`O`-algebras
  underlying commutative algebra objects.
* {forward_lean}`SSet.InfinityOperad.assocAlgebras p`: the associative algebra objects
  $`\operatorname{Alg}(C)` of a monoidal quasicategory
  $`p : C^{\otimes} \to N(\mathrm{Assoc}^{\otimes})`, the algebras over the associative
  $`\infty`-operad in the sense of {name}`SSet.InfinityOperad.algebras`: the sections of $`p`
  sending every edge over an inert map to a $`p`-coCartesian edge
  ({forward}`SSet.InfinityOperad.mem_assocAlgebras_obj₀_iff`).
* {forward_lean}`SSet.InfinityOperad.assocAlgebras.forget p`: the forgetful functor
  $`\operatorname{Alg}(C) \to C`, evaluation at the unique color $`\langle1\rangle` of the
  associative $`\infty`-operad.
* {forward}`SSet.InfinityOperad.commAlgebras.toAssocAlgebras` applied to a pullback square
  $`\mathit{sq}`: for the base change $`p` of $`q` along
  $`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{Fin}_*)`, which is the underlying monoidal
  quasicategory of $`q` when $`q` is symmetric monoidal
  ({name (scope := "TauCeti.AlgebraicTopology.Quasicategory.Monoidal")}`SSet.SymmetricMonoidal.monoidalQuasicategory_of_isPullback`),
  the map $`\operatorname{CAlg}(C) \to \operatorname{Alg}(C)`:
  {forward}`SSet.InfinityOperad.commAlgebras.restrict` along
  $`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{Fin}_*)` followed by
  {name}`SSet.InfinityOperad.algebras.ofIsPullback`. On universal families it is restriction along
  $`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{Fin}_*)`
  ({forward}`SSet.InfinityOperad.commAlgebras.homEquiv_toAssocAlgebras_ι_coe_comp`), so it commutes
  with the two forgetful functors
  ({forward}`SSet.InfinityOperad.commAlgebras.toAssocAlgebras_comp_forget_ι`).

The commutative algebra object of a commutative monoid object of a symmetric monoidal category is
in {module -checked}`TauCeti.CategoryTheory.CategoryOfOperators.CommMon.Quasicategory`.

## References

* J. Lurie, _Higher Algebra_, Definition 2.1.3.1, Example 2.1.3.5 and Definition 4.1.3.16.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TauCeti Opposite Simplicial

universe u

namespace SSet.InfinityOperad

variable {Y : SSet.{u}} (q : Y ⟶ nerve FinPointed.{u})

/-- *The commutative algebra objects* $`\operatorname{CAlg}(C)` of
$`q : C^{\otimes} \to N(\mathrm{Fin}_*)`: the algebras over the commutative $`\infty`-operad, the
identity of $`N(\mathrm{Fin}_*)`. They are sections of {lean}`q`; see
{forward}`SSet.InfinityOperad.commAlgebras_eq_fullEnhancedSubcategory`. -/
abbrev commAlgebras : (coherentSections q : SSet).Subcomplex :=
  functors (𝟙 (nerve FinPointed.{u})) q

/-- The commutative algebra objects are the full subcomplex of the sections of {lean}`q` on the
sections that send every edge over an inert map to a {lean}`q`-coCartesian edge. -/
lemma commAlgebras_eq_fullEnhancedSubcategory :
    commAlgebras q = (coherentSections q : SSet).fullEnhancedSubcategory fun s ↦
      ∀ ⦃x y : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge x y), FinPointed.inert e.edge.hom →
        (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian q := by
  rw [commAlgebras, functors_eq_fullEnhancedSubcategory]
  congr 1
  funext s
  -- Every edge is coCartesian for the identity, and the identity does not move edges.
  refine propext ⟨fun h x y e hi ↦ h e (Edge.isCoCartesian_of_isIso _ _) (by simpa using hi),
    fun h x y e _ hi ↦ h e (by simpa using hi)⟩

variable {q} in
/-- A section of {lean}`q` is a commutative algebra object exactly when it sends every edge over an
inert map to a {lean}`q`-coCartesian edge. -/
@[simp]
lemma mem_commAlgebras_obj₀_iff (s : (coherentSections q : SSet) _⦋0⦌) :
    s ∈ (commAlgebras q).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge x y), FinPointed.inert e.edge.hom →
        (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian q := by
  rw [commAlgebras_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_zero_iff]

/-- The commutative algebra objects are the algebras over the commutative $`\infty`-operad. -/
lemma algebras_id_eq_commAlgebras : algebras (𝟙 (nerve FinPointed.{u})) q = commAlgebras q :=
  (rfl)

/-- Every coCartesian section of {lean}`q` is a commutative algebra object. -/
lemma coCartesianSections_le_commAlgebras : coCartesianSections q ≤ commAlgebras q := by
  simpa only [coCartesianFunctors_id_left] using functors.coCartesianFunctors_le (𝟙 _) q

namespace commAlgebras

/-- *The forgetful functor* $`\operatorname{CAlg}(C) \to C` from the commutative algebra objects of
{lean}`q` to the fiber of {lean}`q` over $`\langle1\rangle`: evaluation at the unique color
$`\langle1\rangle` of the commutative $`\infty`-operad. -/
noncomputable def forget : (commAlgebras q : SSet) ⟶ fiber q (FinPointed.mk 1).vertex :=
  functors.evalColor (𝟙 _) q (fiber.basePoint (𝟙 _) rfl)

/-- The forgetful functor is evaluation at the color $`\langle1\rangle`. -/
lemma forget_def :
    forget q = functors.evalColor (𝟙 _) q (fiber.basePoint (𝟙 _) rfl) :=
  (rfl)

variable {q} in
/-- The underlying object of a commutative algebra object is its value at $`\langle1\rangle`. -/
@[simp]
lemma coe_forget_app (A : (commAlgebras q : SSet) _⦋0⦌) :
    dsimp% ((forget q).app _ A).val =
      (functors.obj₀Equiv A).hom.app _ (FinPointed.mk 1).vertex := by
  rw [forget_def, functors.obj₀Equiv_apply_hom, ← functorsOver.obj₀Equiv_apply_hom]
  exact functorsOver.coe_evalVertex_basePoint_app _ A

/-- The forgetful functor restricts the uncurried universal family of commutative algebra objects
to $`\{\langle 1\rangle\}`. -/
@[reassoc]
lemma forget_ι :
    forget q ≫ (fiber q _).ι =
      lift (const (FinPointed.mk 1).vertex) (𝟙 _) ≫
        (ihomOver.homEquiv (commAlgebras q).ι).val :=
  functorsOver.evalVertex_basePoint_ι _

variable {O : SSet.{u}} (g : O ⟶ nerve FinPointed.{u})

/-- *Restriction of commutative algebra objects* along $`g : O^{\otimes} \to N(\mathrm{Fin}_*)`:
precomposing a commutative algebra object, a section $`N(\mathrm{Fin}_*) \to C^{\otimes}` of
{lean}`q`, with {lean}`g` gives a map of $`\infty`-operads from {lean}`g` to {lean}`q`, which sends
every edge over an inert map to a {lean}`q`-coCartesian edge. -/
noncomputable def restrict : (commAlgebras q : SSet) ⟶ functors g q :=
  Subcomplex.lift ((commAlgebras q).ι ≫ ihomOver.pre g) ((functors.range_le_iff _).2 fun A ↦
    ⟨(Hom.toBase g).comp (functors.obj₀Equiv A), by
      rw [Hom.comp_hom, Hom.toBase_hom, functors.obj₀Equiv_apply_hom, NatTrans.comp_app,
        ConcreteCategory.comp_apply]
      exact (ihomOver.obj₀Equiv_pre_app_coe g A.val).symm⟩)

/-- Restriction of commutative algebra objects is restriction of relative functors along {lean}`g`.
-/
@[reassoc (attr := simp)]
lemma restrict_ι : restrict q g ≫ (functors g q).ι = (commAlgebras q).ι ≫ ihomOver.pre g :=
  Subcomplex.lift_ι _ _

/-- Under the universal property, restriction along {lean}`g` precomposes the uncurried universal
family of commutative algebra objects with {lean}`g`. -/
lemma homEquiv_restrict_ι_coe :
    (ihomOver.homEquiv (restrict q g ≫ (functors g q).ι)).val =
      g ▷ _ ≫ (ihomOver.homEquiv (commAlgebras q).ι).val := by
  rw [restrict_ι]
  exact ihomOver.homEquiv_comp_pre_coe (f := 𝟙 _) _ g

variable {q} in
/-- On vertices, the restriction of a commutative algebra object {lean}`A` along {lean}`g` is the
composite of the map of $`\infty`-operads $`g \to N(\mathrm{Fin}_*)` with {lean}`A`. -/
@[simp]
lemma obj₀Equiv_restrict_app (A : (commAlgebras q : SSet) _⦋0⦌) :
    dsimp% functors.obj₀Equiv ((restrict q g).app _ A) =
      (Hom.toBase g).comp (functors.obj₀Equiv A) :=
  Hom.ext (by
    rw [Hom.comp_hom, Hom.toBase_hom, functors.obj₀Equiv_apply_hom, functors.obj₀Equiv_apply_hom,
      restrict, Subcomplex.lift_app_coe, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact ihomOver.obj₀Equiv_pre_app_coe g A.val)

end commAlgebras

/-! ### Associative algebra objects -/

section Assoc

variable {X : SSet.{u}} (p : X ⟶ nerve Assoc.{u})

/-- *The associative algebra objects* $`\operatorname{Alg}(C)` of
$`p : C^{\otimes} \to N(\mathrm{Assoc}^{\otimes})`, for instance of a monoidal quasicategory: the
algebras over the associative $`\infty`-operad. They are sections of {lean}`p`; see
{forward}`SSet.InfinityOperad.mem_assocAlgebras_obj₀_iff`. -/
abbrev assocAlgebras : (coherentSections p : SSet).Subcomplex :=
  algebras.{u} (nerveMap Assoc.toFinPointed.{u}) p

variable {p} in
/-- For an inner fibration {lean}`p`, a section of {lean}`p` is an associative algebra object
exactly when it sends every edge over an inert map to a {lean}`p`-coCartesian edge. -/
@[simp]
lemma mem_assocAlgebras_obj₀_iff [InnerFibration p] (s : (coherentSections p : SSet) _⦋0⦌) :
    s ∈ (assocAlgebras p).obj (op ⦋0⦌) ↔
      ∀ ⦃x y : (nerve Assoc.{u}) _⦋0⦌⦄ (e : Edge x y),
        FinPointed.inert (e.map (nerveMap Assoc.toFinPointed.{u})).edge.hom →
          (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian p := by
  rw [assocAlgebras, mem_algebras_obj₀_iff]
  refine forall₂_congr fun x y ↦ forall_congr' fun e ↦ ?_
  have hs := coherentSections.map_map_edge_obj₀Equiv s e
  refine ⟨fun h hi ↦ ?_, fun h he hi ↦ ?_⟩
  · have he := Assoc.isCoCartesian_of_inert e hi
    exact (h he hi).of_comp (he.of_edge_eq hs.symm)
  · exact (h hi).comp (he.of_edge_eq hs.symm)

namespace assocAlgebras

/-- *The forgetful functor* $`\operatorname{Alg}(C) \to C` from the associative algebra objects of
{lean}`p` to the fiber of {lean}`p` over $`\langle1\rangle`: evaluation at the unique color
$`\langle1\rangle` of the associative $`\infty`-operad. When {lean}`p` is a monoidal quasicategory,
this fiber is its underlying quasicategory $`C`. -/
noncomputable def forget :
    (assocAlgebras p : SSet) ⟶ fiber p (nerveEquiv.symm (Assoc.mk 1)) :=
  functorsOver.evalVertex.{u} (nerveMap Assoc.toFinPointed.{u}) (𝟙 _) p
    (nerveEquiv.symm (Assoc.mk 1)) (fiber.basePoint (x := nerveEquiv.symm (Assoc.mk 1)) (𝟙 _) rfl)

/-- The forgetful functor is evaluation at the color $`\langle1\rangle`. -/
lemma forget_def :
    forget p = functorsOver.evalVertex.{u} (nerveMap Assoc.toFinPointed.{u}) (𝟙 _) p
      (nerveEquiv.symm (Assoc.mk 1))
      (fiber.basePoint (x := nerveEquiv.symm (Assoc.mk 1)) (𝟙 _) rfl) :=
  (rfl)

variable {p} in
/-- The underlying object of an associative algebra object is its value at $`\langle1\rangle`. -/
@[simp]
lemma coe_forget_app (A : (assocAlgebras p : SSet) _⦋0⦌) :
    dsimp% ((forget p).app _ A).val =
      (functorsOver.obj₀Equiv A).hom.app (op ⦋0⦌) (nerveEquiv.symm (Assoc.mk 1)) := by
  rw [forget_def]
  exact functorsOver.coe_evalVertex_basePoint_app _ A

/-- The forgetful functor restricts the uncurried universal family of associative algebra objects
to $`\{\langle 1\rangle\}`. -/
@[reassoc]
lemma forget_ι :
    forget p ≫ (fiber p _).ι =
      lift (const (nerveEquiv.symm (Assoc.mk 1) : (nerve Assoc.{u}) _⦋0⦌)) (𝟙 _) ≫
        (ihomOver.homEquiv (assocAlgebras p).ι).val :=
  functorsOver.evalVertex_basePoint_ι _

end assocAlgebras

/-! ### From commutative to associative algebra objects -/

namespace commAlgebras

variable {X Y : SSet.{u}} {q : Y ⟶ nerve FinPointed.{u}} {t : X ⟶ Y} {p : X ⟶ nerve Assoc.{u}}
  (sq : IsPullback t p q (nerveMap Assoc.toFinPointed.{u}))

/-- *The associative algebra object underlying a commutative one.* For the base change {lean}`p` of
$`q : C^{\otimes} \to N(\mathrm{Fin}_*)` along $`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{Fin}_*)`,
which is the underlying monoidal quasicategory of {lean}`q` when {lean}`q` is symmetric monoidal,
the map $`\operatorname{CAlg}(C) \to \operatorname{Alg}(C)` restricting a commutative algebra object
along $`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{Fin}_*)` and lifting the restriction to
$`C^{\otimes} \times_{N(\mathrm{Fin}_*)} N(\mathrm{Assoc}^{\otimes})`. -/
noncomputable def toAssocAlgebras :
    (commAlgebras q : SSet) ⟶ assocAlgebras p :=
  restrict q (nerveMap Assoc.toFinPointed.{u}) ≫ algebras.ofIsPullback sq

/-- The restriction to associative algebra objects is the restriction along
$`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{Fin}_*)` followed by the identification of maps of
$`\infty`-operads into {lean}`q` with algebras in its base change. -/
lemma toAssocAlgebras_def :
    toAssocAlgebras sq =
      restrict q (nerveMap Assoc.toFinPointed.{u}) ≫ algebras.ofIsPullback sq :=
  (rfl)

/-- On vertices, the associative algebra object underlying a commutative algebra object {lean}`A`
lifts the restriction of {lean}`A` along $`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{Fin}_*)`. -/
lemma obj₀Equiv_toAssocAlgebras_app_hom_comp (A : (commAlgebras q : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((toAssocAlgebras sq).app _ A)).hom ≫ t =
      nerveMap Assoc.toFinPointed.{u} ≫ (functors.obj₀Equiv A).hom := by
  rw [toAssocAlgebras_def, NatTrans.comp_app, ConcreteCategory.comp_apply,
    algebras.obj₀Equiv_ofIsPullback_app_hom_comp, functorsOver.obj₀Equiv_apply_hom,
    ← functors.obj₀Equiv_apply_hom, obj₀Equiv_restrict_app, Hom.comp_hom, Hom.toBase_hom]

/-- Under the universal property, the associative algebra objects underlying the universal family of
commutative algebra objects, followed by the projection
$`C^{\otimes} \times_{N(\mathrm{Fin}_*)} N(\mathrm{Assoc}^{\otimes}) \to C^{\otimes}`, are its
restriction along $`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{Fin}_*)`. -/
lemma homEquiv_toAssocAlgebras_ι_coe_comp :
    (ihomOver.homEquiv (toAssocAlgebras sq ≫ (assocAlgebras p).ι)).val ≫ t =
      nerveMap Assoc.toFinPointed.{u} ▷ _ ≫ (ihomOver.homEquiv (commAlgebras q).ι).val := by
  rw [toAssocAlgebras_def, Category.assoc, algebras.homEquiv_comp_ofIsPullback_ι_coe_comp,
    homEquiv_restrict_ι_coe]

/-- *The restriction to associative algebra objects commutes with the forgetful functors*: the
underlying object of the associative algebra object of $`A` is the underlying object of $`A`,
through the projection
$`C^{\otimes} \times_{N(\mathrm{Fin}_*)} N(\mathrm{Assoc}^{\otimes}) \to C^{\otimes}`. -/
@[reassoc]
lemma toAssocAlgebras_comp_forget_ι :
    toAssocAlgebras sq ≫ assocAlgebras.forget p ≫ (fiber p _).ι ≫ t =
      forget q ≫ (fiber q _).ι := by
  -- The vertex `⟨1⟩` of `N(Assoc^⊗)` is written `nerveEquiv.symm (Assoc.mk 1)`, whose type is the
  -- vertices of the nerve only up to unfolding; name it `v` to rewrite with it.
  obtain ⟨v, hv⟩ : ∃ v : (nerve Assoc.{u}) _⦋0⦌, v = nerveEquiv.symm (Assoc.mk 1) := ⟨_, rfl⟩
  have h : lift (const v) (toAssocAlgebras sq) =
      lift (const v) (𝟙 _) ≫ _ ◁ toAssocAlgebras sq := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [assocAlgebras.forget_ι_assoc, ← hv, forget_ι, comp_lift_assoc, comp_const, Category.comp_id,
    h, Category.assoc, ← Category.assoc (_ ◁ _), ← ihomOver.homEquiv_comp_coe,
    homEquiv_toAssocAlgebras_ι_coe_comp, lift_whiskerRight_assoc, const_comp, hv,
    nerveMap_app_nerveEquiv_symm, Assoc.toFinPointed_obj]

end commAlgebras

end Assoc

end SSet.InfinityOperad
