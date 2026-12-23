/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.CoCartesianFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebras over an $`\infty`-operad in an $`O`-monoidal quasicategory

Let $`q \colon O^{\otimes} \to N(\mathrm{Fin}_*)` be an $`\infty`-operad,
$`p' \colon C^{\otimes} \to O^{\otimes}` an $`O`-monoidal quasicategory
({forward_lean}`SSet.OperadicCoCartesianFibration q p'`) and
$`p \colon O'^{\otimes} \to O^{\otimes}` a map of $`\infty`-operads. The $`O'`-algebras in $`C`
are the maps of $`\infty`-operads $`O'^{\otimes} \to C^{\otimes}` over $`O^{\otimes}`
({forward_lean}`SSet.InfinityOperad.HomOver q p p'`): the maps over $`O^{\otimes}` sending the
$`(p \gg q)`-coCartesian edges over inert maps of finite pointed sets to $`(p' \gg q)`-coCartesian
edges. They span the full subcomplex {forward_lean}`SSet.InfinityOperad.functorsOver q p p'` of the
relative functor complex $`\operatorname{Fun}_{O^{\otimes}}(O'^{\otimes}, C^{\otimes})`, which is a
quasicategory when $`p'` is an inner fibration. For $`p` the identity of $`O^{\otimes}` these are
the $`O`-algebras $`\operatorname{Alg}_O(C)` ({forward_lean}`SSet.InfinityOperad.algebras q p'`),
the sections of $`p'` sending inert edges to inert edges. For $`q` the identity of
$`N(\mathrm{Fin}_*)`, the commutative $`\infty`-operad, {forward}`SSet.InfinityOperad.functorsOver`
for the identity of $`N(\mathrm{Fin}_*)`, $`p` and $`p'` is the complex of maps of $`\infty`-operads
over $`N(\mathrm{Fin}_*)`, which is
{name (scope := "TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Functors")}`SSet.InfinityOperad.functors`
of $`p` and $`p'` in
{module -checked}`TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Functors`. When
$`C^{\otimes}` is the base change along $`q` of a symmetric monoidal quasicategory $`D^{\otimes}`,
the $`O`-algebras in $`C` are the maps of $`\infty`-operads from $`O^{\otimes}` to $`D^{\otimes}`
({forward}`SSet.InfinityOperad.algebras.isoOfIsPullback`).

## Main definitions

* {forward_lean}`SSet.InfinityOperad.functorsOver q p p'`: the algebras over $`p` in $`p'`, with the
  bijection {forward}`SSet.InfinityOperad.functorsOver.obj₀Equiv` of its vertices with
  {forward_lean (ns := SSet.InfinityOperad.algebras)}`HomOver q p p'`.
* {forward_lean}`SSet.InfinityOperad.functorsOver.evalVertex q p p' b x`: evaluation at a vertex
  $`x` of $`O'^{\otimes}` over $`b`, a map to the fibre of $`p'` over $`b`. For a colour $`x`, a
  vertex over $`\langle1\rangle`, it is evaluation of algebras at that colour.
* {forward_lean}`SSet.InfinityOperad.functorsOver.id q p`: the identity of $`O'^{\otimes}`, a vertex
  of the complex for $`p' = p`.
* {forward_lean}`SSet.InfinityOperad.algebras q p'`: the $`O`-algebras in $`C`.
* {forward}`SSet.InfinityOperad.algebras.isoOfIsPullback`: when $`p'` is the pullback along $`q` of
  a coCartesian fibration $`r \colon D^{\otimes} \to N(\mathrm{Fin}_*)`, for instance a symmetric
  monoidal quasicategory, the $`O`-algebras in $`p'` are the maps of $`\infty`-operads from $`q` to
  $`r`: the base change {name}`SSet.ihomOver.isoOfIsPullback` restricted to them
  ({forward}`SSet.InfinityOperad.algebras.preimage_isoOfIsPullback_inv`), with vertex formulas for
  both directions.
* {forward}`SSet.InfinityOperad.algebras.ofIsPullback`: for a pullback $`p'` along $`q` of any
  $`r \colon D^{\otimes} \to N(\mathrm{Fin}_*)`, the lift of maps of $`\infty`-operads from $`q` to
  $`r` to $`O`-algebras in $`p'`; for a coCartesian fibration $`r` it is the inverse of
  {forward}`SSet.InfinityOperad.algebras.isoOfIsPullback`
  ({forward}`SSet.InfinityOperad.algebras.isoOfIsPullback_inv`).

## Main results

* {forward}`SSet.InfinityOperad.functorsOver.isTerminalOfIsIso`: when $`p` is a map of
  $`\infty`-operads, the algebras over $`p` in the terminal $`O`-monoidal quasicategory form a
  terminal simplicial set.

## References

* J. Lurie, _Higher Algebra_, Definition 2.1.2.7 and Definition 2.1.3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed TauCeti
  Opposite Simplicial

universe u

namespace SSet

namespace InfinityOperad

variable {O X Y : SSet.{u}} (q : O ⟶ nerve FinPointed.{u}) (p : X ⟶ O) (p' : Y ⟶ O)

/-- *The algebras over an $`\infty`-operad in an {lean}`O`-monoidal quasicategory.* For maps
$`p \colon O'^{\otimes} \to O^{\otimes}` and $`p' \colon C^{\otimes} \to O^{\otimes}` over
$`q \colon O^{\otimes} \to N(\mathrm{Fin}_*)`, the full subcomplex of the relative functor complex
$`\operatorname{Fun}_{O^{\otimes}}(O'^{\otimes}, C^{\otimes})` on the maps over $`O^{\otimes}`
sending the $`(p \gg q)`-coCartesian edges over inert maps to $`(p' \gg q)`-coCartesian edges, the
maps of $`\infty`-operads over $`O^{\otimes}`.
-/
def functorsOver : (ihomOver p' p : SSet).Subcomplex :=
  (ihomOver p' p : SSet).fullEnhancedSubcategory fun f ↦
    ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
      FinPointed.inert (e.map (p ≫ q)).edge.hom →
        (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian (p' ≫ q)

/-- The full-subcategory presentation of the algebras over {lean}`p` in {lean}`p'`. -/
lemma functorsOver_eq_fullEnhancedSubcategory :
    functorsOver q p p' = (ihomOver p' p : SSet).fullEnhancedSubcategory fun f ↦
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
        FinPointed.inert (e.map (p ≫ q)).edge.hom →
          (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian (p' ≫ q) :=
  (rfl)

namespace functorsOver

variable {q p p'}

/-- A vertex lies in the subcomplex exactly when the relative map is a map of $`\infty`-operads. -/
@[simp]
lemma mem_obj₀_iff (f : (ihomOver p' p : SSet) _⦋0⦌) :
    f ∈ (functorsOver q p p').obj (op ⦋0⦌) ↔
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
        FinPointed.inert (e.map (p ≫ q)).edge.hom →
          (e.map (ihomOver.obj₀Equiv f).val).IsCoCartesian (p' ≫ q) := by
  rw [functorsOver_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_zero_iff]

/-- An arbitrary simplex lies in the subcomplex exactly when each of its vertices is a map of
$`\infty`-operads. -/
@[simp low]
lemma mem_obj_iff {n : ℕ} (f : (ihomOver p' p : SSet) _⦋n⦌) :
    f ∈ (functorsOver q p p').obj (op ⦋n⦌) ↔
      ∀ (i : Fin (n + 1)) ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
        FinPointed.inert (e.map (p ≫ q)).edge.hom →
        (e.map (ihomOver.obj₀Equiv ((ihomOver p' p : SSet).map
          (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op f)).val).IsCoCartesian (p' ≫ q) := by
  rw [functorsOver_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_iff_forall_fin]

/-- The vertices are the maps of $`\infty`-operads over $`O^{\otimes}`. -/
def obj₀Equiv : (functorsOver q p p' : SSet) _⦋0⦌ ≃ HomOver q p p' where
  toFun f := ⟨_, (ihomOver.obj₀Equiv f.val).property,
    fun e he hi ↦ (mem_obj₀_iff f.val).1 f.property e he hi⟩
  invFun F := ⟨ihomOver.obj₀Equiv.symm ⟨F.hom, F.hom_comp⟩, (mem_obj₀_iff _).2 (by
    rw [Equiv.apply_symm_apply]
    exact fun _ _ e ↦ F.isCoCartesian_map e)⟩
  left_inv f := Subtype.ext (ihomOver.obj₀Equiv.symm_apply_apply _)
  right_inv F := HomOver.ext (congrArg Subtype.val
    (ihomOver.obj₀Equiv.apply_symm_apply ⟨F.hom, F.hom_comp⟩))

@[simp]
lemma obj₀Equiv_apply_hom (f : (functorsOver q p p' : SSet) _⦋0⦌) :
    dsimp% (obj₀Equiv f).hom = (ihomOver.obj₀Equiv f.val).val := by
  unfold obj₀Equiv
  rfl

@[simp]
lemma obj₀Equiv_symm_val (F : HomOver q p p') :
    dsimp% (obj₀Equiv.symm F).val = ihomOver.obj₀Equiv.symm ⟨F.hom, F.hom_comp⟩ := by
  unfold obj₀Equiv
  rfl

/-- A family of relative functors factors through the algebras exactly when each of its vertices
is the underlying map of a map of $`\infty`-operads over $`O^{\otimes}`. -/
lemma range_le_iff {P : SSet.{u}} (f : P ⟶ ihomOver p' p) :
    Subcomplex.range f ≤ functorsOver q p p' ↔
      ∀ a : P _⦋0⦌, ∃ F : HomOver q p p', F.hom = (ihomOver.obj₀Equiv (f.app _ a)).val := by
  constructor
  · intro h a
    exact ⟨obj₀Equiv ((Subcomplex.lift f h).app _ a), by
      rw [obj₀Equiv_apply_hom, Subcomplex.lift_app_coe]⟩
  · intro h
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ?_
    obtain ⟨F, hF⟩ := h a
    rw [← hF]
    exact fun _ _ e ↦ F.isCoCartesian_map e

instance isFullyFaithful_ι : IsFullyFaithful (functorsOver q p p').ι :=
  inferInstanceAs (IsFullyFaithful ((ihomOver p' p : SSet).fullEnhancedSubcategory _).ι)

instance innerFibration_ι : InnerFibration (functorsOver q p p').ι :=
  inferInstanceAs (InnerFibration ((ihomOver p' p : SSet).fullEnhancedSubcategory _).ι)

/-- The algebras form a quasicategory, for instance when {lean}`p'` is an inner fibration. -/
instance quasicategory [Quasicategory (ihomOver p' p : SSet)] :
    Quasicategory (functorsOver q p p' : SSet) :=
  inferInstanceAs (Quasicategory ((ihomOver p' p : SSet).fullEnhancedSubcategory _ : SSet))

/-! ### The identity -/

variable (q p) in
/-- The identity of $`O'^{\otimes}`, as a vertex of the algebras over {lean}`p` in {lean}`p` itself.
-/
def id : 𝟙_ SSet.{u} ⟶ functorsOver q p p :=
  Subcomplex.lift (ihomOver.id p) ((range_le_iff _).2 fun a ↦
    ⟨HomOver.id q p, by rw [HomOver.id_hom, ihomOver.obj₀Equiv_id_app_coe]⟩)

variable (q p) in
@[reassoc (attr := simp)]
lemma id_ι : id q p ≫ (functorsOver q p p).ι = ihomOver.id p :=
  Subcomplex.lift_ι _ _

/-- On vertices, the identity is the identity map of $`\infty`-operads over $`O^{\otimes}`. -/
@[simp]
lemma obj₀Equiv_id_app (a : (𝟙_ SSet.{u}) _⦋0⦌) :
    dsimp% obj₀Equiv ((id q p).app _ a) = HomOver.id q p :=
  HomOver.ext (by
    rw [obj₀Equiv_apply_hom, HomOver.id_hom, functorsOver.id, Subcomplex.lift_app_coe,
      ihomOver.obj₀Equiv_id_app_coe])

/-! ### Evaluation at a vertex -/

variable (q p p') in
/-- *Evaluation of algebras at a vertex.* For a vertex {lean}`x` of $`O'^{\otimes}` over a vertex
{lean}`b` of $`O^{\otimes}`, the map from the algebras over {lean}`p` in {lean}`p'` to the fibre of
{lean}`p'` over {lean}`b` evaluating an algebra at {lean}`x`. When {lean}`x` lies over
$`\langle1\rangle` it is a colour of $`O'`, and this is evaluation at that colour: the value lies in
the fibre of $`C^{\otimes}` over the colour {lean}`b` of {lean}`O`. -/
noncomputable def evalVertex (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌) :
    (functorsOver q p p' : SSet) ⟶ fiber p' b :=
  (functorsOver q p p').ι ≫ ihomOver.evalFiber p p' b ≫ evalAt x _

/-- Evaluation at a vertex is the evaluation of the underlying relative functor. -/
lemma evalVertex_def (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌) :
    evalVertex q p p' b x = (functorsOver q p p').ι ≫ ihomOver.evalFiber p p' b ≫ evalAt x _ :=
  (rfl)

/-- Evaluation at {lean}`x` restricts the uncurried universal family of algebras to $`\{x\}`. -/
@[reassoc]
lemma evalVertex_ι (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌) :
    evalVertex q p p' b x ≫ (fiber p' b).ι =
      lift (const x.val) (𝟙 _) ≫ (ihomOver.homEquiv (functorsOver q p p').ι).val := by
  rw [evalVertex_def, Category.assoc, Category.assoc, ihomOver.comp_evalFiber_evalAt_ι]

/-- On vertices, evaluation at {lean}`x` evaluates the map of $`\infty`-operads at {lean}`x`. -/
@[simp]
lemma coe_evalVertex_app (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌)
    (f : (functorsOver q p p' : SSet) _⦋0⦌) :
    dsimp% ((evalVertex q p p' b x).app _ f).val = (obj₀Equiv f).hom.app _ x.val := by
  rw [evalVertex_def, NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply,
    ← (ihomObj₀Equiv _ _).symm_apply_apply ((ihomOver.evalFiber p p' b).app _ _),
    ihomOver.ihomObj₀Equiv_evalFiber_app, evalAt_app_ihomObj₀Equiv_symm, fiber.coe_map_app,
    obj₀Equiv_apply_hom]
  -- The inclusion of the subcomplex sends a vertex to its underlying vertex.
  rfl

/-- Evaluation at a vertex {lean}`x` of $`O'^{\otimes}`, seen as the base point of the fibre of
{lean}`p` over {lean}`b`, restricts the uncurried universal family of algebras to $`\{x\}`. -/
@[reassoc]
lemma evalVertex_basePoint_ι {b : O _⦋0⦌} {x : X _⦋0⦌} (hx : p.app _ x = b) :
    evalVertex q p p' b (fiber.basePoint p hx) ≫ (fiber p' b).ι =
      lift (const x) (𝟙 _) ≫ (ihomOver.homEquiv (functorsOver q p p').ι).val := by
  rw [evalVertex_ι, fiber.coe_basePoint]

/-- On vertices, evaluation at a vertex {lean}`x` of $`O'^{\otimes}`, seen as the base point of the
fibre of {lean}`p` over {lean}`b`, evaluates the map of $`\infty`-operads at {lean}`x`. -/
lemma coe_evalVertex_basePoint_app {b : O _⦋0⦌} {x : X _⦋0⦌} (hx : p.app _ x = b)
    (f : (functorsOver q p p' : SSet) _⦋0⦌) :
    dsimp% ((evalVertex q p p' b (fiber.basePoint p hx)).app _ f).val =
      (obj₀Equiv f).hom.app _ x := by
  rw [coe_evalVertex_app, fiber.coe_basePoint]

/-- Evaluating the identity at a vertex gives that vertex. -/
@[simp]
lemma evalVertex_id_app (b : O _⦋0⦌) (x : (fiber p b : SSet) _⦋0⦌) (a : (𝟙_ SSet.{u}) _⦋0⦌) :
    dsimp% (evalVertex q p p b x).app _ ((id q p).app _ a) = x := by
  apply Subtype.ext
  simp

/-! ### The terminal $`O`-monoidal quasicategory -/

/-- When {lean}`p'` is an isomorphism and {lean}`p` is a map of $`\infty`-operads, every relative
functor from {lean}`p` to {lean}`p'` is a map of $`\infty`-operads over $`O^{\otimes}`. -/
lemma eq_top_of_isIso [IsIso p']
    (hp : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
      FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map p).IsCoCartesian q) :
    functorsOver q p p' = ⊤ := by
  rw [functorsOver_eq_fullEnhancedSubcategory]
  refine top_unique ((le_fullEnhancedSubcategory_iff _ _).2 fun f _ x y e he hi ↦ ?_)
  exact (Edge.isCoCartesian_of_isIso _ p').comp ((hp e he hi).of_edge_eq
    (e.map_map_edge_of_comp_eq (ihomOver.obj₀Equiv f).property).symm)

/-- *Algebras in the terminal {lean}`O`-monoidal quasicategory.* When {lean}`p'` is an isomorphism
onto $`O^{\otimes}` and {lean}`p` is a map of $`\infty`-operads, the algebras over {lean}`p` in
{lean}`p'` form a terminal simplicial set. -/
noncomputable def isTerminalOfIsIso [IsIso p']
    (hp : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian (p ≫ q) →
      FinPointed.inert (e.map (p ≫ q)).edge.hom → (e.map p).IsCoCartesian q) :
    IsTerminal (functorsOver q p p' : SSet) :=
  (by rw [ihomOver_eq_fiber]; exact fiber.isTerminalOfIsIso _ _ :
    IsTerminal (ihomOver p' p : SSet)).ofIso
      ((Subcomplex.topIso (ihomOver p' p : SSet)).symm ≪≫ eqToIso (by rw [eq_top_of_isIso hp]))

end functorsOver

/-! ### The algebras over $`O` -/

/-- *The {lean}`O`-algebras* $`\operatorname{Alg}_O(C)` in $`p' \colon C^{\otimes} \to O^{\otimes}`,
over the $`\infty`-operad $`q \colon O^{\otimes} \to N(\mathrm{Fin}_*)`: the algebras over the
identity of $`O^{\otimes}`. They are sections of {lean}`p'`; see
{forward}`SSet.InfinityOperad.algebras_eq_fullEnhancedSubcategory`. -/
abbrev algebras : (coherentSections p' : SSet).Subcomplex :=
  functorsOver q (𝟙 O) p'

/-- The {lean}`O`-algebras are the full subcomplex of the sections of {lean}`p'` on the sections
that send every {lean}`q`-coCartesian edge over an inert map to a $`(p' \gg q)`-coCartesian edge. -/
lemma algebras_eq_fullEnhancedSubcategory :
    algebras q p' = (coherentSections p' : SSet).fullEnhancedSubcategory fun s ↦
      ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian q → FinPointed.inert (e.map q).edge.hom →
        (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian (p' ≫ q) := by
  simp only [algebras, functorsOver_eq_fullEnhancedSubcategory, Edge.map_edge, Category.id_comp]
  -- The two predicates differ by the image of an edge under `𝟙 ≫ q` and under `q`.
  rfl

variable {q p'} in
/-- A section of {lean}`p'` is an {lean}`O`-algebra exactly when it sends every
{lean}`q`-coCartesian edge over an inert map to a $`(p' \gg q)`-coCartesian edge. -/
@[simp]
lemma mem_algebras_obj₀_iff (s : (coherentSections p' : SSet) _⦋0⦌) :
    s ∈ (algebras q p').obj (op ⦋0⦌) ↔
      ∀ ⦃x y : O _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian q → FinPointed.inert (e.map q).edge.hom →
        (e.map (ihomOver.obj₀Equiv s).val).IsCoCartesian (p' ≫ q) := by
  rw [algebras_eq_fullEnhancedSubcategory, mem_fullEnhancedSubcategory_obj_zero_iff]

namespace algebras

variable {q p'} {Z : SSet.{u}} {t : Y ⟶ Z} {r : Z ⟶ nerve FinPointed.{u}}

/-- For any pullback square, a section of {lean}`p'` whose composite with the projection to
$`D^{\otimes}` is a map of $`\infty`-operads from {lean}`q` to {lean}`r` is an {lean}`O`-algebra. -/
lemma mem_obj₀_of_isPullback (sq : IsPullback t p' r q) (s : (coherentSections p' : SSet) _⦋0⦌)
    (hs : (ihomOver.isoOfIsPullback sq (Category.id_comp q)).hom.app _ s ∈
      (functorsOver (𝟙 _) q r).obj (op ⦋0⦌)) :
    s ∈ (algebras q p').obj (op ⦋0⦌) := by
  rw [functorsOver.mem_obj₀_iff, ihomOver.obj₀Equiv_isoOfIsPullback_hom_app_coe] at hs
  rw [mem_algebras_obj₀_iff]
  intro x y e he hi
  exact (Edge.IsCoCartesian.of_isPullback sq
    ((hs e he hi).of_edge_eq (e.map_map_edge_of_comp_eq rfl).symm)).comp
      (he.of_edge_eq (coherentSections.map_map_edge_obj₀Equiv s e).symm)

/-- When {lean}`p'` is the pullback along {lean}`q` of a coCartesian fibration {lean}`r`, a section
of {lean}`p'` is an {lean}`O`-algebra exactly when its composite with the projection to
$`D^{\otimes}` is a map of $`\infty`-operads from {lean}`q` to {lean}`r`. -/
lemma mem_obj₀_iff_of_isPullback (sq : IsPullback t p' r q) [CoCartesianFibration r]
    (s : (coherentSections p' : SSet) _⦋0⦌) :
    s ∈ (algebras q p').obj (op ⦋0⦌) ↔
      (ihomOver.isoOfIsPullback sq (Category.id_comp q)).hom.app _ s ∈
        (functorsOver (𝟙 _) q r).obj (op ⦋0⦌) := by
  rw [mem_algebras_obj₀_iff, functorsOver.mem_obj₀_iff,
    ihomOver.obj₀Equiv_isoOfIsPullback_hom_app_coe]
  refine forall₂_congr fun x y ↦ forall_congr' fun e ↦ forall_congr' fun he ↦
    forall_congr' fun _ ↦ ?_
  rw [Edge.isCoCartesian_comp_iff_of_isPullback sq _
    (he.of_edge_eq (coherentSections.map_map_edge_obj₀Equiv s e).symm)]
  exact ⟨fun h ↦ h.of_edge_eq (e.map_map_edge_of_comp_eq rfl),
    fun h ↦ h.of_edge_eq (e.map_map_edge_of_comp_eq rfl).symm⟩

/-- The inverse base change of relative functor complexes carries the maps of $`\infty`-operads from
{lean}`q` to {lean}`r` exactly onto the {lean}`O`-algebras in {lean}`p'`. -/
lemma preimage_isoOfIsPullback_inv (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (algebras q p').preimage (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv =
      functorsOver (𝟙 _) q r := by
  rw [algebras, functorsOver_eq_fullEnhancedSubcategory q (𝟙 O) p',
    preimage_fullEnhancedSubcategory]
  conv_rhs => rw [functorsOver_eq_fullEnhancedSubcategory]
  congr 1
  funext s
  refine propext (((functorsOver.mem_obj₀_iff _).symm.trans
    (mem_obj₀_iff_of_isPullback sq _)).trans (Iff.trans ?_ (functorsOver.mem_obj₀_iff s)))
  rw [Iso.inv_hom_id_app_apply]

/-- *Algebras from maps of $`\infty`-operads.* For any pullback
$`p' \colon C^{\otimes} \to O^{\otimes}` along {lean}`q` of a map
$`r \colon D^{\otimes} \to N(\mathrm{Fin}_*)`, the inverse base change of relative functor complexes
lifts a map of $`\infty`-operads from {lean}`q` to {lean}`r` to an {lean}`O`-algebra in {lean}`p'`.
When {lean}`r` is a coCartesian fibration this is the inverse of
{forward}`SSet.InfinityOperad.algebras.isoOfIsPullback`
({forward}`SSet.InfinityOperad.algebras.isoOfIsPullback_inv`). -/
noncomputable def ofIsPullback (sq : IsPullback t p' r q) :
    (functorsOver (𝟙 _) q r : SSet) ⟶ algebras q p' :=
  Subcomplex.lift
    ((functorsOver (𝟙 _) q r).ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv) (by
      rw [algebras_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
      intro v
      refine (mem_algebras_obj₀_iff _).1 (mem_obj₀_of_isPullback sq _ ?_)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.inv_hom_id_app_apply]
      exact v.property)

/-- The lift of maps of $`\infty`-operads to algebras is the inverse base change of relative functor
complexes. -/
@[reassoc (attr := simp)]
lemma ofIsPullback_ι (sq : IsPullback t p' r q) :
    ofIsPullback sq ≫ (algebras q p').ι =
      (functorsOver (𝟙 _) q r).ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv :=
  (rfl)

/-- *Algebras in a pulled-back coCartesian fibration.* When $`p' \colon C^{\otimes} \to O^{\otimes}`
is the pullback along the $`\infty`-operad {lean}`q` of a coCartesian fibration
$`r \colon D^{\otimes} \to N(\mathrm{Fin}_*)`, for instance of a symmetric monoidal quasicategory,
the {lean}`O`-algebras in {lean}`p'` are the maps of $`\infty`-operads from {lean}`q` to {lean}`r`
over $`N(\mathrm{Fin}_*)`, by the universal property of the pullback: the base change of relative
functor complexes restricts to them. -/
noncomputable def isoOfIsPullback (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (algebras q p' : SSet) ≅ (functorsOver (𝟙 _) q r : SSet) :=
  Subcomplex.isoOfPreimageEq (ihomOver.isoOfIsPullback sq (Category.id_comp q))
    (preimage_isoOfIsPullback_inv sq)

/-- The comparison of algebras is the base change of relative functor complexes. -/
@[reassoc (attr := simp)]
lemma isoOfIsPullback_hom_ι (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (isoOfIsPullback sq).hom ≫ (functorsOver (𝟙 _) q r).ι =
      (algebras q p').ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp q)).hom :=
  Subcomplex.isoOfPreimageEq_hom_ι _ _

/-- On simplices, the comparison of algebras is the base change of relative functor complexes. -/
@[simp]
lemma isoOfIsPullback_hom_app_coe (sq : IsPullback t p' r q) [CoCartesianFibration r]
    {n : SimplexCategoryᵒᵖ} (s : (algebras q p' : SSet).obj n) :
    dsimp% ((isoOfIsPullback sq).hom.app n s).val =
      (ihomOver.isoOfIsPullback sq (Category.id_comp q)).hom.app n s.val :=
  congrArg (fun φ ↦ φ.app n s) (isoOfIsPullback_hom_ι sq)

/-- The inverse comparison of algebras is the inverse base change of relative functor
complexes. -/
@[reassoc (attr := simp)]
lemma isoOfIsPullback_inv_ι (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (isoOfIsPullback sq).inv ≫ (algebras q p').ι =
      (functorsOver (𝟙 _) q r).ι ≫ (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv :=
  Subcomplex.isoOfPreimageEq_inv_ι _ _

/-- The inverse comparison of algebras is the lift of maps of $`\infty`-operads to algebras. -/
lemma isoOfIsPullback_inv (sq : IsPullback t p' r q) [CoCartesianFibration r] :
    (isoOfIsPullback sq).inv = ofIsPullback sq := by
  rw [← cancel_mono (algebras q p').ι, isoOfIsPullback_inv_ι, ofIsPullback_ι]

/-- On vertices, the comparison of algebras composes a section of {lean}`p'` with the projection
$`C^{\otimes} \to D^{\otimes}`. -/
lemma obj₀Equiv_isoOfIsPullback_hom_app_hom (sq : IsPullback t p' r q) [CoCartesianFibration r]
    (s : (algebras q p' : SSet) _⦋0⦌) :
    dsimp% (functorsOver.obj₀Equiv ((isoOfIsPullback sq).hom.app _ s)).hom =
      (functorsOver.obj₀Equiv s).hom ≫ t := by
  simp

/-- On vertices, the lift of maps of $`\infty`-operads to algebras sends a map of $`\infty`-operads
from {lean}`q` to {lean}`r` to the section of {lean}`p'` whose composite with the projection
$`C^{\otimes} \to D^{\otimes}` is that map. -/
lemma obj₀Equiv_ofIsPullback_app_hom_comp (sq : IsPullback t p' r q)
    (s : (functorsOver (𝟙 _) q r : SSet) _⦋0⦌) :
    (functorsOver.obj₀Equiv ((ofIsPullback sq).app _ s)).hom ≫ t =
      (functorsOver.obj₀Equiv s).hom := by
  -- The inclusions of the subcomplexes send a vertex to its underlying vertex.
  have h : ((ofIsPullback sq).app _ s).val =
      (ihomOver.isoOfIsPullback sq (Category.id_comp q)).inv.app _ s.val :=
    congrArg (fun φ ↦ φ.app _ s) (ofIsPullback_ι sq)
  rw [functorsOver.obj₀Equiv_apply_hom, functorsOver.obj₀Equiv_apply_hom, h,
    ihomOver.obj₀Equiv_isoOfIsPullback_inv_app_coe_comp]

/-- Under the universal property, the lift of maps of $`\infty`-operads to algebras followed by the
projection $`C^{\otimes} \to D^{\otimes}` is the family of maps of $`\infty`-operads it starts from.
-/
lemma homEquiv_comp_ofIsPullback_ι_coe_comp (sq : IsPullback t p' r q) {Z : SSet.{u}}
    (φ : Z ⟶ functorsOver (𝟙 _) q r) :
    (ihomOver.homEquiv (φ ≫ ofIsPullback sq ≫ (algebras q p').ι)).val ≫ t =
      (ihomOver.homEquiv (φ ≫ (functorsOver (𝟙 _) q r).ι)).val := by
  rw [ofIsPullback_ι, ← Category.assoc, ihomOver.homEquiv_comp_isoOfIsPullback_inv_coe,
    IsPullback.lift_fst]

end algebras

end InfinityOperad

end SSet
