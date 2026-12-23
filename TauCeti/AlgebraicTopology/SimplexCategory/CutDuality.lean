/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsoCat
public import TauCeti.AlgebraicTopology.SimplexCategory.Augmented
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving
public import TauCeti.AlgebraicTopology.SimplicialObject.II
import Mathlib.Data.Fintype.Fin
import TauCeti.Order.Hom.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The duality between finite ordinals and their chains of cuts

A finite ordinal with $`n` elements has $`n + 1` cuts, forming the ordinal $`[n]` with distinct
least and greatest elements (the empty and the full initial segment, which coincide when $`n = 0`).
A monotone map $`\alpha : \operatorname{Fin}(n) \to \operatorname{Fin}(m)` acts contravariantly on
cuts, sending the cut $`j \in \operatorname{Fin}(m + 1)` to the number of $`i` with $`\alpha i < j`,
and this cut map preserves both endpoints. This gives an isomorphism of categories between the
opposite $`\Delta_+^{\mathrm{op}}` of the augmented simplex category, with the ordinal with $`n`
elements going to $`[n]`, and the category {name}`TauCeti.SimplexCategory.EndpointPreserving`
($`\Delta_\partial`) of endpoint-preserving monotone maps.

On nonempty ordinals the cut map is Mathlib's {name}`SimplexCategory.II.map'`, the action of the
Gabriel–Zisman functor
{lean}`(SimplexCategory.II : CategoryTheory.Functor SimplexCategory SimplexCategoryᵒᵖ)` on
morphisms. Its characteristic property is the Galois condition
$`i < \operatorname{cut}(\alpha, j) \leftrightarrow \alpha(i) < j`
({name}`SimplexCategory.II.castSucc_lt_map'_iff`,
{forward}`TauCeti.SimplexCategory.castSucc_lt_cutOrderHom_iff`). For an endpoint-preserving
$`\beta : \operatorname{Fin}(n + 1) \to \operatorname{Fin}(m + 1)` the map
{forward_lean}`Fin m →o Fin n` sending $`i` to the greatest $`j` with $`\beta j \le i` satisfies the
same condition, so it is the inverse of the cut map
({forward}`TauCeti.SimplexCategory.uncutOrderHom`).

## Main definitions and results

* {forward}`TauCeti.SimplexCategory.cutOrderHom`, {forward}`TauCeti.SimplexCategory.uncutOrderHom`:
  the cut map of a monotone map of finite ordinals and its inverse, with the Galois conditions
  characterizing them, the counting formula
  {forward (full := TauCeti.SimplexCategory.val_cutOrderHom)}`val_cutOrderHom`, their functoriality,
  and
  {forward (full := TauCeti.SimplexCategory.cutOrderHom_uncutOrderHom)}`cutOrderHom_uncutOrderHom`,
  {forward (full := TauCeti.SimplexCategory.uncutOrderHom_cutOrderHom)}`uncutOrderHom_cutOrderHom`.
* {forward}`TauCeti.SimplexCategory.II.toEndpointPreserving`: the functor
  {name}`SimplexCategory.II`, with opposites arranged as $`\Delta^{\mathrm{op}} \to \Delta`,
  factored through $`\Delta_\partial`.
* {forward_lean (ns := TauCeti.AugmentedSimplexCategory)}`(cut : CategoryTheory.Functor
  AugmentedSimplexCategoryᵒᵖ TauCeti.SimplexCategory.EndpointPreserving)`
  ($`\Delta_+^{\mathrm{op}} \to \Delta_\partial`), which extends
  {forward (full := TauCeti.SimplexCategory.II.toEndpointPreserving)}`II.toEndpointPreserving` to
  the empty ordinal by sending it to $`[0]`
  ({forward (full := TauCeti.AugmentedSimplexCategory.inclusion_op_comp_cut)}`inclusion_op_comp_cut`),
  its explicit inverse {forward}`TauCeti.AugmentedSimplexCategory.uncut`, the two identities
  {forward (full := TauCeti.AugmentedSimplexCategory.cut_comp_uncut)}`cut_comp_uncut` and
  {forward (full := TauCeti.AugmentedSimplexCategory.uncut_comp_cut)}`uncut_comp_cut`, and the
  resulting isomorphism of categories {forward}`TauCeti.AugmentedSimplexCategory.cutIsoCat`.

## References

* P. Gabriel, M. Zisman, _Calculus of fractions and homotopy theory_, chapter III, §1.1.
* E. Riehl, D. Verity, _Homotopy coherent adjunctions and the formal theory of monads_,
  Advances in Mathematics 286 (2016), §3.3.
-/

public section

open CategoryTheory Opposite Simplicial

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

/-! ### Cut maps of finite ordinals -/

/-- The cut map of a monotone map $`\alpha : \operatorname{Fin}(n) \to \operatorname{Fin}(m)` of
finite ordinals: it sends the cut $`j \in \operatorname{Fin}(m + 1)` of {lean}`Fin m` to the cut of
{lean}`Fin n` whose lower part is the set of $`i` with $`\alpha i < j`, that is, to the number of
these $`i`. On nonempty ordinals it is {name}`II.map'`. -/
def cutOrderHom : {n m : ℕ} → (Fin n →o Fin m) → (Fin (m + 1) →o Fin (n + 1))
  | 0, _, _ => OrderHom.const _ 0
  | _ + 1, 0, α => (α 0).elim0
  | _ + 1, _ + 1, α => ⟨II.map' α, II.monotone_map' α⟩

lemma cutOrderHom_succ_succ {n m : ℕ} (α : Fin (n + 1) →o Fin (m + 1)) :
    ⇑(cutOrderHom α) = II.map' α := by
  simp [cutOrderHom]

variable {n m p : ℕ}

/-- The Galois condition characterizing {lean}`cutOrderHom α`: the elements below
{lean}`cutOrderHom α j` are the {lean}`i` with $`\alpha i < j`. -/
@[simp]
lemma castSucc_lt_cutOrderHom_iff (α : Fin n →o Fin m) (i : Fin n) (j : Fin (m + 1)) :
    i.castSucc < cutOrderHom α j ↔ (α i).castSucc < j :=
  match n, m, α with
  | 0, _, _ => i.elim0
  | _ + 1, 0, α => (α i).elim0
  | _ + 1, _ + 1, α => II.castSucc_lt_map'_iff α j i

/-- {lean}`cutOrderHom α j` is the unique {lean}`x` satisfying the Galois condition. -/
lemma eq_cutOrderHom_apply_iff (α : Fin n →o Fin m) (j : Fin (m + 1)) (x : Fin (n + 1)) :
    x = cutOrderHom α j ↔ ∀ i : Fin n, i.castSucc < x ↔ (α i).castSucc < j := by
  refine ⟨fun h i ↦ h ▸ castSucc_lt_cutOrderHom_iff α i j, fun h ↦ ?_⟩
  have key {x y : Fin (n + 1)} (hxy : ∀ i : Fin n, i.castSucc < x → i.castSucc < y) : x ≤ y :=
    le_of_forall_lt fun c hc ↦ by
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (hc.trans_le (Fin.le_last _)).ne
      exact hxy i hc
  exact le_antisymm (key fun i hi ↦ (castSucc_lt_cutOrderHom_iff α i j).2 ((h i).1 hi))
    (key fun i hi ↦ (h i).2 ((castSucc_lt_cutOrderHom_iff α i j).1 hi))

open Finset in
/-- The cut map counts: as a natural number, {lean}`cutOrderHom α j` is the number of $`i` with
$`\alpha i < j`. -/
theorem val_cutOrderHom (α : Fin n →o Fin m) (j : Fin (m + 1)) :
    (cutOrderHom α j : ℕ) = #{i : Fin n | (α i).castSucc < j} := by
  have h : (univ.filter fun i : Fin n ↦ (α i).castSucc < j) =
      univ.filter fun i : Fin n ↦ (i : ℕ) < cutOrderHom α j := by
    ext i
    rw [mem_filter, mem_filter, ← castSucc_lt_cutOrderHom_iff α i j]
    simp [Fin.lt_def]
  rw [h, Fin.card_filter_val_lt, min_eq_right (Nat.lt_succ_iff.mp (cutOrderHom α j).isLt)]

@[simp]
lemma cutOrderHom_zero (α : Fin n →o Fin m) : cutOrderHom α 0 = 0 :=
  ((eq_cutOrderHom_apply_iff α 0 0).2 fun i ↦ by simp).symm

@[simp]
lemma cutOrderHom_last (α : Fin n →o Fin m) : cutOrderHom α (Fin.last m) = Fin.last n :=
  ((eq_cutOrderHom_apply_iff α _ _).2 fun i ↦ by simp [Fin.castSucc_lt_last]).symm

@[simp]
lemma cutOrderHom_id : cutOrderHom (OrderHom.id : Fin n →o Fin n) = OrderHom.id := by
  ext j : 2
  exact ((eq_cutOrderHom_apply_iff _ j j).2 fun i ↦ Iff.rfl).symm

@[simp]
lemma cutOrderHom_comp (f : Fin n →o Fin m) (g : Fin m →o Fin p) :
    cutOrderHom (g.comp f) = (cutOrderHom f).comp (cutOrderHom g) := by
  ext j : 2
  refine ((eq_cutOrderHom_apply_iff _ j _).2 fun i ↦ ?_).symm
  simp

/-! ### The inverse of the cut map -/

/-- For a monotone map {lean}`β : Fin (n + 1) →o Fin (m + 1)` preserving both endpoints, the
monotone map {lean}`Fin m →o Fin n` sending $`i` to the greatest $`j` with $`\beta j \le i`. It is
the inverse of {name}`cutOrderHom` ({forward}`cutOrderHom_uncutOrderHom`,
{forward}`uncutOrderHom_cutOrderHom`). -/
def uncutOrderHom (β : Fin (n + 1) →o Fin (m + 1)) (h₀ : β 0 = 0)
    (h : β (Fin.last n) = Fin.last m) : Fin m →o Fin n where
  toFun i := (β.rightAdjoint h₀ i.castSucc).castPred
    (β.rightAdjoint_ne_top h₀ h i.castSucc_ne_last)
  monotone' _ _ hii' := Fin.castPred_le_castPred_iff.mpr
    ((β.rightAdjoint h₀).monotone (Fin.castSucc_le_castSucc_iff.mpr hii'))

/-- Embedding {lean}`uncutOrderHom β h₀ h i` via {name}`Fin.castSucc` recovers
{lean}`β.rightAdjoint h₀ i.castSucc`. -/
private lemma castSucc_uncutOrderHom (β : Fin (n + 1) →o Fin (m + 1)) (h₀ : β 0 = 0)
    (h : β (Fin.last n) = Fin.last m) (i : Fin m) :
    (uncutOrderHom β h₀ h i).castSucc = β.rightAdjoint h₀ i.castSucc :=
  Fin.castSucc_castPred _ (β.rightAdjoint_ne_top h₀ h i.castSucc_ne_last)

/-- The Galois condition characterizing {lean}`uncutOrderHom β h₀ h`: it lies below {lean}`j`
exactly when $`i < \beta j`. -/
@[simp]
lemma castSucc_uncutOrderHom_lt_iff (β : Fin (n + 1) →o Fin (m + 1)) (h₀ : β 0 = 0)
    (h : β (Fin.last n) = Fin.last m) (i : Fin m) (j : Fin (n + 1)) :
    (uncutOrderHom β h₀ h i).castSucc < j ↔ i.castSucc < β j := by
  rw [castSucc_uncutOrderHom, ← not_le, OrderHom.le_rightAdjoint_iff, not_le]

/-- {lean}`uncutOrderHom β h₀ h i` is the unique {lean}`a` satisfying the Galois condition. -/
lemma eq_uncutOrderHom_apply_iff (β : Fin (n + 1) →o Fin (m + 1)) (h₀ : β 0 = 0)
    (h : β (Fin.last n) = Fin.last m) (i : Fin m) (a : Fin n) :
    a = uncutOrderHom β h₀ h i ↔ ∀ j : Fin (n + 1), a.castSucc < j ↔ i.castSucc < β j := by
  refine ⟨fun ha j ↦ ha ▸ castSucc_uncutOrderHom_lt_iff β h₀ h i j, fun H ↦ ?_⟩
  have key {a b : Fin n} (hab : ∀ j : Fin (n + 1), a.castSucc < j → b.castSucc < j) : b ≤ a :=
    Fin.castSucc_lt_succ_iff.1 (hab a.succ Fin.castSucc_lt_succ)
  exact le_antisymm
    (key fun j hj ↦ (H j).2 ((castSucc_uncutOrderHom_lt_iff β h₀ h i j).1 hj))
    (key fun j hj ↦ (castSucc_uncutOrderHom_lt_iff β h₀ h i j).2 ((H j).1 hj))

@[simp]
lemma uncutOrderHom_id (h₀ : (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) 0 = 0)
    (h : (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) (Fin.last n) = Fin.last n) :
    uncutOrderHom OrderHom.id h₀ h = OrderHom.id := by
  ext i : 2
  exact Fin.castSucc_inj.mp (by simp [castSucc_uncutOrderHom, OrderHom.rightAdjoint_id])

lemma uncutOrderHom_comp (β : Fin (n + 1) →o Fin (m + 1)) (γ : Fin (m + 1) →o Fin (p + 1))
    (hβ₀ : β 0 = 0) (hβ : β (Fin.last n) = Fin.last m) (hγ₀ : γ 0 = 0)
    (hγ : γ (Fin.last m) = Fin.last p) (h₀ : (γ.comp β) 0 = 0)
    (h : (γ.comp β) (Fin.last n) = Fin.last p) :
    uncutOrderHom (γ.comp β) h₀ h = (uncutOrderHom β hβ₀ hβ).comp (uncutOrderHom γ hγ₀ hγ) := by
  ext i : 2
  exact Fin.castSucc_inj.mp
    (by simp [castSucc_uncutOrderHom, OrderHom.rightAdjoint_comp hβ₀ hγ₀ h₀])

@[simp]
lemma cutOrderHom_uncutOrderHom (β : Fin (n + 1) →o Fin (m + 1)) (h₀ : β 0 = 0)
    (h : β (Fin.last n) = Fin.last m) : cutOrderHom (uncutOrderHom β h₀ h) = β := by
  ext j : 2
  refine ((eq_cutOrderHom_apply_iff _ j _).2 fun i ↦ ?_).symm
  rw [castSucc_uncutOrderHom_lt_iff]

@[simp]
lemma uncutOrderHom_cutOrderHom (α : Fin n →o Fin m) (h₀ : cutOrderHom α 0 = 0)
    (h : cutOrderHom α (Fin.last m) = Fin.last n) :
    uncutOrderHom (cutOrderHom α) h₀ h = α := by
  ext i : 2
  refine ((eq_uncutOrderHom_apply_iff _ h₀ h i _).2 fun j ↦ ?_).symm
  rw [castSucc_lt_cutOrderHom_iff]

/-! ### Factoring {name}`II` through endpoint-preserving maps -/

/-- The Gabriel–Zisman functor {name}`SimplexCategory.II`, with opposites arranged as
$`\Delta^{\mathrm{op}} \to \Delta`, as a functor to the endpoint-preserving maps $`\Delta_\partial`:
it sends {forward_lean}`⦋n⦌` to {forward_lean}`⦋n + 1⦌`, its chain of cuts. -/
@[expose, simps obj]
def II.toEndpointPreserving : SimplexCategoryᵒᵖ ⥤ EndpointPreserving where
  obj X := EndpointPreserving.mk (X.unop.len + 1)
  map f := EndpointPreserving.homMk (II.map f.unop).unop (II.map'_zero _) (II.map'_last _)
  -- After `simp only`, each `rfl` unfolds `II.obj ⦋n⦌` to the object `⦋n + 1⦌` of `mk (n + 1)`
  -- and the identity and composition of `WideSubcategory` to those of `SimplexCategory`.
  map_id X := WideSubcategory.hom_ext _ (by simp only [unop_id, II.map_id]; rfl)
  map_comp f g := WideSubcategory.hom_ext _ (by simp only [unop_comp, II.map_comp]; rfl)

@[simp]
lemma II.toEndpointPreserving_map_hom {X Y : SimplexCategoryᵒᵖ} (f : X ⟶ Y) :
    (II.toEndpointPreserving.map f).hom = (II.map f.unop).unop := rfl

/-- {name}`II.toEndpointPreserving` sends the face {lean}`δ i` to the degeneracy {lean}`σ i`. -/
@[simp]
lemma II.toEndpointPreserving_map_δ_op {n : ℕ} (i : Fin (n + 2)) :
    II.toEndpointPreserving.map (SimplexCategory.δ i).op = EndpointPreserving.σ i :=
  WideSubcategory.hom_ext _ (by
    rw [II.toEndpointPreserving_map_hom, EndpointPreserving.σ_hom]
    exact congrArg Quiver.Hom.unop (II_δ i))

/-- {name}`II.toEndpointPreserving` sends the degeneracy {lean}`σ i` to the inner face
{lean}`δ i.succ.castSucc`. -/
@[simp]
lemma II.toEndpointPreserving_map_σ_op {n : ℕ} (i : Fin (n + 1)) :
    II.toEndpointPreserving.map (SimplexCategory.σ i).op = EndpointPreserving.δ i :=
  WideSubcategory.hom_ext _ (by
    rw [II.toEndpointPreserving_map_hom, EndpointPreserving.δ_hom]
    exact congrArg Quiver.Hom.unop (II_σ i))

/-- {name}`II.toEndpointPreserving` factors {name}`SimplexCategory.II`, as a functor
$`\Delta^{\mathrm{op}} \to \Delta`, through the inclusion $`\Delta_\partial \to \Delta`. -/
lemma II.toEndpointPreserving_comp_inclusion :
    II.toEndpointPreserving ⋙ wideSubcategoryInclusion _ = Functor.leftOp II :=
  rfl

end TauCeti.SimplexCategory

namespace TauCeti.AugmentedSimplexCategory

open _root_.SimplexCategory _root_.AugmentedSimplexCategory TauCeti.SimplexCategory

/-! ### The cut duality -/

/-- The functor $`\Delta_+^{\mathrm{op}} \to \Delta_\partial` sending the ordinal with $`n` elements
to {forward_lean}`⦋n⦌`, its chain of cuts, and a monotone map to its cut map
{name}`TauCeti.SimplexCategory.cutOrderHom`. -/
@[expose, simps obj]
def cut : AugmentedSimplexCategoryᵒᵖ ⥤ EndpointPreserving where
  obj X := EndpointPreserving.mk X.unop.card
  map f := EndpointPreserving.homMk (mkHom (cutOrderHom (toOrderHom f.unop))) (cutOrderHom_zero _)
    (cutOrderHom_last _)
  map_id X := EndpointPreserving.hom_ext' (by simp)
  map_comp f g := EndpointPreserving.hom_ext' (by simp)

@[simp]
lemma cut_map_hom_toOrderHom {X Y : AugmentedSimplexCategoryᵒᵖ} (f : X ⟶ Y) :
    (cut.map f).hom.toOrderHom = cutOrderHom (toOrderHom f.unop) := rfl

/-- On nonempty ordinals, {name}`cut` is the Gabriel–Zisman functor {name}`II`. -/
lemma inclusion_op_comp_cut : inclusion.op ⋙ cut = II.toEndpointPreserving :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ heq_of_eq (EndpointPreserving.hom_ext' <|
    (congrArg cutOrderHom (toOrderHom_inclusion_map f.unop)).trans
      (OrderHom.ext _ _ (cutOrderHom_succ_succ _)))

/-- The inverse $`\Delta_\partial \to \Delta_+^{\mathrm{op}}` of the cut functor: it sends
{forward_lean}`⦋n⦌` to the ordinal with $`n` elements and an endpoint-preserving map to
{name}`TauCeti.SimplexCategory.uncutOrderHom`. -/
@[expose, simps obj]
def uncut :
    EndpointPreserving ⥤ AugmentedSimplexCategoryᵒᵖ where
  obj X := op (ofCard X.obj.len)
  map f := (homOfOrderHom (uncutOrderHom f.hom.toOrderHom
    (EndpointPreserving.hom_toOrderHom_zero f) (EndpointPreserving.hom_toOrderHom_last f))).op
  map_id X := Quiver.Hom.unop_inj (by simp)
  map_comp f g := Quiver.Hom.unop_inj (by simp [uncutOrderHom_comp])

@[simp]
lemma uncut_map_unop {X Y : EndpointPreserving} (f : X ⟶ Y) :
    (uncut.map f).unop = homOfOrderHom (uncutOrderHom f.hom.toOrderHom
      (EndpointPreserving.hom_toOrderHom_zero f) (EndpointPreserving.hom_toOrderHom_last f)) :=
  rfl

/-- {name}`uncut` is a left inverse of {name}`cut`: one half of the isomorphism of categories
$`\Delta_+^{\mathrm{op}} \cong \Delta_\partial`. -/
theorem cut_comp_uncut : cut ⋙ uncut = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun X ↦ congrArg op (ofCard_card X.unop)) fun X Y f ↦ ?_
  obtain ⟨X⟩ := X
  obtain ⟨Y⟩ := Y
  -- After the case split both sides have definitionally equal types, so `≍` becomes `=`.
  cases X <;> cases Y
  · refine heq_of_eq (Quiver.Hom.unop_inj (hom_ext ?_))
    exact (toOrderHom_homOfOrderHom _).trans
      (uncutOrderHom_cutOrderHom _ (cutOrderHom_zero _) (cutOrderHom_last _))
  · exact heq_of_eq (Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _))
  · exact (f.unop : PEmpty).elim
  · exact heq_of_eq (Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _))

/-- {name}`uncut` is a right inverse of {name}`cut`: the other half of the isomorphism of categories
$`\Delta_+^{\mathrm{op}} \cong \Delta_\partial`. -/
theorem uncut_comp_cut : uncut ⋙ cut = 𝟭 _ := by
  refine CategoryTheory.Functor.hext (fun X ↦ ?_) fun X Y f ↦ ?_
  · obtain ⟨⟨n⟩⟩ := X
    exact congrArg EndpointPreserving.mk (card_ofCard n)
  · obtain ⟨⟨n⟩⟩ := X
    obtain ⟨⟨m⟩⟩ := Y
    cases n <;> cases m <;> refine heq_of_eq (EndpointPreserving.hom_ext' ?_)
    · ext i : 2
      exact Subsingleton.elim (α := Fin 1) _ _
    · have h := EndpointPreserving.hom_toOrderHom_last f
      rw [Fin.last_zero, EndpointPreserving.hom_toOrderHom_zero] at h
      simp [Fin.ext_iff] at h
    · ext i : 2
      exact Subsingleton.elim (α := Fin 1) _ _
    · exact (congrArg cutOrderHom (toOrderHom_homOfOrderHom _)).trans
        (cutOrderHom_uncutOrderHom _ (EndpointPreserving.hom_toOrderHom_zero f)
          (EndpointPreserving.hom_toOrderHom_last f))

/-- The isomorphism of categories $`\Delta_+^{\mathrm{op}} \cong \Delta_\partial` given by the cut
functor and its inverse. The underlying equivalence is {lean}`cutIsoCat.toEquivalence`. -/
@[expose, simps functor inverse]
def cutIsoCat : IsoCat AugmentedSimplexCategoryᵒᵖ EndpointPreserving where
  functor := cut
  inverse := uncut
  unit_eq := cut_comp_uncut.symm
  counit_eq := uncut_comp_cut

/-- The cut functor sends opposite simplex cofaces to endpoint-preserving codegeneracies. -/
@[simp]
lemma cut_map_δ_op {n : ℕ} (i : Fin (n + 2)) :
    cut.map (X := op (.of ⦋n + 1⦌)) (Y := op (.of ⦋n⦌))
      (Quiver.Hom.op (_root_.SimplexCategory.δ i)) =
      EndpointPreserving.σ (n := n + 1) i :=
  eq_of_heq ((Functor.hcongr_hom inclusion_op_comp_cut
    (Quiver.Hom.op (_root_.SimplexCategory.δ i))).trans
      (heq_of_eq (II.toEndpointPreserving_map_δ_op i)))

/-- The cut functor sends opposite simplex codegeneracies to endpoint-preserving inner
cofaces. -/
@[simp]
lemma cut_map_σ_op {n : ℕ} (i : Fin (n + 1)) :
    cut.map (X := op (.of ⦋n⦌)) (Y := op (.of ⦋n + 1⦌))
      (Quiver.Hom.op (_root_.SimplexCategory.σ i)) = EndpointPreserving.δ i :=
  eq_of_heq ((Functor.hcongr_hom inclusion_op_comp_cut
    (Quiver.Hom.op (_root_.SimplexCategory.σ i))).trans
      (heq_of_eq (II.toEndpointPreserving_map_σ_op i)))

/-- The cut functor sends the opposite initial augmentation to the terminal map
{name (full := TauCeti.SimplexCategory.EndpointPreserving.toZero)}`toZero`. It lives in the root
namespace of Mathlib's {name}`AugmentedSimplexCategory`, as dot notation on its explicit argument
requires. -/
@[simp]
lemma _root_.AugmentedSimplexCategory.cut_map_to_op (X : AugmentedSimplexCategory) :
    cut.map (WithInitial.starInitial.to X).op =
      EndpointPreserving.toZero (EndpointPreserving.mk X.card) :=
  EndpointPreserving.hom_ext' (by
    ext i : 2
    exact Subsingleton.elim (α := Fin 1) _ _)

/-- The inverse cut functor sends endpoint-preserving inner cofaces to opposite simplex
codegeneracies. -/
@[simp]
lemma uncut_map_δ {n : ℕ} (i : Fin (n + 1)) :
    uncut.map (EndpointPreserving.δ i) =
      (Quiver.Hom.op (_root_.SimplexCategory.σ i) :
        op (WithInitial.of ⦋n⦌) ⟶ op (WithInitial.of ⦋n + 1⦌)) := by
  rw [← cut_map_σ_op i]
  exact Functor.congr_hom cut_comp_uncut
    (X := op (.of ⦋n⦌)) (Y := op (.of ⦋n + 1⦌)) (Quiver.Hom.op (_root_.SimplexCategory.σ i))

/-- The inverse cut functor sends endpoint-preserving codegeneracies to opposite simplex
cofaces. -/
@[simp]
lemma uncut_map_σ_succ {n : ℕ} (i : Fin (n + 2)) :
    uncut.map (EndpointPreserving.σ (n := n + 1) i) =
      (Quiver.Hom.op (_root_.SimplexCategory.δ i) :
        op (WithInitial.of ⦋n + 1⦌) ⟶ op (WithInitial.of ⦋n⦌)) := by
  rw [← cut_map_δ_op i]
  exact Functor.congr_hom cut_comp_uncut
    (X := op (.of ⦋n + 1⦌)) (Y := op (.of ⦋n⦌)) (Quiver.Hom.op (_root_.SimplexCategory.δ i))

/-- The inverse cut functor sends the terminal map
{name (full := TauCeti.SimplexCategory.EndpointPreserving.toZero)}`toZero` to the opposite initial
augmentation. -/
@[simp]
lemma uncut_map_toZero (X : EndpointPreserving) :
    uncut.map (EndpointPreserving.toZero X) =
      (WithInitial.starInitial.to (ofCard X.obj.len)).op :=
  Quiver.Hom.unop_inj (WithInitial.starInitial.hom_ext _ _)

end TauCeti.AugmentedSimplexCategory
