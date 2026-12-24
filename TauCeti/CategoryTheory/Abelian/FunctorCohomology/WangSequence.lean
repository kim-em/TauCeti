/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The Wang short exact sequence for functors on $`C \times B\mathbb{N}`

Write $`B\mathbb{N}` for {lean}`CategoryTheory.SingleObj (Multiplicative ℕ)` and
$`\operatorname{TimesBNat}(C) = C \times B\mathbb{N}` ({forward}`CategoryTheory.TimesBNat`).
Together, the Wang short exact sequence and the {name}`CategoryTheory.Abelian.Ext` bijection for
{forward}`CategoryTheory.TimesBNat.indProj` allow $`\operatorname{Ext}` on $`C \times B\mathbb{N}`
to be computed from $`\operatorname{Ext}` on $`C` via the long exact $`\operatorname{Ext}`
sequence, providing the input to the acyclicity criterion for lines.

Restriction along the inclusion {forward}`CategoryTheory.TimesBNat.incl` of $`C` into
$`C \times B\mathbb{N}` admits an exact left adjoint {forward}`CategoryTheory.TimesBNat.ind`
sending $`N` to $`(c, \ast) \mapsto (\mathbb{N} \to_0 N(c))` with $`k \in \mathbb{N}` acting by
translation ({forward}`CategoryTheory.TimesBNat.indAdj`). For any functors $`N` and $`F` from
$`C` to {name}`AddCommGrpCat`, the counit {forward}`CategoryTheory.TimesBNat.indProj`,
$`\operatorname{ind} N \to N \circ \operatorname{proj}`, induces bijections
$`\operatorname{Ext}^n(N, F) \to \operatorname{Ext}^n(\operatorname{ind} N, F \circ \operatorname{proj})`
in every degree ({forward}`CategoryTheory.TimesBNat.isExtComparisonBijective_indProj`).
For any functor $`M` from $`C \times B\mathbb{N}` to {name}`AddCommGrpCat`, the Wang sequence
$`0 \to \mathrm{ind}(M \circ \mathrm{incl}) \to \mathrm{ind}(M \circ \mathrm{incl}) \to M \to 0`
({forward}`CategoryTheory.TimesBNat.wangComplex`) admits an explicit objectwise splitting
({forward}`CategoryTheory.TimesBNat.wangSplitting`) and is therefore short exact
({forward}`CategoryTheory.TimesBNat.shortExact_wangComplex`).

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, file src/Lib/PadicComparison/ToricTower.lean
  (declarations [New.Variety.TimesBNat][ToricTower-77], [New.Variety.TimesBNat.fst][ToricTower-80],
  [New.Variety.TimesBNat.incl][ToricTower-83],
  [New.Variety.TimesBNat.isLine\_fst][ToricTower-112],
  [New.Variety.TimesBNat.wangSub][ToricTower-199],
  [New.Variety.TimesBNat.wangPow][ToricTower-208],
  [New.Variety.TimesBNat.wangComplex][ToricTower-218],
  [New.Variety.TimesBNat.shortExact\_wangComplex][ToricTower-224]); Apache 2.0, Copyright 2026
  Anthropic, PBC. Generalized from free abelian functors $`\mathbb{Z}[Y]` to arbitrary
  abelian-group-valued functors on $`C \times B\mathbb{N}` via the exact induction adjunction
  $`\operatorname{ind} \dashv \operatorname{incl}^*`.

[ToricTower-77]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L77
[ToricTower-80]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L80
[ToricTower-83]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L83
[ToricTower-112]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L112
[ToricTower-199]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L199
[ToricTower-208]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L208
[ToricTower-218]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L218
[ToricTower-224]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/ToricTower.lean#L224
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Functor

universe t t' w v u

namespace CategoryTheory

/-- The product category $`C \times B\mathbb{N}`, where $`B\mathbb{N}` is the one-object category of
the additive monoid $`\mathbb{N}`. A functor on {lean}`TimesBNat C` is a functor on {lean}`C`
together with a natural endomorphism of it. -/
abbrev TimesBNat (C : Type u) : Type u := C × SingleObj (Multiplicative ℕ)

namespace TimesBNat

variable (C : Type u) [Category.{v} C]

/-- The projection functor $`C \times B\mathbb{N} \to C`. -/
abbrev proj : TimesBNat C ⥤ C := Prod.fst C (SingleObj (Multiplicative ℕ))

/-- The inclusion functor $`C \to C \times B\mathbb{N}` sending $`c` to $`(c, *)` and $`f` to
$`(f, 0)`. -/
abbrev incl : C ⥤ TimesBNat C := Prod.sectL C (SingleObj.star (Multiplicative ℕ))

/-- Restricting along {lean}`incl C` after projecting along {lean}`proj C` is the identity functor
on {lean}`C`. -/
@[simp]
lemma incl_comp_proj : incl C ⋙ proj C = 𝟭 C :=
  rfl

/-- The endomorphism {lean}`(𝟙 c, k)` of $`(c, *)` in {lean}`TimesBNat C`. -/
def shiftHom {C : Type u} [Category.{v} C] (c : C) (k : ℕ) :
    (c, SingleObj.star (Multiplicative ℕ)) ⟶ (c, SingleObj.star _) :=
  Prod.mkHom (𝟙 c) (Multiplicative.ofAdd k)

/-- The first component of {lean}`shiftHom c k` is {lean}`𝟙 c`. -/
@[simp]
lemma shiftHom_fst {C : Type u} [Category.{v} C] (c : C) (k : ℕ) :
    (shiftHom c k).fst = 𝟙 c := by
  rfl

/-- The second component of {lean}`shiftHom c k` is {lean}`Multiplicative.ofAdd k`. -/
@[simp]
lemma shiftHom_snd {C : Type u} [Category.{v} C] (c : C) (k : ℕ) :
    (shiftHom c k).snd = Multiplicative.ofAdd k := by
  rfl

/-- Shifting by $`0` is the identity morphism in {lean}`TimesBNat C`. -/
@[simp]
lemma shiftHom_zero {C : Type u} [Category.{v} C] (c : C) :
    shiftHom c 0 = 𝟙 (c, SingleObj.star (Multiplicative ℕ)) := by
  ext
  · rfl
  · exact ofAdd_zero

/-- Composing two shift endomorphisms adds their shifts. -/
@[reassoc]
lemma shiftHom_comp_shiftHom {C : Type u} [Category.{v} C] (c : C) (m n : ℕ) :
    shiftHom c m ≫ shiftHom c n = shiftHom c (m + n) := by
  ext
  · simp [shiftHom]
  · simp only [shiftHom, prod_comp, SingleObj.comp_as_mul, ofAdd_add]
    exact mul_comm (Multiplicative.ofAdd n) (Multiplicative.ofAdd m)

/-- Any morphism from {lean}`C` included into {lean}`TimesBNat C` commutes with {name}`shiftHom`. -/
@[reassoc]
lemma incl_map_comp_shiftHom {c d : C} (f : c ⟶ d) (k : ℕ) :
    (incl C).map f ≫ shiftHom d k = shiftHom c k ≫ (incl C).map f := by
  dsimp [incl, Prod.sectL]
  ext
  · simp [shiftHom]
  · simp [shiftHom, SingleObj.comp_as_mul, SingleObj.id_as_one]

/-- Decomposing {lean}`shiftHom p.fst k ≫ f` into {lean}`(incl C).map f.fst` followed by a shift. -/
@[reassoc]
lemma incl_map_comp_shiftHom_add {p q : TimesBNat C} (f : p ⟶ q) (k : ℕ) :
    (incl C).map f.fst ≫ shiftHom q.fst (k + Multiplicative.toAdd f.snd) =
      shiftHom p.fst k ≫ f := by
  dsimp [incl, Prod.sectL]
  ext
  · simp [shiftHom]
  · simp only [shiftHom, SingleObj.comp_as_mul, SingleObj.id_as_one, mul_one,
      ofAdd_add, ofAdd_toAdd]
    exact mul_comm (Multiplicative.ofAdd k) f.snd

/-- Applying {lean}`M.map (shiftHom c 0)` is the identity. -/
lemma map_shiftHom_zero_apply {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (c : C) (x : M.obj (c, SingleObj.star _)) :
    M.map (shiftHom c 0) x = x := by
  rw [shiftHom_zero, M.map_id, AddCommGrpCat.id_apply]

/-- Applying {lean}`M.map (shiftHom c m)` then {lean}`M.map (shiftHom c n)` equals applying
{lean}`M.map (shiftHom c (m + n))`. -/
lemma map_shiftHom_comp {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (c : C) (m n : ℕ)
    (x : M.obj (c, SingleObj.star _)) :
    M.map (shiftHom c n) (M.map (shiftHom c m) x) = M.map (shiftHom c (m + n)) x :=
  (ConcreteCategory.congr_hom (M.map_comp (shiftHom c m) (shiftHom c n)).symm x).trans <|
    by rw [shiftHom_comp_shiftHom]

/-- Shifting by $`k + 1` applies the unit shift {lean}`shiftHom c 1` followed by
{lean}`shiftHom c k`. -/
lemma map_shiftHom_succ {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (c : C) (k : ℕ)
    (x : M.obj (c, SingleObj.star _)) :
    M.map (shiftHom c (k + 1)) x = M.map (shiftHom c k) (M.map (shiftHom c 1) x) := by
  rw [map_shiftHom_comp, add_comm]

/-- Applying {lean}`M.map (shiftHom d k)` commutes with {lean}`M.map ((incl C).map f)`. -/
lemma map_incl_map_shiftHom_apply {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) {c d : C} (f : c ⟶ d) (k : ℕ)
    (x : M.obj (c, SingleObj.star _)) :
    M.map (shiftHom d k) (M.map ((incl C).map f) x) =
      M.map ((incl C).map f) (M.map (shiftHom c k) x) :=
  (ConcreteCategory.congr_hom (M.map_comp ((incl C).map f) (shiftHom d k)).symm x).trans <|
    (ConcreteCategory.congr_hom (congrArg M.map (incl_map_comp_shiftHom C f k)) x).trans <|
      ConcreteCategory.congr_hom (M.map_comp (shiftHom c k) ((incl C).map f)) x

/-- Applying {lean}`M.map ((incl C).map f.fst)` followed by
{lean}`M.map (shiftHom q.fst (k + Multiplicative.toAdd f.snd))` equals applying
{lean}`M.map (shiftHom p.fst k)` followed by {lean}`M.map f`. -/
lemma map_shiftHom_add_apply {C : Type u} [Category.{v} C]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w}) {p q : TimesBNat C} (f : p ⟶ q) (k : ℕ)
    (x : M.obj (p.fst, SingleObj.star _)) :
    M.map (shiftHom q.fst (k + Multiplicative.toAdd f.snd)) (M.map ((incl C).map f.fst) x) =
      M.map f (M.map (shiftHom p.fst k) x) :=
  (ConcreteCategory.congr_hom
    (M.map_comp ((incl C).map f.fst) (shiftHom q.fst (k + Multiplicative.toAdd f.snd))).symm
    x).trans <|
    (ConcreteCategory.congr_hom (congrArg M.map (incl_map_comp_shiftHom_add C f k)) x).trans <|
      ConcreteCategory.congr_hom (M.map_comp (shiftHom p.fst k) f) x

/-- The induction functor {lean}`(C ⥤ AddCommGrpCat) ⥤ (TimesBNat C ⥤ AddCommGrpCat)` sending $`N`
to $`(c, *) \mapsto (\mathbb{N} \to_0 N(c))`, with $`k \in \mathbb{N}` acting by translation
$`n \mapsto n + k`. -/
-- Exposed so `((ind C).obj N).obj p` is definitionally `AddCommGrpCat.of (ℕ →₀ N.obj p.fst)`
-- for the `Finsupp.single` API lemmas below.
@[expose] noncomputable def ind :
    (C ⥤ AddCommGrpCat.{w}) ⥤ (TimesBNat C ⥤ AddCommGrpCat.{w}) where
  obj N :=
    { obj p := AddCommGrpCat.of (ℕ →₀ N.obj p.fst)
      map f := AddCommGrpCat.ofHom
        ((Finsupp.mapDomain.addMonoidHom (· + Multiplicative.toAdd f.snd)).comp
          (Finsupp.mapRange.addMonoidHom (N.map f.fst).hom))
      map_id p := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ by
        simp [Finsupp.mapDomain_single, SingleObj.id_as_one]
      map_comp f g := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦
        AddMonoidHom.ext fun x ↦ by
          have hadd : Multiplicative.toAdd (f ≫ g).snd =
              Multiplicative.toAdd f.snd + Multiplicative.toAdd g.snd :=
            (toAdd_mul (g.snd : Multiplicative ℕ) (f.snd : Multiplicative ℕ)).trans (add_comm _ _)
          have hmap : (N.map (f ≫ g).fst) x = (N.map g.fst) ((N.map f.fst) x) :=
            ConcreteCategory.congr_hom (N.map_comp f.fst g.fst) x
          simp only [AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
            Finsupp.singleAddHom_apply, Finsupp.mapRange.addMonoidHom_apply,
            Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single]
          rw [hadd, add_assoc]
          exact congrArg (Finsupp.single _) hmap }
  map α :=
    { app p := AddCommGrpCat.ofHom (Finsupp.mapRange.addMonoidHom (α.app p.fst).hom)
      naturality p q f := AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦
        AddMonoidHom.ext fun x ↦ by
          simp [Finsupp.mapDomain_single, NatTrans.naturality_apply] }
  map_id N := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    Finsupp.addHom_ext' fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp
  map_comp α β := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    Finsupp.addHom_ext' fun _ ↦ AddMonoidHom.ext fun _ ↦ by simp

/-- On objects, {lean}`ind C` evaluates {lean}`N` at {lean}`p` to the finitely supported functions
{lean}`ℕ →₀ N.obj p.fst`. -/
lemma ind_obj_obj (N : C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C) :
    ((ind.{w} C).obj N).obj p = AddCommGrpCat.of (ℕ →₀ N.obj p.fst) :=
  rfl

/-- Two morphisms out of {lean}`((ind C).obj N).obj p` agree if they agree on all
$`\operatorname{single}(k, x)`. -/
lemma ind_hom_ext {C : Type u} [Category.{v} C] {N : C ⥤ AddCommGrpCat.{w}} {p : TimesBNat C}
    {A : AddCommGrpCat.{w}} {f g : ((ind.{w} C).obj N).obj p ⟶ A}
    (h : ∀ k x, f (Finsupp.single k x) = g (Finsupp.single k x)) : f = g :=
  AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ h k x

/-- On morphisms, {lean}`(ind C).obj N` sends $`\operatorname{single}(k, x)` to
{lean}`Finsupp.single (k + Multiplicative.toAdd f.snd) (N.map f.fst x)`. -/
@[simp]
lemma ind_obj_map_single (N : C ⥤ AddCommGrpCat.{w}) {p q : TimesBNat C} (f : p ⟶ q)
    (k : ℕ) (x : N.obj p.fst) :
    ((ind.{w} C).obj N).map f (Finsupp.single k x) =
      Finsupp.single (k + Multiplicative.toAdd f.snd) (N.map f.fst x) := by
  exact (AddCommGrpCat.ofHom_apply _ (Finsupp.single k x)).trans <| by
    simp [Finsupp.mapDomain_single]

/-- On natural transformations, {lean}`(ind C).map α` applies {lean}`α.app p.fst` pointwise via
{name}`Finsupp.mapRange`. -/
@[simp]
lemma ind_map_app_apply {N₁ N₂ : C ⥤ AddCommGrpCat.{w}} (α : N₁ ⟶ N₂) (p : TimesBNat C)
    (s : ℕ →₀ N₁.obj p.fst) :
    ((ind.{w} C).map α).app p s = Finsupp.mapRange (α.app p.fst) (map_zero _) s :=
  rfl

/-- On a single generator, {lean}`(ind C).map α` sends $`\operatorname{single}(k, x)` to
{lean}`Finsupp.single k (α.app p.fst x)`.
-/
lemma ind_map_app_single {N₁ N₂ : C ⥤ AddCommGrpCat.{w}} (α : N₁ ⟶ N₂) (p : TimesBNat C)
    (k : ℕ) (x : N₁.obj p.fst) :
    ((ind.{w} C).map α).app p (Finsupp.single k x) = Finsupp.single k (α.app p.fst x) := by
  rw [ind_map_app_apply, Finsupp.mapRange_single]

/-- The universal-property equivalence {lean}`((ind C).obj N ⟶ M) ≃ (N ⟶ incl C ⋙ M)`. -/
noncomputable def indHomEquiv
    (N : C ⥤ AddCommGrpCat.{w}) (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    ((ind.{w} C).obj N ⟶ M) ≃
      (N ⟶ ((whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)).obj M) where
  toFun φ :=
    { app c := AddCommGrpCat.ofHom (Finsupp.singleAddHom 0) ≫ φ.app (c, SingleObj.star _)
      naturality c d f := ConcreteCategory.hom_ext _ _ fun x ↦ by
        have h : φ.app (d, SingleObj.star _)
            (((ind.{w} C).obj N).map (Prod.mkHom f (𝟙 _)) (Finsupp.single 0 x)) =
            M.map (Prod.mkHom f (𝟙 _)) (φ.app (c, SingleObj.star _) (Finsupp.single 0 x)) :=
          ConcreteCategory.congr_hom (φ.naturality ((incl C).map f)) (Finsupp.single 0 x)
        rw [ind_obj_map_single] at h
        simp only [SingleObj.id_as_one, toAdd_one, add_zero] at h
        exact h }
  invFun ψ :=
    { app p := AddCommGrpCat.ofHom (Finsupp.liftAddHom fun k : ℕ ↦
        (ψ.app p.fst ≫ M.map (shiftHom p.fst k)).hom)
      naturality := fun ⟨c, ⟨⟩⟩ ⟨d, ⟨⟩⟩ f ↦ by
        dsimp [ind, incl, Prod.sectL]
        refine AddCommGrpCat.hom_ext <| Finsupp.addHom_ext' fun k ↦ AddMonoidHom.ext fun x ↦ ?_
        have hnat := ConcreteCategory.congr_hom (ψ.naturality f.fst) x
        dsimp [incl, Prod.sectL] at hnat
        simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
          Finsupp.singleAddHom_apply, Finsupp.mapRange.addMonoidHom_apply,
          Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single,
          Finsupp.liftAddHom_apply_single]
        exact (congrArg (M.map _) hnat).trans (map_shiftHom_add_apply M f k (ψ.app c x)) }
  left_inv φ := NatTrans.ext <| funext fun ⟨c, ⟨⟩⟩ ↦ ind_hom_ext fun k x ↦ by
    have h : φ.app (c, SingleObj.star _)
        (((ind.{w} C).obj N).map (shiftHom c k) (Finsupp.single 0 x)) =
        M.map (shiftHom c k) (φ.app (c, SingleObj.star _) (Finsupp.single 0 x)) :=
      ConcreteCategory.congr_hom (φ.naturality (shiftHom c k)) (Finsupp.single 0 x)
    rw [ind_obj_map_single] at h
    simp only [shiftHom_fst, shiftHom_snd, toAdd_ofAdd, zero_add, N.map_id,
      AddCommGrpCat.id_apply] at h
    exact (Finsupp.liftAddHom_apply_single _ k x).trans h.symm
  right_inv ψ := NatTrans.ext <| funext fun c ↦ by
    dsimp [ind, incl, Prod.sectL]
    refine AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ ?_
    simp only [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply,
      Finsupp.singleAddHom_apply, Finsupp.liftAddHom_apply_single]
    exact map_shiftHom_zero_apply M c (ψ.app c x)

/-- Evaluating {name}`indHomEquiv` on a morphism {lean}`φ` restricts along
$`x \mapsto \operatorname{single}(0, x)`. -/
lemma indHomEquiv_apply_app {C : Type u} [Category.{v} C]
    {N : C ⥤ AddCommGrpCat.{w}} {M : TimesBNat C ⥤ AddCommGrpCat.{w}}
    (φ : (ind.{w} C).obj N ⟶ M) (c : C) (x : N.obj c) :
    (indHomEquiv C N M φ).app c x = φ.app (c, SingleObj.star _) (Finsupp.single 0 x) := by
  rfl

/-- Evaluating {lean}`(indHomEquiv C N M).symm ψ` on a single generator
$`\operatorname{single}(k, x)`. -/
lemma indHomEquiv_symm_apply_app_single {C : Type u} [Category.{v} C]
    {N : C ⥤ AddCommGrpCat.{w}} {M : TimesBNat C ⥤ AddCommGrpCat.{w}}
    (ψ : N ⟶ ((whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)).obj M)
    (p : TimesBNat C) (k : ℕ) (x : N.obj p.fst) :
    ((indHomEquiv C N M).symm ψ).app p (Finsupp.single k x) =
      M.map (shiftHom p.fst k) (ψ.app p.fst x) :=
  Finsupp.liftAddHom_apply_single (fun n : ℕ ↦ (ψ.app p.fst ≫ M.map (shiftHom p.fst n)).hom) k x

/-- Induction {lean}`ind C` is left adjoint to restriction along {lean}`incl C`. -/
noncomputable def indAdj :
    ind.{w} C ⊣ (whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := indHomEquiv.{w} C
      homEquiv_naturality_left_symm := fun {_ _ Y} α ψ ↦ NatTrans.ext <| funext fun p ↦
        ind_hom_ext fun k x ↦ by
          let g : ℕ → _ →+ _ := fun n ↦ (ψ.app p.fst ≫ Y.map (shiftHom p.fst n)).hom
          exact (Finsupp.liftAddHom_apply_single _ k x).trans <|
            (Finsupp.liftAddHom_apply_single g k (α.app p.fst x)).symm.trans <|
              congrArg (Finsupp.liftAddHom g) (ind_map_app_single C α p k x).symm
      homEquiv_naturality_right _ _ := NatTrans.ext <| funext fun _ ↦
        ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

/-- The hom-set equivalence of {lean}`indAdj C` is {lean}`indHomEquiv C`. -/
@[simp]
lemma indAdj_homEquiv (N : C ⥤ AddCommGrpCat.{w}) (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (indAdj.{w} C).homEquiv N M = indHomEquiv.{w} C N M :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) N) M

/-- The unit of {name}`indAdj` sends {lean}`x` to {lean}`Finsupp.single (0 : ℕ) x`. -/
lemma indAdj_unit_app_app (N : C ⥤ AddCommGrpCat.{w}) (c : C) (x : N.obj c) :
    ((indAdj.{w} C).unit.app N).app c x = Finsupp.single 0 x := by
  -- Unfolds `Adjunction.mkOfHomEquiv`'s unit `homEquiv (𝟙 _)`.
  rfl

/-- The counit of {name}`indAdj` sends $`\operatorname{single}(k, x)` to
{lean}`M.map (shiftHom p.fst k) x`. -/
lemma indAdj_counit_app_app_single (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    ((indAdj.{w} C).counit.app M).app p (Finsupp.single k x) = M.map (shiftHom p.fst k) x := by
  -- Unfolds `Adjunction.mkOfHomEquiv`'s counit `(homEquiv).symm (𝟙 _)`.
  dsimp [indAdj]
  exact Finsupp.liftAddHom_apply_single (fun n : ℕ ↦ (M.map (shiftHom p.fst n)).hom) k x

instance : (ind.{w} C).IsLeftAdjoint := (indAdj.{w} C).isLeftAdjoint

instance : (ind.{w} C).Additive := (indAdj.{w} C).left_adjoint_additive

instance : (ind.{w} C).PreservesMonomorphisms where
  preserves f _ := by
    rw [NatTrans.mono_iff_mono_app]
    intro p
    rw [AddCommGrpCat.mono_iff_injective]
    have h : Function.Injective (f.app p.fst) :=
      (AddCommGrpCat.mono_iff_injective _).mp inferInstance
    exact Finsupp.mapRange_injective (f.app p.fst) (map_zero _) h

instance : PreservesFiniteLimits (ind.{w} C) :=
  (ind.{w} C).preservesFiniteLimits_of_preservesMonomorphisms

variable {C}

/-- The projection {lean}`(ind C).obj N ⟶ proj C ⋙ N` sending
$`\operatorname{single}(k, x) \mapsto x`. -/
noncomputable def indProj (N : C ⥤ AddCommGrpCat.{w}) : (ind.{w} C).obj N ⟶ proj C ⋙ N :=
  (indAdj.{w} C).counit.app (proj C ⋙ N)

/-- On a single generator, {lean}`indProj N` sends $`\operatorname{single}(k, x)` to {lean}`x`. -/
lemma indProj_app_single (N : C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : N.obj p.fst) :
    (indProj N).app p (Finsupp.single k x) = x :=
  (indAdj_counit_app_app_single C (proj C ⋙ N) p k x).trans <| by simp

/-- For any {lean}`N` and {lean}`F` in {lean}`C ⥤ AddCommGrpCat`, the projection
{lean}`(ind C).obj N ⟶ proj C ⋙ N` induces bijections
$`\operatorname{Ext}^n(N, F) \to \operatorname{Ext}^n(\operatorname{ind}(N), F \circ \operatorname{proj})`
in every degree. -/
theorem isExtComparisonBijective_indProj
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (TimesBNat C ⥤ AddCommGrpCat.{w})]
    (N F : C ⥤ AddCommGrpCat.{w}) :
    IsExtComparisonBijective.{t, t'} (proj C) (𝟙 (proj C ⋙ F)) (indProj N) := by
  rw [isExtComparisonBijective_iff]
  intro n
  have hcomp : ((indAdj.{w} C).extEquiv (X := N) (Y := proj C ⋙ F) (n := n)) ∘
      extComparison.{t, t'} (proj C) (𝟙 (proj C ⋙ F)) (indProj N) n = id := by
    funext x
    have h1 : extComparison.{t, t'} (proj C) (𝟙 (proj C ⋙ F)) (indProj N) n x =
        (Ext.mk₀ (indProj N)).comp
          (x.mapExactFunctor ((whiskeringLeft (TimesBNat C) C AddCommGrpCat.{w}).obj (proj C)))
          (zero_add n) :=
      (extComparison_apply _ _ _ _).trans <|
        congrArg ((Ext.mk₀ (indProj N)).comp · (zero_add n))
          (Ext.comp_mk₀_id (x.mapExactFunctor
            ((whiskeringLeft (TimesBNat C) C AddCommGrpCat.{w}).obj (proj C))))
    have hfun : (x.mapExactFunctor
        ((whiskeringLeft (TimesBNat C) C AddCommGrpCat.{w}).obj (proj C))).mapExactFunctor
        ((whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)) = x := by
      rw [← Ext.comp_mapExactFunctor]
      -- Since `incl C ⋙ proj C = 𝟭 C` definitionally (`incl_comp_proj`), whiskering along
      -- `proj C` followed by `incl C` is definitionally `𝟭 (C ⥤ AddCommGrpCat.{w})`.
      exact Ext.id_mapExactFunctor x
    have hunit : (indAdj.{w} C).unit.app N ≫
        ((whiskeringLeft C (TimesBNat C) AddCommGrpCat.{w}).obj (incl C)).map (indProj N) =
        𝟙 N :=
      -- Since `incl C ⋙ proj C = 𝟭 C` definitionally (`incl_comp_proj`),
      -- `incl C ⋙ proj C ⋙ N` is definitionally `N`.
      (indAdj.{w} C).right_triangle_components (proj C ⋙ N)
    rw [Function.comp_apply, id_eq, h1, Adjunction.extEquiv_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc, hfun]
    exact (congrArg (fun g : N ⟶ N ↦ (Ext.mk₀ g).comp x (zero_add n)) hunit).trans
      (Ext.mk₀_id_comp x)
  exact ((indAdj.{w} C).extEquiv.bijective.of_comp_iff' _).mp (hcomp ▸ Function.bijective_id)

/-- The action $`\gamma` of $`1 \in \mathbb{N}` on a functor {lean}`Y` on {lean}`TimesBNat C`, as an
endomorphism of its restriction {lean}`incl C ⋙ Y` to {lean}`C`: at $`c` it is
$`Y(\operatorname{shiftHom}(c, 1))`. -/
def actionOne {D : Type*} [Category* D] (Y : TimesBNat C ⥤ D) : incl C ⋙ Y ⟶ incl C ⋙ Y where
  app c := Y.map (shiftHom c 1)
  naturality _ _ f := (Y.map_comp _ _).symm.trans <|
    (congrArg Y.map (incl_map_comp_shiftHom C f 1)).trans (Y.map_comp _ _)

@[simp]
lemma actionOne_app {D : Type*} [Category* D] (Y : TimesBNat C ⥤ D) (c : C) :
    (actionOne Y).app c = Y.map (shiftHom c 1) :=
  (rfl)

/-- The action of $`1 \in \mathbb{N}` on {lean}`Y ⋙ G` is the image under {lean}`G` of the action on
{lean}`Y`. -/
lemma actionOne_comp {D D' : Type*} [Category* D] [Category* D'] (Y : TimesBNat C ⥤ D)
    (G : D ⥤ D') : actionOne (Y ⋙ G) = whiskerRight (actionOne Y) G :=
  (rfl)

/-- The objectwise homomorphism
$`\operatorname{single}(k, x) \mapsto \operatorname{single}(k, \gamma x) - \operatorname{single}(k + 1, x)`
underlying {forward}`wangSub`. -/
private noncomputable def wangSubHom (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C) :
    (ℕ →₀ M.obj (p.fst, SingleObj.star _)) →+ (ℕ →₀ M.obj (p.fst, SingleObj.star _)) :=
  Finsupp.mapRange.addMonoidHom (M.map (shiftHom p.fst 1)).hom -
    Finsupp.mapDomain.addMonoidHom Nat.succ

private lemma wangSubHom_single (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    wangSubHom M p (Finsupp.single k x) =
      Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x := by
  simp [wangSubHom, Finsupp.mapDomain_single]

/-- The first map of the Wang sequence:
$`\operatorname{single}(k, x) \mapsto \operatorname{single}(k, \gamma x) - \operatorname{single}(k + 1, x)`,
where $`\gamma = M(𝟙, 1)`. -/
noncomputable def wangSub (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (ind.{w} C).obj (incl C ⋙ M) ⟶ (ind.{w} C).obj (incl C ⋙ M) where
  app p := AddCommGrpCat.ofHom (wangSubHom M p)
  naturality := fun ⟨c, ⟨⟩⟩ ⟨d, ⟨⟩⟩ f ↦ ind_hom_ext fun k (x : M.obj (c, SingleObj.star _)) ↦ by
    have hl : wangSubHom M (d, SingleObj.star _)
        (((ind.{w} C).obj (incl C ⋙ M)).map f (Finsupp.single k x)) =
        Finsupp.single (k + Multiplicative.toAdd f.snd)
          (M.map ((incl C).map f.fst) (M.map (shiftHom c 1) x)) -
        Finsupp.single (k + 1 + Multiplicative.toAdd f.snd)
          (M.map ((incl C).map f.fst) x) :=
      (congrArg (wangSubHom M (d, SingleObj.star _))
        (ind_obj_map_single C (incl C ⋙ M) f k x)).trans <|
        (wangSubHom_single M (d, SingleObj.star _) _ _).trans <| by
          have hmap : ((incl C ⋙ M).map f.fst) x = M.map ((incl C).map f.fst) x := rfl
          rw [hmap, map_incl_map_shiftHom_apply, Nat.add_right_comm]
    have hr : ((ind.{w} C).obj (incl C ⋙ M)).map f
        (wangSubHom M (c, SingleObj.star _) (Finsupp.single k x)) =
        Finsupp.single (k + Multiplicative.toAdd f.snd)
          (M.map ((incl C).map f.fst) (M.map (shiftHom c 1) x)) -
        Finsupp.single (k + 1 + Multiplicative.toAdd f.snd)
          (M.map ((incl C).map f.fst) x) :=
      (congrArg (((ind.{w} C).obj (incl C ⋙ M)).map f)
        (wangSubHom_single M (c, SingleObj.star _) k x)).trans <|
        (_root_.map_sub (((ind.{w} C).obj (incl C ⋙ M)).map f).hom _ _).trans <|
          congrArg₂ (· - ·) (ind_obj_map_single C (incl C ⋙ M) f k _)
            (ind_obj_map_single C (incl C ⋙ M) f (k + 1) x)
    exact hl.trans hr.symm

/-- On a single generator, {lean}`wangSub M` sends $`\operatorname{single}(k, x)` to
{lean}`Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x`. -/
@[simp]
lemma wangSub_app_single (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    (wangSub M).app p (Finsupp.single k x) =
      Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x :=
  wangSubHom_single M p k x

/-- The second map of the Wang sequence: $`\operatorname{single}(k, x) \mapsto \gamma^k x`. -/
noncomputable def wangPow (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (ind.{w} C).obj (incl C ⋙ M) ⟶ M :=
  (indAdj.{w} C).counit.app M

/-- On a single generator, {lean}`wangPow M` sends $`\operatorname{single}(k, x)` to
{lean}`M.map (shiftHom p.fst k) x`. -/
@[simp]
lemma wangPow_app_single (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    (wangPow M).app p (Finsupp.single k x) = M.map (shiftHom p.fst k) x :=
  indAdj_counit_app_app_single C M p k x

/-- The two maps of the Wang sequence compose to zero. -/
@[reassoc (attr := simp)]
lemma wangSub_comp_wangPow (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    wangSub M ≫ wangPow M = 0 :=
  NatTrans.ext <| funext fun p ↦ ind_hom_ext fun k (x : M.obj (p.fst, SingleObj.star _)) ↦
    calc ((wangSub M ≫ wangPow M).app p) (Finsupp.single k x)
      _ = (wangPow M).app p ((wangSub M).app p (Finsupp.single k x)) := rfl
      _ = (wangPow M).app p
            (Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x) :=
          congrArg _ (wangSub_app_single M p k x)
      _ = 0 := (_root_.map_sub ((wangPow M).app p).hom _ _).trans <| sub_eq_zero.mpr <|
          (wangPow_app_single M p k _).trans <|
            (map_shiftHom_succ M p.fst k x).symm.trans (wangPow_app_single M p (k + 1) x).symm

/-- Through the projection {name}`indProj`, the first map of the Wang sequence is $`\gamma - 1`:
both sides send $`\operatorname{single}(k, x)` to $`\gamma x - x`. -/
@[reassoc]
lemma wangSub_comp_indProj (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    wangSub M ≫ indProj (incl C ⋙ M) =
      indProj (incl C ⋙ M) ≫ (proj C).whiskerLeft (actionOne M - 𝟙 (incl C ⋙ M)) :=
  NatTrans.ext <| funext fun p ↦ ind_hom_ext fun k (x : M.obj (p.fst, SingleObj.star _)) ↦
    calc (indProj (incl C ⋙ M)).app p ((wangSub M).app p (Finsupp.single k x))
      _ = (indProj (incl C ⋙ M)).app p
            (Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x) :=
          congrArg _ (wangSub_app_single M p k x)
      _ = M.map (shiftHom p.fst 1) x - x :=
          (_root_.map_sub ((indProj (incl C ⋙ M)).app p).hom _ _).trans <|
            congrArg₂ (· - ·) (indProj_app_single _ p k _)
              (indProj_app_single (incl C ⋙ M) p (k + 1) x)
      _ = ((proj C).whiskerLeft (actionOne M - 𝟙 (incl C ⋙ M))).app p
            ((indProj (incl C ⋙ M)).app p (Finsupp.single k x)) := by
          rw [indProj_app_single]
          simp only [Functor.comp_obj, Prod.fst_obj, Prod.sectL_obj, Functor.whiskerLeft_app,
            NatTrans.app_sub, actionOne_app, NatTrans.id_app, AddCommGrpCat.hom_sub,
            AddCommGrpCat.hom_id, AddMonoidHom.sub_apply, AddMonoidHom.id_apply]

/-- A map {lean}`φ : M ⟶ proj C ⋙ N` into a functor on which $`\mathbb{N}` acts trivially factors
the second map of the Wang sequence through the projection {name}`indProj`: both sides send
$`\operatorname{single}(k, x)` to $`\varphi x`. -/
@[reassoc]
lemma wangPow_comp {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {N : C ⥤ AddCommGrpCat.{w}}
    (φ : M ⟶ proj C ⋙ N) :
    wangPow M ≫ φ = indProj (incl C ⋙ M) ≫ (proj C).whiskerLeft ((incl C).whiskerLeft φ) :=
  NatTrans.ext <| funext fun p ↦ ind_hom_ext fun k (x : M.obj (p.fst, SingleObj.star _)) ↦
    calc φ.app p ((wangPow M).app p (Finsupp.single k x))
      _ = φ.app p (M.map (shiftHom p.fst k) x) := congrArg _ (wangPow_app_single M p k x)
      _ = N.map (𝟙 p.fst) (φ.app (p.fst, SingleObj.star _) x) :=
          NatTrans.naturality_apply φ (shiftHom p.fst k) x
      _ = ((proj C).whiskerLeft ((incl C).whiskerLeft φ)).app p
            ((indProj (incl C ⋙ M)).app p (Finsupp.single k x)) := by
          rw [indProj_app_single, N.map_id]
          simp only [Functor.whiskerLeft_app, Prod.fst_obj, Prod.sectL_obj, AddCommGrpCat.hom_id,
            AddMonoidHom.id_apply]

/-- The Wang short complex
$`\operatorname{ind}(M \circ \operatorname{incl}) \to \operatorname{ind}(M \circ \operatorname{incl}) \to M`.
-/
noncomputable abbrev wangComplex (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    ShortComplex (TimesBNat C ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk (wangSub M) (wangPow M) (wangSub_comp_wangPow M)

/-- The objectwise retraction on {lean}`ℕ →₀ M.obj p` splitting the Wang sequence at {lean}`p`,
defined recursively by $`\operatorname{single}(0, x) \mapsto 0` and
$`\operatorname{single}(k + 1, x) \mapsto \operatorname{ret}(\operatorname{single}(k, \gamma x)) - \operatorname{single}(k, x)`.
-/
private noncomputable def wangRet (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C) :
    AddCommGrpCat.of (ℕ →₀ M.obj (p.fst, SingleObj.star _)) ⟶
      AddCommGrpCat.of (ℕ →₀ M.obj (p.fst, SingleObj.star _)) :=
  AddCommGrpCat.ofHom <| Finsupp.liftAddHom <|
    Nat.rec 0 fun k ih ↦ ih.comp (M.map (shiftHom p.fst 1)).hom - Finsupp.singleAddHom k

/-- {name}`wangRet` vanishes on degree-0 generators. -/
@[simp]
private lemma wangRet_single_zero (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (x : M.obj (p.fst, SingleObj.star _)) :
    wangRet M p (Finsupp.single 0 x) = 0 :=
  Finsupp.liftAddHom_apply_single _ 0 x

/-- Recursion formula for {name}`wangRet` on {lean}`Finsupp.single (k + 1) x`. -/
@[simp]
private lemma wangRet_single_succ (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    wangRet M p (Finsupp.single (k + 1) x) =
      wangRet M p (Finsupp.single k (M.map (shiftHom p.fst 1) x)) - Finsupp.single k x :=
  (Finsupp.liftAddHom_apply_single _ (k + 1) x).trans <|
    congrArg (· - Finsupp.single k x) (Finsupp.liftAddHom_apply_single _ k _).symm

/-- The explicit objectwise splitting of {lean}`wangComplex M` at {lean}`p`, with retraction
{lean}`wangRet M p` and section $`x \mapsto \operatorname{single}(0, x)`. -/
noncomputable def wangSplitting (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C) :
    ShortComplex.Splitting ((wangComplex M).map ((evaluation _ _).obj p)) where
  r := wangRet M p
  s := AddCommGrpCat.ofHom (Finsupp.singleAddHom 0)
  f_r := ind_hom_ext fun k (x : M.obj (p.fst, SingleObj.star _)) ↦
    calc (((wangComplex M).map ((evaluation _ _).obj p)).f ≫ wangRet M p)
          (Finsupp.single k x)
      _ = wangRet M p ((wangSub M).app p (Finsupp.single k x)) := rfl
      _ = wangRet M p
            (Finsupp.single k (M.map (shiftHom p.fst 1) x) - Finsupp.single (k + 1) x) :=
          congrArg _ (wangSub_app_single M p k x)
      _ = Finsupp.single k x := by rw [_root_.map_sub, wangRet_single_succ, sub_sub_cancel]
  s_g := ConcreteCategory.hom_ext _ _ fun x ↦
    (wangPow_app_single M p 0 x).trans (map_shiftHom_zero_apply M p.fst x)
  id := ind_hom_ext fun k x ↦ by
    suffices ∀ n (y : M.obj (p.fst, SingleObj.star _)),
        wangSubHom M p (wangRet M p (Finsupp.single n y)) +
          Finsupp.single (0 : ℕ) (M.map (shiftHom p.fst n) y) =
        Finsupp.single n y from
      (congrArg (wangSubHom M p (wangRet M p (Finsupp.single k x)) + ·)
        (congrArg (Finsupp.single 0) (wangPow_app_single M p k x))).trans (this k x)
    intro n y
    induction n generalizing y with
    | zero =>
      rw [wangRet_single_zero, _root_.map_zero, zero_add, map_shiftHom_zero_apply]
    | succ n ih =>
      rw [wangRet_single_succ, _root_.map_sub, wangSubHom_single, map_shiftHom_succ M p.fst n y,
        sub_add_eq_add_sub, ih (M.map (shiftHom p.fst 1) y), sub_sub_cancel]

/-- The section of {lean}`wangSplitting M p` sends {lean}`x` to {lean}`Finsupp.single (0 : ℕ) x`. -/
lemma wangSplitting_s_apply (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (x : M.obj p) :
    (wangSplitting M p).s x = Finsupp.single 0 x := by
  rfl

/-- The retraction of {lean}`wangSplitting M p` vanishes on degree-0 generators. -/
lemma wangSplitting_r_single_zero (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (x : M.obj (p.fst, SingleObj.star _)) :
    (wangSplitting M p).r (Finsupp.single 0 x) = 0 :=
  wangRet_single_zero M p x

/-- Recursion formula for the retraction of {lean}`wangSplitting M p` on
{lean}`Finsupp.single (k + 1) x`. -/
lemma wangSplitting_r_single_succ (M : TimesBNat C ⥤ AddCommGrpCat.{w}) (p : TimesBNat C)
    (k : ℕ) (x : M.obj (p.fst, SingleObj.star _)) :
    (wangSplitting M p).r (Finsupp.single (k + 1) x) =
      Sub.sub ((wangSplitting M p).r (Finsupp.single k (M.map (shiftHom p.fst 1) x)))
        (Finsupp.single k x) :=
  wangRet_single_succ M p k x

/-- For any {lean}`M : TimesBNat C ⥤ AddCommGrpCat`, the Wang sequence
$`0 \to \operatorname{ind}(M \circ \operatorname{incl}) \to \operatorname{ind}(M \circ \operatorname{incl}) \to M \to 0`
is short exact. -/
theorem shortExact_wangComplex (M : TimesBNat C ⥤ AddCommGrpCat.{w}) :
    (wangComplex M).ShortExact :=
  ShortComplex.shortExact_of_forall_evaluation _ fun p ↦ (wangSplitting M p).shortExact

end TimesBNat

end CategoryTheory
