/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Pullbacks
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of schemes over a base are local on the base

Let $`D \colon I \to \operatorname{Scheme}` be a diagram over a connected category, all of whose
members lie over a scheme $`X` compatibly with the transition maps, and let $`c` be a cone over
$`D`. Being a limit cone can be checked over an open cover $`\mathcal{U}` of $`X`: if, for every
member $`\mathcal{U}_k` of the cover, the base changes $`D_j \times_X \mathcal{U}_k` form a diagram
$`E_k`, and a cone $`e_k` over $`E_k` maps to $`c` with point the base change
$`\operatorname{pt}(c) \times_X \mathcal{U}_k`, and $`e_k` is a limit cone of $`E_k`, then $`c` is a
limit cone of $`D`.

This is how the limit of a system of schemes affine over $`X` is identified from its restrictions
to the affine opens of $`X`, as in the construction of absolute Noetherian approximation (Stacks,
Proposition 32.5.4 (01ZA)).

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.OpenCover.isLimitOfIsPullback`: a cone over a connected diagram
  of schemes over $`X` is a limit cone if its base changes to the members of an open cover of $`X`
  are.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.OpenCover

variable {I : Type*} [Category* I] [IsConnected I] {X : Scheme.{u}} {D : I ⥤ Scheme.{u}}
  (𝒰 : X.OpenCover) (p : D ⟶ (Functor.const I).obj X) {c : Cone D}
  {E : 𝒰.I₀ → I ⥤ Scheme.{u}} (α : ∀ k, E k ⟶ D)
  (γ : ∀ k, E k ⟶ (Functor.const I).obj (𝒰.X k))
  (hα : ∀ k j, IsPullback ((γ k).app j) ((α k).app j) (𝒰.f k) (p.app j))
  {e : ∀ k, Cone (E k)} (β : ∀ k, (Cone.postcompose (α k)).obj (e k) ⟶ c)
  (hβ : ∀ k, ∃ j, IsPullback ((e k).π.app j) (β k).hom ((α k).app j) (c.π.app j))

/-- The composite of the legs of a cone with a morphism to a constant diagram does not depend on
the leg, as the indexing category is connected. -/
private lemma π_comp_app_eq {F : I ⥤ Scheme.{u}} {Y : Scheme.{u}}
    (δ : F ⟶ (Functor.const I).obj Y) (s : Cone F) (j j' : I) :
    s.π.app j ≫ δ.app j = s.π.app j' ≫ δ.app j' :=
  nat_trans_from_is_connected (s.π ≫ δ) j j'

omit [IsConnected I] in
/-- The cone morphism {lean}`β k` is compatible with the legs of $`e_k` and of {lean}`c`. -/
@[reassoc]
private lemma β_hom_comp_π (k : 𝒰.I₀) (j : I) :
    (β k).hom ≫ c.π.app j = (e k).π.app j ≫ (α k).app j :=
  (β k).w j

include hα hβ in
/-- (Implementation) Morphisms to {lean}`c.pt` are determined by their composites with the legs of
{lean}`c`, because over each $`\mathcal{U}_k` they factor through the limit cone $`e_k`. -/
private lemma hom_ext_of_isLimit (he : ∀ k, IsLimit (e k)) {W : Scheme.{u}} {g g' : W ⟶ c.pt}
    (h : ∀ j, g ≫ c.π.app j = g' ≫ c.π.app j) : g = g' := by
  let j₀ := Classical.arbitrary I
  refine Scheme.Cover.hom_ext (𝒰.pullback₁ (g ≫ c.π.app j₀ ≫ p.app j₀)) _ _ fun k ↦ ?_
  obtain ⟨j, hj⟩ := hβ k
  -- The restriction of a morphism `g''` with the same legs as `g` to `W ×_X 𝒰ₖ` factors through
  -- `(e k).pt`, by a morphism whose composites with `eₖ` are fixed by the legs of `g`.
  have key (g'' : W ⟶ c.pt) (h'' : ∀ j, g'' ≫ c.π.app j = g ≫ c.π.app j) :
      ∃ φ : pullback (g ≫ c.π.app j₀ ≫ p.app j₀) (𝒰.f k) ⟶ (e k).pt,
        φ ≫ (β k).hom = pullback.fst _ _ ≫ g'' ∧
          ∀ j', φ ≫ (e k).π.app j' ≫ (γ k).app j' = pullback.snd _ _ := by
    have w : pullback.snd (g ≫ c.π.app j₀ ≫ p.app j₀) (𝒰.f k) ≫ 𝒰.f k =
        (pullback.fst _ _ ≫ g'' ≫ c.π.app j) ≫ p.app j := by
      rw [Category.assoc, Category.assoc, π_comp_app_eq p c j j₀, reassoc_of% h'',
        pullback.condition]
    refine ⟨hj.lift ((hα k j).lift _ _ w) (pullback.fst _ _ ≫ g'') (by simp), hj.lift_snd _ _ _,
      fun j' ↦ ?_⟩
    rw [π_comp_app_eq (γ k) (e k) j' j, hj.lift_fst_assoc, (hα k j).lift_fst]
  obtain ⟨φ, hφ, hφγ⟩ := key g fun _ ↦ rfl
  obtain ⟨φ', hφ', hφγ'⟩ := key g' fun j ↦ (h j).symm
  have : φ = φ' := (he k).hom_ext fun j' ↦ (hα k j').hom_ext
    (by rw [Category.assoc, Category.assoc, hφγ, hφγ'])
    (by rw [Category.assoc, Category.assoc, ← β_hom_comp_π 𝒰 α β k j', reassoc_of% hφ,
      reassoc_of% hφ', h])
  exact hφ.symm.trans (this ▸ hφ')

/-- (Implementation) The legs of the base change $`\operatorname{pt}(s) \times_X \mathcal{U}_k` of a
cone {lean}`s` over {lean}`D`, as morphisms to the members of $`E_k`. -/
private noncomputable def pullbackConeπ (s : Cone D) (k : 𝒰.I₀) (j : I) :
    pullback (s.π.app (Classical.arbitrary I) ≫ p.app _) (𝒰.f k) ⟶ (E k).obj j :=
  (hα k j).lift (pullback.snd _ _) (pullback.fst _ _ ≫ s.π.app j) <| by
    rw [Category.assoc, π_comp_app_eq p s j, pullback.condition]

@[reassoc]
private lemma pullbackConeπ_γ (s : Cone D) (k : 𝒰.I₀) (j : I) :
    pullbackConeπ 𝒰 p α γ hα s k j ≫ (γ k).app j = pullback.snd _ _ :=
  (hα k j).lift_fst _ _ _

@[reassoc]
private lemma pullbackConeπ_α (s : Cone D) (k : 𝒰.I₀) (j : I) :
    pullbackConeπ 𝒰 p α γ hα s k j ≫ (α k).app j = pullback.fst _ _ ≫ s.π.app j :=
  (hα k j).lift_snd _ _ _

/-- (Implementation) The base change $`\operatorname{pt}(s) \times_X \mathcal{U}_k` of a cone
{lean}`s` over {lean}`D`, as a cone over $`E_k`. -/
private noncomputable def pullbackCone (s : Cone D) (k : 𝒰.I₀) : Cone (E k) where
  pt := pullback (s.π.app (Classical.arbitrary I) ≫ p.app _) (𝒰.f k)
  π.app j := pullbackConeπ 𝒰 p α γ hα s k j
  π.naturality j j' f := (hα k j').hom_ext
    (by simp [pullbackConeπ_γ])
    (by simp [pullbackConeπ_α, pullbackConeπ_α_assoc])

/-- (Implementation) The lift of the base change of a cone {lean}`s` over {lean}`D` to
$`\mathcal{U}_k`, composed with {lean}`β k`. -/
private noncomputable def liftLocal (he : ∀ k, IsLimit (e k)) (s : Cone D) (k : 𝒰.I₀) :
    pullback (s.π.app (Classical.arbitrary I) ≫ p.app _) (𝒰.f k) ⟶ c.pt :=
  (he k).lift (pullbackCone 𝒰 p α γ hα s k) ≫ (β k).hom

/-- (Implementation) The legs of {lean}`c` after {name}`liftLocal` are those of {lean}`s` on
$`\operatorname{pt}(s) \times_X \mathcal{U}_k`. -/
private lemma liftLocal_π (he : ∀ k, IsLimit (e k)) (s : Cone D) (k : 𝒰.I₀) (j : I) :
    liftLocal 𝒰 p α γ hα β he s k ≫ c.π.app j = pullback.fst _ _ ≫ s.π.app j :=
  (Category.assoc _ _ _).trans <| (whisker_eq _ (β_hom_comp_π 𝒰 α β k j)).trans <|
    ((he k).fac_assoc _ j _).trans (pullbackConeπ_α 𝒰 p α γ hα s k j)

/-- (Implementation) The morphism {lean}`s.pt ⟶ c.pt` glued from the {name}`liftLocal` over the base
change of {lean}`𝒰` to {lean}`s.pt`. -/
private noncomputable def glueLift (he : ∀ k, IsLimit (e k)) (s : Cone D) : s.pt ⟶ c.pt :=
  Scheme.Cover.glueMorphisms (𝒰.pullback₁ (s.π.app (Classical.arbitrary I) ≫ p.app _))
    (liftLocal 𝒰 p α γ hα β he s) fun k l ↦ hom_ext_of_isLimit 𝒰 p α γ hα β hβ he fun j ↦
      (Category.assoc _ _ _).trans <|
        ((whisker_eq _ (liftLocal_π 𝒰 p α γ hα β he s k j)).trans
          (pullback.condition_assoc _)).trans <|
        (whisker_eq _ (liftLocal_π 𝒰 p α γ hα β he s l j).symm).trans (Category.assoc _ _ _).symm

/-- (Implementation) {name}`glueLift` is compatible with the legs of {lean}`s` and of {lean}`c`. -/
private lemma glueLift_π (he : ∀ k, IsLimit (e k)) (s : Cone D) (j : I) :
    glueLift 𝒰 p α γ hα β hβ he s ≫ c.π.app j = s.π.app j :=
  Scheme.Cover.hom_ext (𝒰.pullback₁ (s.π.app (Classical.arbitrary I) ≫ p.app _)) _ _ fun k ↦
    (Scheme.Cover.ι_glueMorphisms_assoc _ _ _ k _).trans (liftLocal_π 𝒰 p α γ hα β he s k j)

/-- *Limits of schemes over {lean}`X` are local on {lean}`X`.* Let {lean}`D` be a diagram over a
connected category with a morphism {lean}`p` to the constant diagram {lean}`X`, and let {lean}`𝒰` be
an open cover of {lean}`X`. Suppose that for every $`k`, the diagram $`E_k` is the base change of
{lean}`D` along $`\mathcal{U}_k \longrightarrow X` (through {lean}`α` and {lean}`γ`), and that
$`\beta k` is a morphism of cones from $`e_k` to {lean}`c` exhibiting the point of $`e_k` as the
base change of that of {lean}`c` (cartesian at one stage). If every $`e_k` is a limit cone, then
{lean}`c` is a limit cone. -/
noncomputable def isLimitOfIsPullback (he : ∀ k, IsLimit (e k)) : IsLimit c where
  lift := glueLift 𝒰 p α γ hα β hβ he
  fac := glueLift_π 𝒰 p α γ hα β hβ he
  uniq s _ hm := hom_ext_of_isLimit 𝒰 p α γ hα β hβ he fun j ↦
    (hm j).trans (glueLift_π 𝒰 p α γ hα β hβ he s j).symm

end AlgebraicGeometry.Scheme.OpenCover
