/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preorder.CommSq
public import TauCeti.CategoryTheory.Subfunctor.Basic
public import TauCeti.CategoryTheory.Subfunctor.MayerVietoris
public import TauCeti.CategoryTheory.Subfunctor.RelativeFree
import Mathlib.Algebra.Category.Grp.Biproducts
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

set_option doc.verso true

/-!
# The relative Mayer–Vietoris sequence of relative free abelian functors

For a subfunctor $`U` of $`V`, the relative free abelian functors
$`\mathbb{Z}[W] / \mathbb{Z}[U \cap W]` of the pairs $`(W, U \cap W)`, for $`W` a subfunctor of
$`V`, form a functor {forward}`CategoryTheory.Subfunctor.relFreeInter` (of $`U`) on the lattice
of subfunctors of $`V`. Its squares $`W \sqcap W' \to W, W' \to W \sqcup W'` give short exact
Mayer–Vietoris sequences.

## Main results

* {forward}`CategoryTheory.Subfunctor.relFreeInter`: the functor
  $`W \mapsto \mathbb{Z}[W] / \mathbb{Z}[U \cap W]`.
* {forward}`CategoryTheory.Subfunctor.shortExact_relFreeInter_mayerVietoris`: the relative
  Mayer–Vietoris sequence
  $$`0 \to \mathbb{Z}[A \sqcap B] / \mathbb{Z}[U \cap (A \sqcap B)] \to \mathbb{Z}[A] / \mathbb{Z}[U \cap A] \boxplus \mathbb{Z}[B] / \mathbb{Z}[U \cap B] \to \mathbb{Z}[A \sqcup B] / \mathbb{Z}[U \cap (A \sqcup B)] \to 0`
  is short exact.

The relative sequence is the cokernel of the map from the absolute Mayer–Vietoris sequence of
$`U \sqcap A` and $`U \sqcap B` to that of $`A` and $`B`
({name}`CategoryTheory.Subfunctor.shortExact_mayerVietorisShortComplex`), which is short exact by
the snake lemma ({name}`CategoryTheory.ShortComplex.ShortExact.of_isColimit_cokernelCofork`).

## References

* ShortProof: grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC), file
  [grh/src/Lib/Cohomology/Etale/RelativeChains.lean][RelativeChains]: the Mayer–Vietoris step of
  [New.Variety.relFreeAb.eq\_zero\_and\_exists\_glued\_of\_iSup][RelativeChains-390] and
  [New.Variety.relFreeAb.exists\_glued\_class][RelativeChains-459].

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[RelativeChains]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean
[RelativeChains-390]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean#L390
[RelativeChains-459]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean#L459
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {V : C ⥤ Type w} (U : Subfunctor V)

/-- The relative free abelian functor $`\mathbb{Z}[W] / \mathbb{Z}[U \cap W]` of the pair
$`(W, U \cap W)`, as a functor of the subfunctor $`W` of {lean}`V`, with the maps induced by the
inclusions. -/
noncomputable abbrev relFreeInter : Subfunctor V ⥤ C ⥤ AddCommGrpCat.{w} where
  obj W := cokernel (Functor.whiskerRight (U.preimage W.ι).ι AddCommGrpCat.free)
  map {A B} f := (U.preimage A.ι).relativeFreeMap (U.preimage B.ι) (homOfLe (leOfHom f))
    (U.preimage_ι_le_preimage_homOfLe (leOfHom f))
  map_id A := relativeFreeMap_id (U.preimage A.ι)
  map_comp _ _ := (cancel_epi (cokernel.π _)).1 (by
    simp only [π_comp_relativeFreeMap, π_comp_relativeFreeMap_assoc,
      ← Functor.whiskerRight_comp_assoc, homOfLe_comp_homOfLe])

/-- $`\mathbb{Z}[\emptyset] / \mathbb{Z}[U \cap \emptyset]` is zero. -/
theorem isZero_relFreeInter_bot : IsZero (U.relFreeInter.obj ⊥) :=
  have := (isZero_free_bot (Y := V)).epi
    (Functor.whiskerRight (U.preimage (⊥ : Subfunctor V).ι).ι AddCommGrpCat.free)
  isZero_cokernel_of_epi _

/-- The map
$`\mathbb{Z}[A] / \mathbb{Z}[U \cap A] \longrightarrow \mathbb{Z}[B] / \mathbb{Z}[U \cap B]`
followed by the map to $`\mathbb{Z}[V] / \mathbb{Z}[U]` is the map from {lean}`A`. -/
@[reassoc]
theorem relFreeInter_map_comp_relativeFreeMap {A B : Subfunctor V} (h : A ≤ B) :
    U.relFreeInter.map (homOfLE h) ≫ (U.preimage B.ι).relativeFreeMap U B.ι le_rfl =
      (U.preimage A.ι).relativeFreeMap U A.ι le_rfl := by
  simp [homOfLe_ι]

variable {U}

/-- The preimage of $`(U \sqcap A) \sqcap (U \sqcap B)` in $`A \sqcap B` is that of {lean}`U`. -/
private lemma preimage_ι_inf_inf_inf {A B : Subfunctor V} :
    (U ⊓ A ⊓ (U ⊓ B)).preimage (A ⊓ B).ι = U.preimage (A ⊓ B).ι :=
  preimage_ι_eq_of_inf_eq _ _ _ (by
    rw [inf_inf_inf_comm U A U B, inf_idem U, inf_assoc, inf_idem (A ⊓ B)])

/-- The preimage of $`(U \sqcap A) \sqcup (U \sqcap B)` in $`A \sqcup B` is that of {lean}`U`. -/
private lemma preimage_ι_sup_inf_inf {A B : Subfunctor V} :
    (U ⊓ A ⊔ U ⊓ B).preimage (A ⊔ B).ι = U.preimage (A ⊔ B).ι :=
  preimage_ι_eq_of_inf_eq _ _ _ (le_antisymm
    (le_inf (inf_le_left.trans (sup_le (inf_le_left : U ⊓ A ≤ U) inf_le_left)) inf_le_right)
    (le_inf (inf_sup_left U A B).le inf_le_right))

/-- The Mayer–Vietoris short complex
$`\mathbb{Z}[A \sqcap B] \longrightarrow \mathbb{Z}[A] \boxplus \mathbb{Z}[B] \longrightarrow \mathbb{Z}[A \sqcup B]`
of {name}`Subfunctor.mayerVietorisShortComplex`, with its maps written out. -/
private noncomputable abbrev mayerVietorisMk (A B : Subfunctor V) :
    ShortComplex (C ⥤ AddCommGrpCat.{w}) :=
  ShortComplex.mk
    (biprod.lift (Functor.whiskerRight (homOfLe (inf_le_left : A ⊓ B ≤ A)) AddCommGrpCat.free)
      (-Functor.whiskerRight (homOfLe (inf_le_right : A ⊓ B ≤ B)) AddCommGrpCat.free))
    (biprod.desc (Functor.whiskerRight (homOfLe (le_sup_left : A ≤ A ⊔ B)) AddCommGrpCat.free)
      (Functor.whiskerRight (homOfLe (le_sup_right : B ≤ A ⊔ B)) AddCommGrpCat.free))
    (A.mayerVietorisShortComplex B).zero

variable (U)

/-- *Relative Mayer–Vietoris.* For subfunctors $`A, B` of {lean}`V`, the sequence
$`0 \longrightarrow \mathbb{Z}[A \sqcap B] / \mathbb{Z}[U \cap (A \sqcap B)] \longrightarrow \mathbb{Z}[A] / \mathbb{Z}[U \cap A] \boxplus \mathbb{Z}[B] / \mathbb{Z}[U \cap B] \longrightarrow \mathbb{Z}[A \sqcup B] / \mathbb{Z}[U \cap (A \sqcup B)] \longrightarrow 0`
is short exact. -/
theorem shortExact_relFreeInter_mayerVietoris (A B : Subfunctor V) :
    (U.relFreeInter.commSq_map_homOfLE_inf_sup A B).shortComplex.ShortExact := by
  -- The snake lemma for the inclusion `v` of the absolute Mayer–Vietoris sequence of
  -- `U ⊓ A, U ⊓ B` into that of `A, B`, and the quotient map `π` onto the relative sequence.
  have h₁ : U ⊓ A ⊓ (U ⊓ B) ≤ A ⊓ B := inf_le_inf inf_le_right inf_le_right
  have h₃ : U ⊓ A ⊔ U ⊓ B ≤ A ⊔ B := sup_le_sup inf_le_right inf_le_right
  let L₁ := mayerVietorisMk (U ⊓ A) (U ⊓ B)
  let L₂ := mayerVietorisMk A B
  let L₃ := ShortComplex.mk
    (biprod.lift (U.relFreeInter.map (homOfLE (inf_le_left : A ⊓ B ≤ A)))
      (-U.relFreeInter.map (homOfLE (inf_le_right : A ⊓ B ≤ B))))
    (biprod.desc (U.relFreeInter.map (homOfLE (le_sup_left : A ≤ A ⊔ B)))
      (U.relFreeInter.map (homOfLE (le_sup_right : B ≤ A ⊔ B))))
    (U.relFreeInter.commSq_map_homOfLE_inf_sup A B).shortComplex.zero
  have hL₁ : L₁.ShortExact := (U ⊓ A).shortExact_mayerVietorisShortComplex (U ⊓ B)
  have hL₂ : L₂.ShortExact := A.shortExact_mayerVietorisShortComplex B
  let v : L₁ ⟶ L₂ :=
    { τ₁ := Functor.whiskerRight (homOfLe h₁) AddCommGrpCat.free
      τ₂ := biprod.map (Functor.whiskerRight (homOfLe (inf_le_right : U ⊓ A ≤ A))
        AddCommGrpCat.free) (Functor.whiskerRight (homOfLe (inf_le_right : U ⊓ B ≤ B))
        AddCommGrpCat.free)
      τ₃ := Functor.whiskerRight (homOfLe h₃) AddCommGrpCat.free
      comm₁₂ := by
        apply biprod.hom_ext <;> simp [L₁, L₂, ← Functor.whiskerRight_comp, homOfLe_comp_homOfLe]
      comm₂₃ := by
        apply biprod.hom_ext' <;> simp [L₁, L₂, ← Functor.whiskerRight_comp, homOfLe_comp_homOfLe] }
  let π : L₂ ⟶ L₃ :=
    { τ₁ := cokernel.π _
      τ₂ := biprod.map (cokernel.π _) (cokernel.π _)
      τ₃ := cokernel.π _
      comm₁₂ := by apply biprod.hom_ext <;> simp [L₂, L₃]
      comm₂₃ := by apply biprod.hom_ext' <;> simp [L₂, L₃] }
  have e₁ := preimage_ι_inf_inf_inf (U := U) (A := A) (B := B)
  have e₂ : (U ⊓ A).preimage A.ι = U.preimage A.ι := preimage_ι_eq_of_inf_eq _ _ _ (by simp)
  have e₂' : (U ⊓ B).preimage B.ι = U.preimage B.ι := preimage_ι_eq_of_inf_eq _ _ _ (by simp)
  have e₃ := preimage_ι_sup_inf_inf (U := U) (A := A) (B := B)
  have hw : v ≫ π = 0 := by
    refine ShortComplex.hom_ext _ _ ?_ ?_ ?_
    · exact whiskerRight_homOfLe_comp_cokernel_π_eq_zero h₁ e₁
    · apply biprod.hom_ext' <;>
        simp [v, π, whiskerRight_homOfLe_comp_cokernel_π_eq_zero_assoc _ e₂,
          whiskerRight_homOfLe_comp_cokernel_π_eq_zero_assoc _ e₂']
    · exact whiskerRight_homOfLe_comp_cokernel_π_eq_zero h₃ e₃
  have := hL₁.epi_g
  have : Mono v.τ₃ := inferInstanceAs (Mono (Functor.whiskerRight (homOfLe h₃) _))
  refine (hL₂.of_isColimit_cokernelCofork (L₃ := L₃) hL₁.exact v π hw ?_ :)
  apply ShortComplex.isColimitOfIsColimitπ <;>
    apply (CokernelCofork.isColimitMapCoconeEquiv _ _).invFun
  · exact isColimitCokernelCoforkHomOfLe h₁ e₁
  · exact CokernelCofork.isColimitBiprod (isColimitCokernelCoforkHomOfLe _ e₂)
      (isColimitCokernelCoforkHomOfLe _ e₂')
  · exact isColimitCokernelCoforkHomOfLe h₃ e₃

end CategoryTheory.Subfunctor
