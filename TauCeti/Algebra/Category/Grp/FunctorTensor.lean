/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.Grp.TensorProduct
public import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

set_option doc.verso true

/-!
# Objectwise tensor products of functors to abelian groups

For functors $`M` and $`N` from $`C` to {name}`AddCommGrpCat`,
{forward}`CategoryTheory.objectwiseTensor` gives their objectwise tensor product
$`M \otimes N \colon c \mapsto M(c) \otimes_{\mathbb{Z}} N(c)`, as a bifunctor, additive in each
variable. Its action on pure tensors is computed by
{forward}`CategoryTheory.objectwiseTensor.obj_obj_map_tmul`,
{forward}`CategoryTheory.objectwiseTensor.obj_map_app_tmul` and
{forward}`CategoryTheory.objectwiseTensor.map_app_app_tmul`, and it commutes with restriction along
a functor $`\varphi \colon C' \to C` ({forward}`CategoryTheory.objectwiseTensor.comp_obj_obj`,
{forward}`CategoryTheory.objectwiseTensor.obj_comp_whiskeringLeft` and
{forward}`CategoryTheory.objectwiseTensor.flip_obj_comp_whiskeringLeft`), as well as with
objectwise evaluation on short complexes
({forward}`CategoryTheory.ShortComplex.map_objectwiseTensor_obj_map_evaluation`). Morphisms
between evaluated objectwise tensor products are formed by
{forward}`CategoryTheory.objectwiseTensor.mapHom` and checked on pure tensors via
{forward}`CategoryTheory.objectwiseTensor.obj_hom_ext`. It carries natural associativity and
symmetry isomorphisms ({forward}`CategoryTheory.objectwiseTensor.assoc`,
{forward}`CategoryTheory.objectwiseTensor.comm`) together with triple-tensor extensionality
({forward}`CategoryTheory.objectwiseTensor.hom_ext₃`). Given a compatible family of global
sections $`\varepsilon(c) \in T(c)`, {forward}`CategoryTheory.tensorSectionNatTrans` gives the
natural transformation $`S \mapsto (s \mapsto s \otimes_{\mathbb{Z}} \varepsilon(c))` from $`𝟭` to
the functor $`S \mapsto S \otimes T`, that is, objectwise tensoring with $`T` on the right.

A functor _has flat values_ ({forward}`CategoryTheory.Functor.HasFlatValues`) if all its values
are flat $`\mathbb{Z}`-modules, that is, torsion-free abelian groups. This is stable under
restriction, passage to subfunctors ({forward}`CategoryTheory.Functor.HasFlatValues.of_mono`), and
objectwise tensor products ({forward}`CategoryTheory.objectwiseTensor.instHasFlatValues`);
tensoring with such a functor, on either side, is exact, and objectwise tensoring on the left with
any functor preserves short exact sequences whose quotient has flat values
({forward}`CategoryTheory.objectwiseTensor.shortExact_map_obj`).

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, files
  src/Lib/Cohomology/Hodge/CupProduct.lean (the source's objectwise tensor product of functors
  and its flat-values predicate), src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean (the
  source's exactness of objectwise tensoring with flat values), and
  src/Lib/Cohomology/TorsionTheories.lean (subfunctor closure of flat values, inside the source's
  existence lemma for tensor classes); Apache 2.0, Copyright 2026 Anthropic, PBC. The
  definitions, closure properties, and exactness of tensoring with flat values are adapted from
  these declarations.
-/

public section

open CategoryTheory Limits TensorProduct

universe w v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

variable (C) in
/-- The objectwise tensor product over $`\mathbb{Z}` of functors to abelian groups, as a bifunctor:
$`(M \otimes N)(c) = M(c) \otimes_{\mathbb{Z}} N(c)`. -/
@[expose] noncomputable def objectwiseTensor :
    (C ⥤ AddCommGrpCat.{w}) ⥤ (C ⥤ AddCommGrpCat.{w}) ⥤ C ⥤ AddCommGrpCat.{w} :=
  Functor.curryObj
    { obj p :=
        { obj c := AddCommGrpCat.of (p.1.obj c ⊗[ℤ] p.2.obj c)
          map f := AddCommGrpCat.ofHom
            (TensorProduct.map (p.1.map f).hom.toIntLinearMap (p.2.map f).hom.toIntLinearMap)
          map_id _ := AddCommGrpCat.tensor_hom_ext fun _ _ ↦ by simp
          map_comp _ _ := AddCommGrpCat.tensor_hom_ext fun _ _ ↦ by simp }
      map f :=
        { app c := AddCommGrpCat.ofHom
            (TensorProduct.map (f.1.app c).hom.toIntLinearMap (f.2.app c).hom.toIntLinearMap)
          naturality _ _ _ := AddCommGrpCat.tensor_hom_ext fun _ _ ↦ by simp }
      map_id _ := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.tensor_hom_ext fun _ _ ↦ by simp
      map_comp _ _ :=
        NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.tensor_hom_ext fun _ _ ↦ by simp }

namespace objectwiseTensor

variable {M M' N N' K : C ⥤ AddCommGrpCat.{w}}

@[simp]
lemma obj_obj_obj (M N : C ⥤ AddCommGrpCat.{w}) (c : C) :
    (((objectwiseTensor C).obj M).obj N).obj c = AddCommGrpCat.of (M.obj c ⊗[ℤ] N.obj c) :=
  (rfl)

/-- Tensoring with a map on the right acts on pure tensors. -/
@[simp]
lemma obj_map_app_tmul (M : C ⥤ AddCommGrpCat.{w}) (β : N ⟶ N') (c : C) (m : M.obj c)
    (n : N.obj c) :
    ((((objectwiseTensor C).obj M).map β).app c)
      (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) = m ⊗ₜ β.app c n :=
  (rfl)

/-- Tensoring with a map on the left acts on pure tensors. -/
@[simp]
lemma map_app_app_tmul (α : M ⟶ M') (N : C ⥤ AddCommGrpCat.{w}) (c : C) (m : M.obj c)
    (n : N.obj c) :
    ((((objectwiseTensor C).map α).app N).app c)
      (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) = α.app c m ⊗ₜ n :=
  (rfl)

/-- Two maps out of an objectwise tensor product agree if they agree on pure tensors. -/
lemma hom_ext {f g : ((objectwiseTensor C).obj M).obj N ⟶ K}
    (h : ∀ (c : C) (m : M.obj c) (n : N.obj c),
      f.app c (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) =
        g.app c (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n)) :
    f = g :=
  NatTrans.ext (funext fun c ↦ AddCommGrpCat.tensor_hom_ext (h c))

/-- Two maps out of $`(M \otimes N) \otimes K` agree if they agree on pure triple tensors. -/
-- The `show` annotations specify the wrapped `AddCommGrpCat` object types so `m ⊗ₜ n` and
-- `(m ⊗ₜ n) ⊗ₜ k` elaborate directly as elements of `(((M ⊗ N) ⊗ K).obj c)`.
lemma hom_ext₃ {L : C ⥤ AddCommGrpCat.{w}}
    {f g : ((objectwiseTensor C).obj (((objectwiseTensor C).obj M).obj N)).obj K ⟶ L}
    (h : ∀ (c : C) (m : M.obj c) (n : N.obj c) (k : K.obj c),
      f.app c (show (((objectwiseTensor C).obj (((objectwiseTensor C).obj M).obj N)).obj K).obj c
        from (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) ⊗ₜ k) =
      g.app c (show (((objectwiseTensor C).obj (((objectwiseTensor C).obj M).obj N)).obj K).obj c
        from (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) ⊗ₜ k)) :
    f = g :=
  NatTrans.ext (funext fun c ↦
    AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective
      (TensorProduct.ext_threefold (h c))))

/-- The associativity isomorphism $`(M \otimes N) \otimes K \cong M \otimes (N \otimes K)` for
objectwise tensor products. -/
noncomputable def assoc (M N K : C ⥤ AddCommGrpCat.{w}) :
    ((objectwiseTensor C).obj (((objectwiseTensor C).obj M).obj N)).obj K ≅
      ((objectwiseTensor C).obj M).obj (((objectwiseTensor C).obj N).obj K) :=
  NatIso.ofComponents
    (fun c ↦ (TensorProduct.assoc ℤ (M.obj c) (N.obj c) (K.obj c)).toAddEquiv.toAddCommGrpIso)
    fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective
      -- Both sides map `(m ⊗ₜ n) ⊗ₜ k` to `M.map f m ⊗ₜ (N.map f n ⊗ₜ K.map f k)` by
      -- `TensorProduct.map_tmul` and `TensorProduct.assoc_tmul`.
      (TensorProduct.ext_threefold fun _ _ _ ↦ rfl))

/-- Evaluation of {lean}`(assoc M N K).hom` on a pure triple tensor. -/
@[simp]
lemma assoc_hom_app_tmul (M N K : C ⥤ AddCommGrpCat.{w}) (c : C)
    (m : M.obj c) (n : N.obj c) (k : K.obj c) :
    ((assoc M N K).hom.app c)
        (show (((objectwiseTensor C).obj (((objectwiseTensor C).obj M).obj N)).obj K).obj c
          from (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) ⊗ₜ k) =
      (show (((objectwiseTensor C).obj M).obj (((objectwiseTensor C).obj N).obj K)).obj c
        from m ⊗ₜ (show (((objectwiseTensor C).obj N).obj K).obj c from n ⊗ₜ k)) :=
  TensorProduct.assoc_tmul m n k

/-- Evaluation of {lean}`(assoc M N K).inv` on a pure triple tensor. -/
@[simp]
lemma assoc_inv_app_tmul (M N K : C ⥤ AddCommGrpCat.{w}) (c : C)
    (m : M.obj c) (n : N.obj c) (k : K.obj c) :
    ((assoc M N K).inv.app c)
        (show (((objectwiseTensor C).obj M).obj (((objectwiseTensor C).obj N).obj K)).obj c
          from m ⊗ₜ (show (((objectwiseTensor C).obj N).obj K).obj c from n ⊗ₜ k)) =
      (show (((objectwiseTensor C).obj (((objectwiseTensor C).obj M).obj N)).obj K).obj c
        from (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) ⊗ₜ k) :=
  TensorProduct.assoc_symm_tmul m n k

/-- Naturality of {name}`assoc` in all three variables. -/
@[reassoc]
lemma assoc_naturality {K' : C ⥤ AddCommGrpCat.{w}} (α : M ⟶ M') (β : N ⟶ N') (γ : K ⟶ K') :
    ((objectwiseTensor C).map (((objectwiseTensor C).map α).app N ≫
        ((objectwiseTensor C).obj M').map β)).app K ≫
      ((objectwiseTensor C).obj (((objectwiseTensor C).obj M').obj N')).map γ ≫
        (assoc M' N' K').hom =
      (assoc M N K).hom ≫ ((objectwiseTensor C).map α).app (((objectwiseTensor C).obj N).obj K) ≫
        ((objectwiseTensor C).obj M').map (((objectwiseTensor C).map β).app K ≫
          ((objectwiseTensor C).obj N').map γ) :=
  hom_ext₃ fun _ _ _ _ ↦ by
    repeat first
      | rw [NatTrans.comp_app]
      | rw [ConcreteCategory.comp_apply]
      | rw [objectwiseTensor.map_app_app_tmul]
      | rw [objectwiseTensor.obj_map_app_tmul]
      | rw [objectwiseTensor.assoc_hom_app_tmul]

/-- The symmetry isomorphism $`M \otimes N \cong N \otimes M` for objectwise tensor products. -/
noncomputable def comm (M N : C ⥤ AddCommGrpCat.{w}) :
    ((objectwiseTensor C).obj M).obj N ≅ ((objectwiseTensor C).obj N).obj M :=
  NatIso.ofComponents
    (fun c ↦ (TensorProduct.comm ℤ (M.obj c) (N.obj c)).toAddEquiv.toAddCommGrpIso)
    -- Both sides map `m ⊗ₜ n` to `N.map f n ⊗ₜ M.map f m` by `TensorProduct.map_tmul`
    -- and `TensorProduct.comm_tmul`.
    fun _ ↦ AddCommGrpCat.tensor_hom_ext fun _ _ ↦ rfl

/-- Evaluation of {lean}`(comm M N).hom` on a pure tensor. -/
@[simp]
lemma comm_hom_app_tmul (M N : C ⥤ AddCommGrpCat.{w}) (c : C) (m : M.obj c) (n : N.obj c) :
    ((comm M N).hom.app c) (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) =
      (show (((objectwiseTensor C).obj N).obj M).obj c from n ⊗ₜ m) :=
  TensorProduct.comm_tmul ℤ (M.obj c) (N.obj c) m n

/-- Evaluation of {lean}`(comm M N).inv` on a pure tensor. -/
@[simp]
lemma comm_inv_app_tmul (M N : C ⥤ AddCommGrpCat.{w}) (c : C) (n : N.obj c) (m : M.obj c) :
    ((comm M N).inv.app c) (show (((objectwiseTensor C).obj N).obj M).obj c from n ⊗ₜ m) =
      (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) :=
  TensorProduct.comm_symm_tmul ℤ (M.obj c) (N.obj c) m n

/-- {name}`comm` is involutive: {lean}`(comm M N).symm = comm N M`. -/
@[simp]
lemma comm_symm (M N : C ⥤ AddCommGrpCat.{w}) : (comm M N).symm = comm N M :=
  Iso.ext <| hom_ext fun c m n ↦
    (comm_inv_app_tmul M N c m n).trans (comm_hom_app_tmul N M c m n).symm

/-- Naturality of {name}`comm` in both variables. -/
@[reassoc]
lemma comm_naturality (α : M ⟶ M') (β : N ⟶ N') :
    ((objectwiseTensor C).map α).app N ≫ ((objectwiseTensor C).obj M').map β ≫
        (comm M' N').hom =
      (comm M N).hom ≫ ((objectwiseTensor C).map β).app M ≫
        ((objectwiseTensor C).obj N').map α :=
  hom_ext fun _ _ _ ↦ by
    repeat first
      | rw [NatTrans.comp_app]
      | rw [ConcreteCategory.comp_apply]
      | rw [objectwiseTensor.map_app_app_tmul]
      | rw [objectwiseTensor.obj_map_app_tmul]
      | rw [comm_hom_app_tmul]

/-- The two ways of tensoring a pair of maps agree. -/
lemma map_app_comp_map (α : M ⟶ M') (β : N ⟶ N') :
    ((objectwiseTensor C).map α).app N ≫ ((objectwiseTensor C).obj M').map β =
      ((objectwiseTensor C).obj M).map β ≫ ((objectwiseTensor C).map α).app N' :=
  (((objectwiseTensor C).map α).naturality β).symm

/-- The objectwise tensor product acts on a morphism $`f : c \longrightarrow c'` by
{lean}`M.map f` $`\otimes` {lean}`N.map f`. -/
@[simp]
lemma obj_obj_map_tmul (M N : C ⥤ AddCommGrpCat.{w}) {c c' : C} (f : c ⟶ c') (m : M.obj c)
    (n : N.obj c) :
    (((objectwiseTensor C).obj M).obj N).map f
        (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) =
      M.map f m ⊗ₜ N.map f n :=
  (rfl)

/-- At each object, tensoring on the left with {lean}`M` sends {lean}`β` to
{name}`LinearMap.lTensor` of {lean}`β.app c`, so exactness and flatness results about
{name}`LinearMap.lTensor` apply to it. -/
lemma coe_obj_map_app (M : C ⥤ AddCommGrpCat.{w}) (β : N ⟶ N') (c : C) :
    ⇑((((objectwiseTensor C).obj M).map β).app c) =
      LinearMap.lTensor (M.obj c) (β.app c).hom.toIntLinearMap :=
  (rfl)

/-- At each object, tensoring on the right with {lean}`N` sends {lean}`α` to
{name}`LinearMap.rTensor` of {lean}`α.app c`, so exactness and flatness results about
{name}`LinearMap.rTensor` apply to it. -/
lemma coe_map_app_app (α : M ⟶ M') (N : C ⥤ AddCommGrpCat.{w}) (c : C) :
    ⇑((((objectwiseTensor C).map α).app N).app c) =
      LinearMap.rTensor (N.obj c) (α.app c).hom.toIntLinearMap :=
  (rfl)

/-- Two morphisms out of the evaluation $`(M \otimes N)(c)` of an objectwise tensor product agree if
they agree on pure tensors. -/
-- The `show` ascription exposes `(((objectwiseTensor C).obj M).obj N).obj c` under `implicit`
-- transparency.
lemma obj_hom_ext {c : C} {X : AddCommGrpCat.{w}}
    {f g : (((objectwiseTensor C).obj M).obj N).obj c ⟶ X}
    (h : ∀ (m : M.obj c) (n : N.obj c),
      f (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) =
        g (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n)) :
    f = g :=
  AddCommGrpCat.tensor_hom_ext h

/-- Tensor product of morphisms between evaluated functors {lean}`M.obj c ⟶ M'.obj d` and
{lean}`N.obj c ⟶ N'.obj d`, viewed as a morphism
$`(M \otimes N)(c) \longrightarrow (M' \otimes N')(d)`. -/
noncomputable def mapHom {c d : C} (u : M.obj c ⟶ M'.obj d) (v : N.obj c ⟶ N'.obj d) :
    (((objectwiseTensor C).obj M).obj N).obj c ⟶ (((objectwiseTensor C).obj M').obj N').obj d :=
  AddCommGrpCat.ofHom (TensorProduct.map u.hom.toIntLinearMap v.hom.toIntLinearMap)

/-- Unfolding {name}`objectwiseTensor.mapHom` as {name}`TensorProduct.map` on underlying
$`\mathbb{Z}`-linear maps. -/
lemma mapHom_def {c d : C} (u : M.obj c ⟶ M'.obj d) (v : N.obj c ⟶ N'.obj d) :
    mapHom (M := M) (N := N) (M' := M') (N' := N') u v =
      AddCommGrpCat.ofHom (TensorProduct.map u.hom.toIntLinearMap v.hom.toIntLinearMap) :=
  (rfl)

/-- Action of {name}`objectwiseTensor.mapHom` on pure tensors. -/
-- The `show ... from` ascriptions let downstream `rw` steps (which check types at `implicit`
-- transparency) match `ConcreteCategory.hom` on `(((objectwiseTensor C).obj M).obj N).obj c`.
@[simp]
lemma mapHom_tmul {c d : C} (u : M.obj c ⟶ M'.obj d) (v : N.obj c ⟶ N'.obj d)
    (m : M.obj c) (n : N.obj c) :
    mapHom u v (show (((objectwiseTensor C).obj M).obj N).obj c from m ⊗ₜ n) =
      (show (((objectwiseTensor C).obj M').obj N').obj d from u m ⊗ₜ v n) :=
  (rfl)

/-- {name}`objectwiseTensor.mapHom` sends identity morphisms to the identity. -/
@[simp]
lemma mapHom_id {c : C} :
    mapHom (M := M) (N := N) (M' := M) (N' := N) (𝟙 (M.obj c)) (𝟙 (N.obj c)) = 𝟙 _ :=
  obj_hom_ext fun _ _ ↦ by
    repeat first | rw [mapHom_tmul] | rw [ConcreteCategory.id_apply]

/-- Composing {name}`objectwiseTensor.mapHom` on the left with another
{name}`objectwiseTensor.mapHom`. -/
@[reassoc (attr := simp)]
lemma mapHom_comp {M'' N'' : C ⥤ AddCommGrpCat.{w}} {c d e : C}
    (u : M.obj c ⟶ M'.obj d) (v : N.obj c ⟶ N'.obj d)
    (u' : M'.obj d ⟶ M''.obj e) (v' : N'.obj d ⟶ N''.obj e) :
    mapHom u v ≫ mapHom u' v' = mapHom (u ≫ u') (v ≫ v') :=
  obj_hom_ext fun _ _ ↦ by
    repeat first | rw [ConcreteCategory.comp_apply] | rw [mapHom_tmul]

/-- {name}`objectwiseTensor.mapHom` is additive in its first argument. -/
lemma mapHom_add_left {c d : C} (u₁ u₂ : M.obj c ⟶ M'.obj d) (v : N.obj c ⟶ N'.obj d) :
    mapHom (u₁ + u₂) v = mapHom u₁ v + mapHom u₂ v :=
  obj_hom_ext fun _ _ ↦ by
    repeat first | rw [AddCommGrpCat.hom_add_apply] | rw [mapHom_tmul]
    exact add_tmul _ _ _

/-- {name}`objectwiseTensor.mapHom` is additive in its second argument. -/
lemma mapHom_add_right {c d : C} (u : M.obj c ⟶ M'.obj d) (v₁ v₂ : N.obj c ⟶ N'.obj d) :
    mapHom u (v₁ + v₂) = mapHom u v₁ + mapHom u v₂ :=
  obj_hom_ext fun _ _ ↦ by
    repeat first | rw [AddCommGrpCat.hom_add_apply] | rw [mapHom_tmul]
    exact tmul_add _ _ _

/-- The functor map of {lean}`(objectwiseTensor C).obj M |>.obj N` on {lean}`f` is
{lean}`mapHom (M.map f) (N.map f)`.
-/
lemma obj_obj_map_eq_mapHom {c d : C} (f : c ⟶ d) :
    (((objectwiseTensor C).obj M).obj N).map f = mapHom (M.map f) (N.map f) :=
  obj_hom_ext fun _ _ ↦ by rw [obj_obj_map_tmul, mapHom_tmul]

/-- The component of {lean}`(objectwiseTensor C).map α |>.app N` at {lean}`c` is
{lean}`mapHom (α.app c) (𝟙 _)`. -/
lemma map_app_app_eq_mapHom (α : M ⟶ M') (N : C ⥤ AddCommGrpCat.{w}) (c : C) :
    (((objectwiseTensor C).map α).app N).app c = mapHom (α.app c) (𝟙 (N.obj c)) :=
  obj_hom_ext fun _ _ ↦ by rw [map_app_app_tmul, mapHom_tmul, ConcreteCategory.id_apply]

/-- The component of {lean}`(objectwiseTensor C).obj M |>.map β` at {lean}`c` is
{lean}`mapHom (𝟙 _) (β.app c)`. -/
lemma obj_map_app_eq_mapHom (M : C ⥤ AddCommGrpCat.{w}) (β : N ⟶ N') (c : C) :
    (((objectwiseTensor C).obj M).map β).app c = mapHom (𝟙 (M.obj c)) (β.app c) :=
  obj_hom_ext fun _ _ ↦ by rw [obj_map_app_tmul, mapHom_tmul, ConcreteCategory.id_apply]

/-- A morphism {lean}`mapHom u v` splits as a sum of pre- and post-compositions with functor
structure maps whenever the corresponding pure-tensor identity holds. -/
lemma mapHom_add_comp {c d e : C} (f : c ⟶ d) (g : d ⟶ e)
    (u : M.obj c ⟶ M'.obj e) (u₁ : M.obj c ⟶ M'.obj d) (u₂ : M.obj d ⟶ M'.obj e)
    (v : N.obj c ⟶ N'.obj e) (v₁ : N.obj c ⟶ N'.obj d) (v₂ : N.obj d ⟶ N'.obj e)
    (h : ∀ (m : M.obj c) (n : N.obj c),
      u m ⊗ₜ[ℤ] v n = M'.map g (u₁ m) ⊗ₜ[ℤ] N'.map g (v₁ n) +
        u₂ (M.map f m) ⊗ₜ[ℤ] v₂ (N.map f n)) :
    mapHom (M := M) (N := N) (M' := M') (N' := N') u v =
      mapHom u₁ v₁ ≫ (((objectwiseTensor C).obj M').obj N').map g +
      (((objectwiseTensor C).obj M).obj N).map f ≫ mapHom u₂ v₂ :=
  obj_hom_ext fun m n ↦ by
    repeat first
      | rw [AddCommGrpCat.hom_add_apply]
      | rw [ConcreteCategory.comp_apply]
      | rw [mapHom_tmul]
      | rw [obj_obj_map_tmul]
    exact h m n

section Restriction

variable {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)

/-- Restricting an objectwise tensor product along {lean}`φ` is the objectwise tensor product of the
restrictions. -/
lemma comp_obj_obj (M N : C ⥤ AddCommGrpCat.{w}) :
    φ ⋙ ((objectwiseTensor C).obj M).obj N =
      ((objectwiseTensor C').obj (φ ⋙ M)).obj (φ ⋙ N) :=
  rfl

/-- Restricting $`M \otimes \beta` along {lean}`φ` is {lean}`φ ⋙ M` $`\otimes`
{lean}`φ.whiskerLeft β`. -/
lemma whiskerLeft_obj_map (M : C ⥤ AddCommGrpCat.{w}) (β : N ⟶ N') :
    φ.whiskerLeft (((objectwiseTensor C).obj M).map β) =
      ((objectwiseTensor C').obj (φ ⋙ M)).map (φ.whiskerLeft β) :=
  rfl

/-- Restricting $`\alpha \otimes N` along {lean}`φ` is {lean}`φ.whiskerLeft α` $`\otimes`
{lean}`φ ⋙ N`. -/
lemma whiskerLeft_map_app (α : M ⟶ M') (N : C ⥤ AddCommGrpCat.{w}) :
    φ.whiskerLeft (((objectwiseTensor C).map α).app N) =
      ((objectwiseTensor C').map (φ.whiskerLeft α)).app (φ ⋙ N) :=
  rfl

/-- Tensoring on the left with {lean}`M` and then restricting along {lean}`φ` is restricting along
{lean}`φ` and then tensoring on the left with {lean}`φ ⋙ M`. -/
lemma obj_comp_whiskeringLeft (M : C ⥤ AddCommGrpCat.{w}) :
    (objectwiseTensor C).obj M ⋙ (Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ =
      (Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ ⋙
        (objectwiseTensor C').obj (φ ⋙ M) :=
  rfl

/-- Tensoring on the right with {lean}`N` and then restricting along {lean}`φ` is restricting along
{lean}`φ` and then tensoring on the right with {lean}`φ ⋙ N`. -/
lemma flip_obj_comp_whiskeringLeft (N : C ⥤ AddCommGrpCat.{w}) :
    (objectwiseTensor C).flip.obj N ⋙ (Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ =
      (Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ ⋙
        (objectwiseTensor C').flip.obj (φ ⋙ N) :=
  rfl

end Restriction

/-- Right whiskering a natural transformation $`\eta : \Theta_1 \longrightarrow \Theta_2` with an
objectwise tensor product $`N \otimes N'` agrees with the tensor product of the right whiskerings
$`\operatorname{whiskerRight}(\eta, N)` and $`\operatorname{whiskerRight}(\eta, N')`. -/
lemma whiskerRight_obj_obj {C' : Type u'} [Category.{v'} C'] {Θ₁ Θ₂ : C' ⥤ C} (η : Θ₁ ⟶ Θ₂)
    (N N' : C ⥤ AddCommGrpCat.{w}) :
    Functor.whiskerRight η (((objectwiseTensor C).obj N).obj N') =
      (((objectwiseTensor C').map (Functor.whiskerRight η N)).app (Θ₁ ⋙ N') ≫
        ((objectwiseTensor C').obj (Θ₂ ⋙ N)).map (Functor.whiskerRight η N') :
          Θ₁ ⋙ ((objectwiseTensor C).obj N).obj N' ⟶ _) :=
  -- `Θ₁ ⋙ ((objectwiseTensor C).obj N).obj N'` is definitionally
  -- `((objectwiseTensor C').obj (Θ₁ ⋙ N)).obj (Θ₁ ⋙ N')` (`comp_obj_obj`), and on a pure tensor
  -- `m ⊗ₜ n` both sides unfold to `N.map (η.app c) m ⊗ₜ N'.map (η.app c) n`.
  hom_ext (C := C') (M := Θ₁ ⋙ N) (N := Θ₁ ⋙ N') fun _ _ _ ↦ rfl

-- In both instances `change` unfolds `objectwiseTensor` on a pure tensor to `TensorProduct.map`,
-- that is, to the form of `obj_map_app_tmul` and `map_app_app_tmul`; `simp` does not rewrite with
-- these lemmas here because the sum of maps is applied before the tensor is evaluated.
instance (M : C ⥤ AddCommGrpCat.{w}) : ((objectwiseTensor C).obj M).Additive :=
  ⟨fun {_ _ f g} ↦ hom_ext fun c m n ↦ by
    change m ⊗ₜ[ℤ] (f + g).app c n = m ⊗ₜ[ℤ] f.app c n + m ⊗ₜ[ℤ] g.app c n
    simp [tmul_add]⟩

instance (N : C ⥤ AddCommGrpCat.{w}) : ((objectwiseTensor C).flip.obj N).Additive :=
  ⟨fun {_ _ f g} ↦ hom_ext fun c m n ↦ by
    change (f + g).app c m ⊗ₜ[ℤ] n = f.app c m ⊗ₜ[ℤ] n + g.app c m ⊗ₜ[ℤ] n
    simp [add_tmul]⟩

/-- Evaluating a short complex after objectwise left-tensoring with {lean}`K` agrees with applying
{lean}`AddCommGrpCat.tensorLeft (K.obj c)` to the evaluated short complex. -/
lemma _root_.CategoryTheory.ShortComplex.map_objectwiseTensor_obj_map_evaluation
    (S : ShortComplex (C ⥤ AddCommGrpCat.{w})) (K : C ⥤ AddCommGrpCat.{w}) (c : C) :
    (S.map ((objectwiseTensor C).obj K)).map ((evaluation C AddCommGrpCat.{w}).obj c) =
      (S.map ((evaluation C AddCommGrpCat.{w}).obj c)).map (AddCommGrpCat.tensorLeft (K.obj c)) :=
  -- Both sides have the same underlying objects `AddCommGrpCat.of (K.obj c ⊗[ℤ] S.Xᵢ.obj c)` and
  -- both maps are `AddCommGrpCat.ofHom (TensorProduct.map LinearMap.id _)` (since
  -- `(𝟙 (K.obj c)).hom.toIntLinearMap` is definitionally `LinearMap.id`).
  rfl

end objectwiseTensor

/-- Given a compatible family of global sections $`\varepsilon(c) \in T(c)` of
{lean}`T : C ⥤ AddCommGrpCat.{w}`, the natural transformation
$`S \mapsto (s \mapsto s \otimes_{\mathbb{Z}} \varepsilon(c))` from $`𝟭` to
{lean}`(objectwiseTensor C).flip.obj T`. -/
noncomputable def tensorSectionNatTrans {T : C ⥤ AddCommGrpCat.{w}}
    (ε : ∀ c : C, T.obj c) (hε : ∀ {c d : C} (f : c ⟶ d), T.map f (ε c) = ε d) :
    𝟭 (C ⥤ AddCommGrpCat.{w}) ⟶ (objectwiseTensor C).flip.obj T where
  app S :=
    { app c := AddCommGrpCat.ofHom
        ((TensorProduct.mk ℤ (S.obj c) (T.obj c)).flip (ε c)).toAddMonoidHom
      naturality _ _ f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun s ↦
        (congrArg ((S.map f s) ⊗ₜ[ℤ] ·) (hε f)).symm }
  naturality _ _ _ := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.hom_ext <|
    AddMonoidHom.ext fun _ ↦ rfl

/-- Evaluation of {name}`tensorSectionNatTrans` on an element {lean}`s : S.obj c`. -/
-- The `show` normalizes the implicit domain `(𝟭 _).obj S` and codomain
-- `((objectwiseTensor C).flip.obj T).obj S` (via `Functor.id_obj` and `Functor.flip_obj_obj`)
-- so that the left-hand side is in `simp`-normal form (`simpNF`).
@[simp]
theorem tensorSectionNatTrans_app_app_apply {T : C ⥤ AddCommGrpCat.{w}}
    (ε : ∀ c : C, T.obj c) (hε : ∀ {c d : C} (f : c ⟶ d), T.map f (ε c) = ε d)
    (S : C ⥤ AddCommGrpCat.{w}) (c : C) (s : S.obj c) :
    (show S.obj c ⟶ (((objectwiseTensor C).obj S).obj T).obj c from
      ((tensorSectionNatTrans ε hε).app S).app c) s =
      (s ⊗ₜ[ℤ] ε c : S.obj c ⊗[ℤ] T.obj c) :=
  (rfl)

/-- A functor to abelian groups _has flat values_ if each of its values is a flat
$`\mathbb{Z}`-module. -/
class Functor.HasFlatValues (F : C ⥤ AddCommGrpCat.{w}) : Prop where
  /-- Each value of {lean}`F` is a flat $`\mathbb{Z}`-module. -/
  flat (c : C) : Module.Flat ℤ (F.obj c)

instance {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) (F : C ⥤ AddCommGrpCat.{w})
    [F.HasFlatValues] : (φ ⋙ F).HasFlatValues :=
  ⟨fun c ↦ Functor.HasFlatValues.flat (F := F) (φ.obj c)⟩

instance {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) (F : C ⥤ AddCommGrpCat.{w})
    [F.HasFlatValues] :
    (((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ).obj F).HasFlatValues :=
  inferInstanceAs (φ ⋙ F).HasFlatValues

/-- A subfunctor of a flat-valued functor {lean}`C ⥤ AddCommGrpCat` has flat values, since subgroups
of torsion-free abelian groups are torsion-free and hence $`\mathbb{Z}`-flat. -/
lemma Functor.HasFlatValues.of_mono {M N : C ⥤ AddCommGrpCat.{w}} (f : M ⟶ N) [Mono f]
    [N.HasFlatValues] : M.HasFlatValues := by
  refine ⟨fun c ↦ ?_⟩
  have := Functor.HasFlatValues.flat (F := N) c
  have : Module.IsTorsionFree ℤ (M.obj c) :=
    Function.Injective.moduleIsTorsionFree (f.app c)
      ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)
      (fun r m ↦ _root_.map_zsmul (f.app c).hom r m)
  infer_instance

/-- The objectwise tensor product of two functors with flat values has flat values. -/
instance objectwiseTensor.instHasFlatValues (M N : C ⥤ AddCommGrpCat.{w})
    [M.HasFlatValues] [N.HasFlatValues] :
    (((objectwiseTensor C).obj M).obj N).HasFlatValues where
  flat c := by
    have : Module.Flat ℤ (M.obj c) := Functor.HasFlatValues.flat c
    have : Module.Flat ℤ (N.obj c) := Functor.HasFlatValues.flat c
    -- Typeclass search cannot synthesize `Module.Flat.instTensorProduct` automatically here
    -- because its intermediate ring `S` is a free parameter (here `S := ℤ`) and the target
    -- sits behind the `AddCommGrpCat` object wrapper.
    exact Module.Flat.instTensorProduct (R := ℤ) (S := ℤ) (M := M.obj c) (N := N.obj c)

/-- Tensoring on the left with a functor of flat values is exact. -/
private lemma exact_tensorLeft (M : C ⥤ AddCommGrpCat.{w}) [M.HasFlatValues] :
    PreservesFiniteLimits ((objectwiseTensor C).obj M) ∧
      PreservesFiniteColimits ((objectwiseTensor C).obj M) := by
  refine Functor.preservesFiniteLimits_and_preservesFiniteColimits_of_function_exact _
    fun S hS c ↦ ?_
  have := Functor.HasFlatValues.flat (F := M) c
  rw [objectwiseTensor.coe_obj_map_app, objectwiseTensor.coe_obj_map_app]
  exact Module.Flat.lTensor_exact (M.obj c)
    ((ShortComplex.exact_iff_forall_function_exact S).1 hS c)

/-- Tensoring on the right with a functor of flat values is exact. -/
private lemma exact_tensorRight (N : C ⥤ AddCommGrpCat.{w}) [N.HasFlatValues] :
    PreservesFiniteLimits ((objectwiseTensor C).flip.obj N) ∧
      PreservesFiniteColimits ((objectwiseTensor C).flip.obj N) := by
  refine Functor.preservesFiniteLimits_and_preservesFiniteColimits_of_function_exact _
    fun S hS c ↦ ?_
  have := Functor.HasFlatValues.flat (F := N) c
  rw [Functor.flip_obj_map, Functor.flip_obj_map, objectwiseTensor.coe_map_app_app,
    objectwiseTensor.coe_map_app_app]
  exact Module.Flat.rTensor_exact (N.obj c)
    ((ShortComplex.exact_iff_forall_function_exact S).1 hS c)

instance (M : C ⥤ AddCommGrpCat.{w}) [M.HasFlatValues] :
    PreservesFiniteLimits ((objectwiseTensor C).obj M) := (exact_tensorLeft M).1

instance (M : C ⥤ AddCommGrpCat.{w}) [M.HasFlatValues] :
    PreservesFiniteColimits ((objectwiseTensor C).obj M) := (exact_tensorLeft M).2

instance (N : C ⥤ AddCommGrpCat.{w}) [N.HasFlatValues] :
    PreservesFiniteLimits ((objectwiseTensor C).flip.obj N) := (exact_tensorRight N).1

instance (N : C ⥤ AddCommGrpCat.{w}) [N.HasFlatValues] :
    PreservesFiniteColimits ((objectwiseTensor C).flip.obj N) := (exact_tensorRight N).2

/-- A short exact sequence in {lean}`C ⥤ AddCommGrpCat` whose quotient has flat values stays short
exact after objectwise tensoring on the left with any functor {lean}`K : C ⥤ AddCommGrpCat`. -/
lemma objectwiseTensor.shortExact_map_obj {S : ShortComplex (C ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) [S.X₃.HasFlatValues] (K : C ⥤ AddCommGrpCat.{w}) :
    (S.map ((objectwiseTensor C).obj K)).ShortExact := by
  have hSc (c : C) := hS.map_of_exact ((evaluation C AddCommGrpCat.{w}).obj c)
  have hsurj (c : C) : Function.Surjective (S.g.app c) :=
    (AddCommGrpCat.epi_iff_surjective _).mp (hSc c).epi_g
  have hex (c : C) : Function.Exact (S.f.app c) (S.g.app c) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (hSc c).exact
  refine ShortComplex.shortExact_of_forall_function_exact (fun c ↦ ?_) (fun c ↦ ?_)
    (fun c ↦ ?_)
  · have := Functor.HasFlatValues.flat (F := S.X₃) c
    rw [ShortComplex.map_f, coe_obj_map_app]
    exact LinearMap.lTensor_injective_of_exact_of_flat (S.g.app c).hom.toIntLinearMap
      (hsurj c) (S.f.app c).hom.toIntLinearMap
      ((AddCommGrpCat.mono_iff_injective _).mp (hSc c).mono_f) (hex c) (K.obj c)
  · rw [ShortComplex.map_f, ShortComplex.map_g, coe_obj_map_app, coe_obj_map_app]
    exact lTensor_exact (K.obj c) (hex c) (hsurj c)
  · rw [ShortComplex.map_g, coe_obj_map_app]
    exact LinearMap.lTensor_surjective (K.obj c) (hsurj c)

/-- The short complex of endofunctors on {lean}`C' ⥤ AddCommGrpCat` obtained by pulling back a short
complex {lean}`T` along {lean}`φ : C' ⥤ C` and applying {lean}`(objectwiseTensor C').flip`. -/
noncomputable abbrev objectwiseTensor.flipShortComplex {C' : Type u'} [Category.{v'} C']
    (φ : C' ⥤ C) (T : ShortComplex (C ⥤ AddCommGrpCat.{w})) :
    ShortComplex ((C' ⥤ AddCommGrpCat.{w}) ⥤ (C' ⥤ AddCommGrpCat.{w})) :=
  ShortComplex.mk
    ((objectwiseTensor C').flip.map (φ.whiskerLeft T.f))
    ((objectwiseTensor C').flip.map (φ.whiskerLeft T.g))
    (by
      rw [← Functor.map_comp, ← Functor.whiskerLeft_comp, T.zero]
      exact (((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ ⋙
        (objectwiseTensor C').flip).map_zero _ _))

/-- For any short complex {lean}`T`, evaluating {lean}`objectwiseTensor.flipShortComplex φ T` at
{lean}`S : C' ⥤ AddCommGrpCat` agrees with mapping the pulled-back complex by
{lean}`(objectwiseTensor C').obj S`. -/
lemma objectwiseTensor.map_flip_evaluation_eq {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
    (T : ShortComplex (C ⥤ AddCommGrpCat.{w})) (S : C' ⥤ AddCommGrpCat.{w}) :
    (objectwiseTensor.flipShortComplex φ T).map ((evaluation _ _).obj S) =
      (T.map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)).map
        ((objectwiseTensor C').obj S) :=
  rfl

/-- Pulling back a short exact sequence {lean}`T` with flat-valued quotient along {lean}`φ : C' ⥤ C`
and applying {lean}`(objectwiseTensor C').flip` evaluated at any {lean}`S : C' ⥤ AddCommGrpCat`
preserves short exactness. -/
lemma objectwiseTensor.shortExact_map_flip_evaluation {C' : Type u'} [Category.{v'} C']
    (φ : C' ⥤ C) {T : ShortComplex (C ⥤ AddCommGrpCat.{w})} (hT : T.ShortExact) [T.X₃.HasFlatValues]
    (S : C' ⥤ AddCommGrpCat.{w}) :
    ((objectwiseTensor.flipShortComplex φ T).map ((evaluation _ _).obj S)).ShortExact := by
  rw [objectwiseTensor.map_flip_evaluation_eq]
  have : (T.map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)).X₃.HasFlatValues :=
    inferInstanceAs (φ ⋙ T.X₃).HasFlatValues
  exact objectwiseTensor.shortExact_map_obj
    (hT.map_of_exact ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)) S

end CategoryTheory
