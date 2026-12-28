/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.Grp.FunctorTensor.FreeProd
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

set_option doc.verso true

/-!
# Products of relative free abelian functors into objectwise tensor products

For subfunctors $`U` of $`V` and $`W` of $`X` (functors from $`C` to types in universe $`w`),
{forward}`CategoryTheory.Subfunctor.relFreeProdToTensor` applied to $`U` and $`W` is the morphism
$`\mathbb{Z}[V \times X] / \mathbb{Z}[U \times X \cup V \times W] \longrightarrow
(\mathbb{Z}[V] / \mathbb{Z}[U]) \otimes (\mathbb{Z}[X] / \mathbb{Z}[W])`
sending $`[(v, x)]` to $`[v] \otimes [x]`,
induced by {name}`CategoryTheory.Functor.freeProdToTensor`,
where $`\otimes` is {name}`CategoryTheory.objectwiseTensor`. Composed with
{name (scope := "TauCeti.CategoryTheory.Abelian.FunctorCohomology.ExternalProduct")}`CategoryTheory.Abelian.Ext.externalProduct`
or
{name (scope := "TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.ExternalProduct")}`CategoryTheory.Abelian.TotalExt.externalProduct`
it gives external products of relative cohomology classes of the pairs $`(V, U)` and $`(X, W)`.

## Main definitions and results

* {forward}`CategoryTheory.Subfunctor.relFreeProdToTensor`,
  {forward}`CategoryTheory.Subfunctor.π_relFreeProdToTensor`,
  {forward}`CategoryTheory.Subfunctor.relFreeProdToTensor_app_of`: the induced map and its
  projection and generator laws. It is well defined since generators of points of $`U` vanish in
  $`\mathbb{Z}[V] / \mathbb{Z}[U]`
  ({name}`CategoryTheory.Subfunctor.cokernel_π_free_app_freeMk_of_mem`).

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, file
  [src/Lib/Cohomology/Etale/RelativeChains.lean][RelativeChains]
  ([New.Variety.relFreeAb.prod][RelativeChains-476]); Apache 2.0,
  Copyright 2026 Anthropic, PBC.
* https://github.com/TauCetiProject/TauCeti/pull/50061 (weiwensangsang): the statements and
  proofs here are adapted from it.

[RelativeChains]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean
[RelativeChains-476]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean#L476
-/

public section

open CategoryTheory Limits TensorProduct

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

local notation "T" => objectwiseTensor C

namespace Subfunctor

private lemma freeProdToTensor_comp_cokernel_π_app_of {V X : C ⥤ Type w}
    (U : Subfunctor V) (W : Subfunctor X) (c : C) (p : (V ⨯ X).obj c) :
    (Functor.freeProdToTensor V X ≫
      ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
        (X ⋙ AddCommGrpCat.free) ≫
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free))).app c
      (FreeAddCommGroup.of p) =
      ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))) ⊗ₜ[ℤ]
      ((cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) := by
  rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.free_comp_apply,
    ConcreteCategory.comp_apply, Functor.freeProdToTensor_app_of]
  -- Tensoring with the two projections acts on pure tensors.
  exact (congrArg _ (objectwiseTensor.map_app_app_tmul _ _ c _ _)).trans
    (objectwiseTensor.obj_map_app_tmul _ _ c _ _)

/-- For subfunctors {lean}`U` of {lean}`V` and {lean}`W` of {lean}`X`, the induced morphism
$`\mathbb{Z}[V \times X] / \mathbb{Z}[U \times X \cup V \times W] \longrightarrow (\mathbb{Z}[V] / \mathbb{Z}[U]) \otimes (\mathbb{Z}[X] / \mathbb{Z}[W])`
sending $`[(v, x)]` to $`[v] \otimes [x]`. -/
noncomputable def relFreeProdToTensor {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X) :
    cokernel (Functor.whiskerRight
      (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
      AddCommGrpCat.free) ⟶
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).obj
        (cokernel (Functor.whiskerRight W.ι AddCommGrpCat.free)) :=
  cokernel.desc _
    (Functor.freeProdToTensor V X ≫
      ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
        (X ⋙ AddCommGrpCat.free) ≫
      ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
        (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free))) <| by
    ext c : 2
    refine AddCommGrpCat.free_hom_ext fun ⟨p, hp⟩ ↦ ?_
    rw [AddCommGrpCat.freeMk_eq_of, NatTrans.comp_app, AddCommGrpCat.free_comp_apply]
    have hm : (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free).app c (FreeAddCommGroup.of ⟨p, hp⟩) = FreeAddCommGroup.of p :=
      AddCommGrpCat.whiskerRight_free_app_of
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι c ⟨p, hp⟩
    rw [hm, freeProdToTensor_comp_cokernel_π_app_of, NatTrans.app_zero]
    -- `FreeAddCommGroup (V.obj c)` vs `↑((V ⋙ AddCommGrpCat.free).obj c)` blocks `rw`/`simp`.
    refine Eq.trans ?_ (AddCommGrpCat.zero_apply _ _ _).symm
    rcases hp with hU | hW
    · rw [← AddCommGrpCat.freeMk_eq_of ((prod.fst : V ⨯ X ⟶ V).app c p),
        U.cokernel_π_free_app_freeMk_of_mem hU]
      exact TensorProduct.zero_tmul _ _
    · rw [← AddCommGrpCat.freeMk_eq_of ((prod.snd : V ⨯ X ⟶ X).app c p),
        W.cokernel_π_free_app_freeMk_of_mem hW]
      exact TensorProduct.tmul_zero _ _

/-- Compatibility of {name}`relFreeProdToTensor` with the cokernel projections. -/
@[reassoc (attr := simp)]
lemma π_relFreeProdToTensor {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X) :
    cokernel.π (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free) ≫ relFreeProdToTensor U W =
      Functor.freeProdToTensor V X ≫
        ((T).map (cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free))).app
          (X ⋙ AddCommGrpCat.free) ≫
        ((T).obj (cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free))).map
          (cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)) :=
  cokernel.π_desc _ _ _

/-- On generators, {lean}`relFreeProdToTensor U W` sends $`[p]` to
$`[\operatorname{fst}(p)] \otimes [\operatorname{snd}(p)]`. -/
lemma relFreeProdToTensor_app_of {V X : C ⥤ Type w} (U : Subfunctor V) (W : Subfunctor X)
    (c : C) (p : (V ⨯ X).obj c) :
    (relFreeProdToTensor U W).app c
      ((cokernel.π (Functor.whiskerRight
        (U.preimage (prod.fst : V ⨯ X ⟶ V) ⊔ W.preimage (prod.snd : V ⨯ X ⟶ X)).ι
        AddCommGrpCat.free)).app c (FreeAddCommGroup.of p)) =
      ((cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.fst : V ⨯ X ⟶ V).app c p))) ⊗ₜ[ℤ]
      ((cokernel.π (Functor.whiskerRight W.ι AddCommGrpCat.free)).app c
        (FreeAddCommGroup.of ((prod.snd : V ⨯ X ⟶ X).app c p))) := by
  have h := ConcreteCategory.congr_hom (congr_app (π_relFreeProdToTensor U W) c)
    (FreeAddCommGroup.of p)
  rw [NatTrans.comp_app, AddCommGrpCat.free_comp_apply] at h
  exact h.trans (freeProdToTensor_comp_cokernel_π_app_of U W c p)

end Subfunctor

end CategoryTheory
