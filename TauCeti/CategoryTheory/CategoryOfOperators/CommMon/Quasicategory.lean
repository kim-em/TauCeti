/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
public import TauCeti.CategoryTheory.CategoryOfOperators.CommMon.Basic
public import TauCeti.CategoryTheory.CategoryOfOperators.Quasicategory
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutative monoid objects as commutative algebra objects

Let $`M` be a commutative monoid object of a symmetric monoidal category $`C`. The section
$`\operatorname{ofCommMon}(M) : \mathrm{Fin}_* \longrightarrow C^{\otimes}` sends inert maps to
strongly coCartesian morphisms, so its nerve is a map of $`\infty`-operads from the commutative
$`\infty`-operad to the symmetric monoidal quasicategory
$`N(C^{\otimes}) \longrightarrow N(\mathrm{Fin}_*)`, that is a commutative algebra object
({forward}`TauCeti.CategoryOfOperators.commAlgebraOfCommMon`). Its underlying object is $`M`
({forward}`TauCeti.CategoryOfOperators.nerveFiberOneIso_hom_forget_commAlgebraOfCommMon`), and it
sends the edge of a map $`f` of $`\mathrm{Fin}_*` to the edge of $`\operatorname{ofCommMon}(M)(f)`,
whose components multiply the factors over the fibers of $`f`
({forward}`TauCeti.CategoryOfOperators.map_edgeMk_commAlgebraOfCommMon`). In particular its value on
the active map $`\langle n\rangle \longrightarrow \langle1\rangle` is the multiplication of $`n`
factors ({name}`TauCeti.CategoryOfOperators.listTensorPermIso_hom_ofCommMon_map_fold_app`).

## References

* J. Lurie, _Higher Algebra_, Construction 2.0.0.1, Definition 2.1.3.1 and Example 2.1.3.5.
-/

public section

open CategoryTheory MonoidalCategory MonObj SSet Simplicial

universe v u

namespace TauCeti.CategoryOfOperators

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  (M : C) [MonObj M] [IsCommMonObj M]

/-! ### The commutative algebra object -/

/-- The nerve of the section {lean}`ofCommMon M`, as a map of $`\infty`-operads from the commutative
$`\infty`-operad to the symmetric monoidal quasicategory of {lean}`C`. -/
noncomputable def infinityOperadHomOfCommMon :
    InfinityOperad.Hom (𝟙 (nerve FinPointed.{max u v})) (nerveMap (toFinPointed.{max u v} C)) where
  hom := nerveMap (ofCommMon.{max u v} M)
  -- `nerveMap` sends the composite `ofCommMon M ⋙ toFinPointed C` to the composite of the nerve
  -- maps and the identity functor to the identity, by definition.
  hom_comp := congrArg nerveMap (ofCommMon_comp_toFinPointed M)
  isCoCartesian_map {x y} e _ hinert := by
    have := isStronglyCocartesian_ofCommMon_map M (f := e.edge.hom) (by simpa using hinert)
    refine (nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian (toFinPointed C) e.edge.hom
      ((ofCommMon M).map e.edge.hom)).of_edge_eq ?_
    rw [Edge.map_edge, nerve.edgeMk_edge, ← nerveMap_app_mk₁]
    exact congrArg _ (ComposableArrows.mk₁_hom _)

@[simp]
lemma infinityOperadHomOfCommMon_hom :
    (infinityOperadHomOfCommMon M).hom = nerveMap (ofCommMon.{max u v} M) :=
  (rfl)

/-- *The commutative algebra object of a commutative monoid object* {lean}`M` of {lean}`C`, as a
vertex of the commutative algebra objects of the symmetric monoidal quasicategory of {lean}`C`. -/
noncomputable def commAlgebraOfCommMon :
    (InfinityOperad.commAlgebras.{max u v} (nerveMap (toFinPointed.{max u v} C)) : SSet) _⦋0⦌ :=
  InfinityOperad.functors.obj₀Equiv.symm (infinityOperadHomOfCommMon M)

@[simp]
lemma obj₀Equiv_commAlgebraOfCommMon :
    dsimp% InfinityOperad.functors.obj₀Equiv (commAlgebraOfCommMon M) =
      infinityOperadHomOfCommMon M :=
  Equiv.apply_symm_apply _ _

/-- The underlying object of the commutative algebra object of {lean}`M` is the family {lean}`M`
over $`\langle1\rangle`. -/
lemma coe_forget_app_commAlgebraOfCommMon :
    dsimp% ((InfinityOperad.commAlgebras.forget.{max u v} _).app _ (commAlgebraOfCommMon M)).val =
      nerveEquiv.symm (⟨FinPointed.mk 1, fun _ ↦ M⟩ : CategoryOfOperators.{max u v} C) := by
  rw [InfinityOperad.commAlgebras.coe_forget_app, obj₀Equiv_commAlgebraOfCommMon,
    infinityOperadHomOfCommMon_hom]
  exact (nerveMap_app_nerveEquiv_symm _ _).trans (congrArg _ (ofCommMon_obj M _))

/-- *The underlying object of the commutative algebra object of {lean}`M` is {lean}`M`*, under the
identification of the fiber over $`\langle1\rangle` with the nerve of {lean}`C`. -/
lemma nerveFiberOneIso_hom_forget_commAlgebraOfCommMon :
    (nerveFiberOneIso C).hom.app _
        ((InfinityOperad.commAlgebras.forget.{max u v} _).app _ (commAlgebraOfCommMon M)) =
      nerveEquiv.symm M := by
  have h : (InfinityOperad.commAlgebras.forget.{max u v} _).app _ (commAlgebraOfCommMon M) =
      (nerveFiberIso C (FinPointed.mk 1)).hom.app (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (fun _ ↦ M : Fin (FinPointed.mk.{max u v} 1).len → C)) :=
    -- The inclusion `ι C ⟨1⟩` changes the universe of the objects, so `nerveMap` does not apply
    -- to it; its value on a vertex is compared with `ComposableArrows.ext₀`.
    Subtype.ext ((coe_forget_app_commAlgebraOfCommMon M).trans ((ComposableArrows.ext₀ rfl :
      nerveEquiv.symm (⟨FinPointed.mk 1, fun _ ↦ M⟩ : CategoryOfOperators.{max u v} C) =
        nerveEquiv.symm (fun _ ↦ M : Fin (FinPointed.mk.{max u v} 1).len → C) ⋙ ι C _).trans
      (nerveFiberIso_hom_app_coe C (FinPointed.mk 1) (Opposite.op ⦋0⦌)
        (nerveEquiv.symm (fun _ ↦ M : Fin (FinPointed.mk.{max u v} 1).len → C))).symm))
  rw [h, nerveFiberOneIso_hom]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (nerveFiberIso_hom_eval C (FinPointed.mk 1) 0) (Opposite.op ⦋0⦌)) _).trans
    (nerveMap_app_nerveEquiv_symm _ _)

/-- The commutative algebra object of {lean}`M` sends the edge of a map {lean}`f` of
$`\mathrm{Fin}_*` to the edge of the morphism {lean}`(ofCommMon M).map f` of $`C^{\otimes}`, whose
components multiply the factors over the fibers of {lean}`f`. -/
lemma map_edgeMk_commAlgebraOfCommMon {m n : FinPointed.{max u v}} (f : m ⟶ n) :
    ((nerve.edgeMk f).map (InfinityOperad.functors.obj₀Equiv (commAlgebraOfCommMon M)).hom).edge =
      (nerve.edgeMk ((ofCommMon M).map f)).edge := by
  rw [obj₀Equiv_commAlgebraOfCommMon, infinityOperadHomOfCommMon_hom]
  exact nerveMap_app_mk₁ _ f

end TauCeti.CategoryOfOperators

/-! ### Commutative monoids -/

namespace TauCeti.CategoryOfOperators

open CommMonTypeEquivalenceCommMon

/-- For an ordinary commutative monoid `M`, a commutative monoid object of the cartesian monoidal
category of types, the underlying object of the commutative algebra object is `M`. -/
example (M : Type u) [CommMonoid M] :
    (nerveFiberOneIso (Type u)).hom.app _
        ((InfinityOperad.commAlgebras.forget.{u + 1} _).app _
          (commAlgebraOfCommMon (inverse.obj (CommMonCat.of M)).X)) =
      nerveEquiv.symm M :=
  nerveFiberOneIso_hom_forget_commAlgebraOfCommMon _

end TauCeti.CategoryOfOperators
