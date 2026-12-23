/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.AlgebraicTopology.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The simplicial category of quasicategories and $`\mathcal{C}\mathrm{at}_\infty`

Simplicial sets form a simplicial category whose mapping simplicial sets are the function complexes
$`\operatorname{Fun}(A, B)` (Mathlib's {name}`CategoryTheory.SimplicialCategory` instance on
{name}`SSet`). Replacing each function complex by its core $`\operatorname{Fun}(A, B)^{\simeq}`, the
subcomplex of simplices all of whose edges are equivalences, gives another simplicial category
{forward}`SSet.CoreEnriched`: an edge of
$`\operatorname{Fun}(A, B) \otimes \operatorname{Fun}(B, C)` whose two components are equivalences
is an equivalence, so composition preserves cores.

Restricting to quasicategories gives the simplicial category {forward}`SSet.CatInftyΔ`, and its
simplicial (homotopy coherent) nerve is {forward}`SSet.catInfty`, HTT's
$`\mathcal{C}\mathrm{at}_\infty` of small quasicategories (HTT Definition 3.0.0.1). The underlying
ordinary category of {forward}`SSet.CatInftyΔ` is the category of quasicategories and maps of
simplicial sets.

By Joyal's theorem on special outer horns, the core of every quasicategory is a Kan complex
({name}`SSet.core.kanComplex`). Consequently {forward}`SSet.CatInftyΔ` is locally Kan, and its
simplicial nerve {forward}`SSet.catInfty` is a quasicategory
({forward}`SSet.catInfty.quasicategory`, HTT Proposition 1.1.5.10). For a Kan complex $`B`, the core
of $`\operatorname{Fun}(A, B)` is all of $`\operatorname{Fun}(A, B)`; by contrast,
$`\operatorname{Fun}(\Delta[0], \Delta[n + 1]) \cong \Delta[n + 1]` is connected while
$`\operatorname{Fun}(\Delta[0], \Delta[n + 1])^{\simeq} \cong \operatorname{core}(\Delta[n + 1])`
has $`n + 2` connected components ({forward}`SSet.CatInftyΔ.π₀SHomObj₀StdSimplexEquiv`).

## Main definitions

* {forward}`SSet.CoreEnriched`: simplicial sets, as a simplicial category with the cores of function
  complexes as mapping simplicial sets.
* {forward}`SSet.CatInftyΔ`: its full simplicial subcategory on the quasicategories.
* {forward}`SSet.catInfty`: the simplicial nerve of {forward}`SSet.CatInftyΔ`.

## Main results

* {forward}`SSet.range_sHomComp_le_core`: composition of function complexes preserves cores.
* {forward}`SSet.CoreEnriched.sHom_eq`: the mapping simplicial sets of {forward}`SSet.CoreEnriched`
  are the cores of function complexes, with identities, composition and the vertices given by
  morphisms characterized by {forward}`SSet.CoreEnriched.eId_ι`,
  {forward}`SSet.CoreEnriched.eComp_ι` and {forward}`SSet.CoreEnriched.eHomEquiv_ι`.
* {forward}`SSet.core_sHom_eq_top`: into a Kan complex, the core of a function complex is
  everything.
* The mapping simplicial sets of {forward}`SSet.CatInftyΔ` are Kan complexes, and
  {forward}`SSet.catInfty` is a quasicategory ({forward}`SSet.catInfty.quasicategory`).
* {forward}`SSet.CatInftyΔ.π₀SHomObj₀StdSimplexEquiv`:
  $`\pi_0 \operatorname{Fun}^{\simeq}(\Delta[0], \Delta[n]) \simeq \operatorname{Fin}(n + 1)`,
  separating the $`n + 1` vertices of $`\Delta[n]` whereas
  $`\operatorname{Fun}(\Delta[0], \Delta[n])` is connected.

## References

* J. Lurie, _Higher Topos Theory_, Definition 3.0.0.1 and Proposition 1.1.5.10.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open EnrichedCategory Opposite SimplicialCategory Simplicial

universe u

namespace SSet

/-- The cores of function complexes are closed under the composition of function complexes. -/
lemma range_sHomComp_le_core (A B C : SSet.{u}) :
    Subcomplex.range (((sHom A B).core.ι ⊗ₘ (sHom B C).core.ι) ≫ sHomComp A B C) ≤
      (sHom A C).core := by
  simp only [Subcomplex.range_comp, Subcomplex.range_tensorHom, Subfunctor.range_ι,
    ← core_tensor]
  exact image_core_le _

/-- Every simplex of a function complex into a Kan complex lies in its core. -/
lemma core_sHom_eq_top (A B : SSet.{u}) [KanComplex B] : (sHom A B).core = ⊤ :=
  -- The function complex of `SSet` is Mathlib's internal hom `(ihom A).obj B`.
  have : KanComplex (sHom A B) := inferInstanceAs (KanComplex ((ihom A).obj B))
  core_eq_top

/-- Simplicial sets, to be considered as a simplicial category whose mapping simplicial set from
$`A` to $`B` is the core $`\operatorname{Fun}(A, B)^{\simeq}` of the function complex. Morphisms are
maps of simplicial sets. -/
structure CoreEnriched : Type (u + 1) where
  /-- A simplicial set, as an object of {name}`CoreEnriched`. -/
  of ::
  /-- The underlying simplicial set. -/
  toSSet : SSet.{u}

namespace CoreEnriched

instance : Category CoreEnriched.{u} := inferInstanceAs (Category (InducedCategory SSet toSSet))

noncomputable instance : EnrichedCategory SSet.{u} CoreEnriched.{u} where
  Hom A B := (sHom A.toSSet B.toSSet).core
  id A := Subcomplex.lift (eId SSet A.toSSet) (range_le_core_of_kanComplex _)
  comp A B C := Subcomplex.lift _ (range_sHomComp_le_core A.toSSet B.toSSet C.toSSet)
  id_comp A B := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerRight_comp_tensorHom_assoc,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id, Category.id_comp]
  comp_id A B := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerLeft_comp_tensorHom_assoc,
      rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id, Category.id_comp]
  assoc A B C D := by
    rw [← cancel_mono (Subcomplex.ι _)]
    simp only [Category.assoc, Subcomplex.lift_ι, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      ← associator_inv_naturality_assoc, e_assoc]

/-- The identity of {lean}`A` is the identity of the function complex, viewed in its core. -/
@[reassoc (attr := simp)]
lemma eId_ι (A : CoreEnriched.{u}) :
    eId SSet A ≫ (sHom A.toSSet A.toSSet).core.ι = eId SSet A.toSSet :=
  rfl

/-- Composition is the composition of function complexes, restricted to cores. -/
@[reassoc (attr := simp)]
lemma eComp_ι (A B C : CoreEnriched.{u}) :
    eComp SSet A B C ≫ (sHom A.toSSet C.toSSet).core.ι =
      ((sHom A.toSSet B.toSSet).core.ι ⊗ₘ (sHom B.toSSet C.toSSet).core.ι) ≫
        eComp SSet A.toSSet B.toSSet C.toSSet :=
  rfl

noncomputable instance : SimplicialCategory CoreEnriched.{u} where
  homEquiv {A B} := (InducedCategory.homEquiv (F := toSSet)).trans
    ((eHomEquiv SSet).trans (coreHomEquiv (𝟙_ SSet.{u}) (sHom A.toSSet B.toSSet)).symm)
  homEquiv_id A := by
    rw [← cancel_mono (Subcomplex.ι _), eId_ι, Equiv.trans_apply, Equiv.trans_apply,
      coreHomEquiv_symm_apply_ι, InducedCategory.homEquiv_apply]
    exact eHomEquiv_id SSet A.toSSet
  homEquiv_comp f g := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, eComp_ι,
      tensorHom_comp_tensorHom_assoc]
    simp only [Equiv.trans_apply]
    rw [coreHomEquiv_symm_apply_ι, coreHomEquiv_symm_apply_ι,
      coreHomEquiv_symm_apply_ι]
    -- `InducedCategory.homEquiv` sends `f ≫ g` to `f.hom ≫ g.hom` by definition.
    exact eHomEquiv_comp SSet f.hom g.hom

/-- The mapping simplicial sets of {name}`CoreEnriched` are the cores of the function complexes. -/
lemma sHom_eq (A B : CoreEnriched.{u}) : sHom A B = (sHom A.toSSet B.toSSet).core :=
  rfl

/-- A morphism of {name}`CoreEnriched`, as a vertex of the core of the function complex, is the
underlying map of simplicial sets. -/
@[reassoc (attr := simp)]
lemma eHomEquiv_ι {A B : CoreEnriched.{u}} (f : A ⟶ B) :
    eHomEquiv SSet f ≫ (sHom A.toSSet B.toSSet).core.ι = eHomEquiv SSet f.hom :=
  coreHomEquiv_symm_apply_ι _

/-- The core functor space $`\operatorname{Fun}(\Delta[0], X)^{\simeq}` is isomorphic to
{lean}`X.core`. -/
noncomputable def sHomObj₀Iso (X : SSet.{u}) :
    sHom (of Δ[0]) (of X) ≅ (X.core : SSet.{u}) :=
  core.mapIso (SSet.sHomObj₀Iso X)

/-- The isomorphism $`\operatorname{Fun}(\Delta[0], X)^{\simeq} \cong \operatorname{core}(X)` is the
restriction of {lean}`SSet.sHomObj₀Iso X` to cores. -/
@[reassoc (attr := simp)]
lemma sHomObj₀Iso_hom_ι (X : SSet.{u}) :
    (sHomObj₀Iso X).hom ≫ X.core.ι =
      (sHom (Δ[0] : SSet.{u}) X).core.ι ≫ (SSet.sHomObj₀Iso X).hom := by
  simp [sHomObj₀Iso]

/-- The inverse of {lean}`CoreEnriched.sHomObj₀Iso X` is the restriction of
{lean}`(SSet.sHomObj₀Iso X).inv` to cores. -/
@[reassoc (attr := simp)]
lemma sHomObj₀Iso_inv_ι (X : SSet.{u}) :
    (sHomObj₀Iso X).inv ≫ (sHom (Δ[0] : SSet.{u}) X).core.ι =
      X.core.ι ≫ (SSet.sHomObj₀Iso X).inv := by
  simp [sHomObj₀Iso]

end CoreEnriched

/-- The simplicial category of quasicategories, with the cores $`\operatorname{Fun}(A, B)^{\simeq}`
of function complexes as mapping simplicial sets. This is HTT's $`\mathrm{Cat}_\infty^\Delta`. -/
abbrev CatInftyΔ : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun A : CoreEnriched.{u} ↦ Quasicategory A.toSSet

/-- The simplicial (homotopy coherent) nerve of {name}`CatInftyΔ`, HTT's
$`\mathcal{C}\mathrm{at}_\infty` of small quasicategories, whose objects are the quasicategories in
universe $`u`. -/
noncomputable abbrev catInfty : SSet.{u + 1} :=
  SimplicialNerve CatInftyΔ.{u}

namespace CatInftyΔ

/-- *The simplicial category {name}`CatInftyΔ` is locally Kan*: its mapping simplicial sets
$`\operatorname{Fun}(A, B)^{\simeq}` are Kan complexes, as cores of function complexes into
quasicategories. -/
instance (A B : CatInftyΔ.{u}) : KanComplex (sHom A B) :=
  have := B.property
  -- The function complex of `SSet` is Mathlib's internal hom `(ihom A).obj B`.
  have : Quasicategory (sHom A.obj.toSSet B.obj.toSSet) :=
    inferInstanceAs (Quasicategory ((ihom A.obj.toSSet).obj B.obj.toSSet))
  core.kanComplex

/-- The connected components of the core functor space
$`\operatorname{Fun}(\Delta[0], \Delta[n])^{\simeq}` in {name}`CatInftyΔ` are in bijection with
{lean}`Fin (n + 1)`. -/
noncomputable def π₀SHomObj₀StdSimplexEquiv (n : ℕ) :
    π₀ (sHom (⟨.of Δ[0], inferInstance⟩ : CatInftyΔ.{u}) ⟨.of Δ[n], inferInstance⟩) ≃
      Fin (n + 1) :=
  (π₀Functor.mapIso (CoreEnriched.sHomObj₀Iso Δ[n])).toEquiv.trans (stdSimplex.π₀CoreEquiv n)

/-- The equivalence {lean}`π₀SHomObj₀StdSimplexEquiv n` sends the component of a vertex {lean}`x` of
$`\operatorname{Fun}(\Delta[0], \Delta[n])^{\simeq}` to the vertex of $`\Delta[n]` obtained by
evaluating {lean}`x` at the point. -/
@[simp]
lemma π₀SHomObj₀StdSimplexEquiv_mk {n : ℕ}
    (x : (sHom (⟨.of Δ[0], inferInstance⟩ : CatInftyΔ.{u}) ⟨.of Δ[n], inferInstance⟩) _⦋0⦌) :
    π₀SHomObj₀StdSimplexEquiv n (π₀.mk x) =
      stdSimplex.obj₀Equiv ((SSet.sHomObj₀Iso Δ[n]).hom.app (op ⦋0⦌) x.val) := by
  -- `CatInftyΔ` inherits `sHom` definitionally from `CoreEnriched` as a `FullSubcategory`, and
  -- `π₀Functor.obj` unfolds to `π₀` at default transparency, so `Equiv.trans_apply` and
  -- `Iso.toEquiv_apply` are applied directly before rewriting with `mapπ₀_mk` and `π₀CoreEquiv_mk`.
  have hmap : ((π₀Functor.mapIso (CoreEnriched.sHomObj₀Iso Δ[n])).toEquiv (π₀.mk x) :
      π₀ ((Δ[n] : SSet.{u}).core : SSet.{u})) =
      π₀.mk ((CoreEnriched.sHomObj₀Iso Δ[n]).hom.app (op ⦋0⦌) x) :=
    (Iso.toEquiv_apply (π₀Functor.mapIso (CoreEnriched.sHomObj₀Iso Δ[n])) (π₀.mk x)).trans
      (by rw [Functor.mapIso_hom, π₀Functor_map]; exact mapπ₀_mk _ _)
  refine (Equiv.trans_apply (π₀Functor.mapIso (CoreEnriched.sHomObj₀Iso Δ[n])).toEquiv
    (stdSimplex.π₀CoreEquiv n) (π₀.mk x)).trans
    ((congrArg (stdSimplex.π₀CoreEquiv n) hmap).trans ?_)
  rw [stdSimplex.π₀CoreEquiv_mk]
  exact congrArg stdSimplex.obj₀Equiv congr($(CoreEnriched.sHomObj₀Iso_hom_ι Δ[n]).app (op ⦋0⦌) x)

/-- The inverse of {lean}`π₀SHomObj₀StdSimplexEquiv n` sends {lean}`i : Fin (n + 1)` to the
component of the constant map $`\Delta[0] \longrightarrow \Delta[n]` at vertex {lean}`i`. -/
@[simp]
lemma π₀SHomObj₀StdSimplexEquiv_symm_apply {n : ℕ} (i : Fin (n + 1)) :
    (π₀SHomObj₀StdSimplexEquiv.{u} n).symm i =
      π₀.mk (X := sHom (⟨.of Δ[0], inferInstance⟩ : CatInftyΔ.{u}) ⟨.of Δ[n], inferInstance⟩)
        ⟨(SSet.sHomObj₀Iso Δ[n]).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i),
          mem_core_obj_zero _⟩ := by
  apply (π₀SHomObj₀StdSimplexEquiv.{u} n).injective
  simp

/-- Unlike $`\operatorname{Fun}(\Delta[0], \Delta[n + 1])`, the core functor space
$`\operatorname{Fun}(\Delta[0], \Delta[n + 1])^{\simeq}` in {name}`CatInftyΔ` has at least two
connected components. -/
instance (n : ℕ) :
    Nontrivial
      (π₀ (sHom (⟨.of Δ[0], inferInstance⟩ : CatInftyΔ.{u}) ⟨.of Δ[n + 1], inferInstance⟩)) :=
  (π₀SHomObj₀StdSimplexEquiv (n + 1)).nontrivial

end CatInftyΔ

/-- *$`\mathcal{C}\mathrm{at}_\infty` is a quasicategory* (HTT Definition 3.0.0.1 and Proposition
1.1.5.10): it is the simplicial nerve of the locally Kan simplicial category {name}`CatInftyΔ`. -/
theorem catInfty.quasicategory : Quasicategory catInfty.{u} :=
  inferInstance

end SSet
