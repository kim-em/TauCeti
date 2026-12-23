/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.SerreClass
public import TauCeti.AlgebraicTopology.Singular.Empty
public import TauCeti.CategoryTheory.Abelian.SerreClass.MorphismProperty
import scripts.DocRoles

set_option doc.verso true

/-!
# Singular homology of pairs modulo a Serre class

Let $`Q` be a Serre class in an abelian coefficient category, for instance the torsion abelian
groups. This file proves the five lemma modulo $`Q` for the ambient spaces of topological pairs: a
map of pairs $`f : (X, A) \longrightarrow (X', A')` inducing isomorphisms modulo $`Q` on $`H_n(A)`
and $`H_n(X, A)`, an epimorphism modulo $`Q` on $`H_{n+1}(X, A)` and a monomorphism modulo $`Q` on
$`H_{n-1}(A)`, induces an isomorphism modulo $`Q` on $`H_n(X)`
({forward}`TopPair.isoModSerre_homologyMap_fst`). When the subspaces are empty, an isomorphism
modulo $`Q` on relative homology is one on the homology of the spaces
({forward}`TopPair.isoModSerre_homologyMap_fst_of_isEmpty`). For the class of zero objects the first
is the five lemma for the ambient spaces, {forward}`TopPair.isIso_homologyMap_fst_of_isIso`, derived
here; the second is {name}`TopPair.isIso_homologyMap_fst_of_isEmpty`, which holds for any
preadditive coefficients with homology.

These are the steps of Serre's comparison arguments modulo a class of abelian groups along a
filtration of a space by subspaces, such as the skeletal filtration of the total space of a
fibration.

## References

* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294, Chapter I.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  (Q : ObjectProperty A) [Q.IsSerreClass] {P P' : TopPair.{w}} (f : P ⟶ P')

/-- *The five lemma modulo a Serre class for the ambient space of a pair.* A map of pairs
$`f : (X, A) \longrightarrow (X', A')` inducing isomorphisms modulo a Serre class {lean}`Q` on
$`H_n(A)` and $`H_n(X, A)`, an epimorphism modulo {lean}`Q` on $`H_{n+1}(X, A)` and a monomorphism
modulo {lean}`Q` on $`H_m(A)` for $`m + 1 = n`, induces an isomorphism modulo {lean}`Q` on
$`H_n(X)`. -/
lemma isoModSerre_homologyMap_fst (n : ℕ)
    (hrel' : Q.epiModSerre (TopPair.singularHomologyMap f R (n + 1)))
    (hsnd : Q.isoModSerre (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R n))
    (hrel : Q.isoModSerre (TopPair.singularHomologyMap f R n))
    (hsnd' : ∀ m, m + 1 = n →
      Q.monoModSerre (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R m)) :
    Q.isoModSerre (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n) := by
  have := HomologicalComplex.HomologySequence.isoModSerre_homologyMap_τ₂
    (SSetPair.chainComplexShortComplexMap (toSSetPair.map f) R)
    ((toSSetPair.obj P).shortExact_chainComplexShortComplex R)
    ((toSSetPair.obj P').shortExact_chainComplexShortComplex R) Q n
  simp only [SSetPair.chainComplexShortComplexMap_τ₁, SSetPair.chainComplexShortComplexMap_τ₂,
    SSetPair.chainComplexShortComplexMap_τ₃, ComplexShape.down_Rel] at this
  -- The homology maps of these chain maps are `SSet.homologyMap` and
  -- `TopPair.singularHomologyMap` by definition.
  exact this (fun i (hi : n + 1 = i) ↦ hi ▸ hrel') hsnd hrel fun m (hm : m + 1 = n) ↦ hsnd' m hm

/-- *The five lemma for the ambient space of a pair.* A map of pairs
$`f : (X, A) \longrightarrow (X', A')` inducing isomorphisms $`H_n(A) \cong H_n(A')` and
$`H_n(X, A) \cong H_n(X', A')`, an epimorphism $`H_{n+1}(X, A) \longrightarrow H_{n+1}(X', A')` and
a monomorphism $`H_m(A) \longrightarrow H_m(A')` for $`m + 1 = n`, induces an isomorphism
$`H_n(X) \cong H_n(X')`. -/
lemma isIso_homologyMap_fst_of_isIso (n : ℕ)
    (hrel' : Epi (TopPair.singularHomologyMap f R (n + 1)))
    (hsnd : IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R n))
    (hrel : IsIso (TopPair.singularHomologyMap f R n))
    (hsnd' : ∀ m, m + 1 = n → Mono (SSet.homologyMap (TopCat.toSSet.map (Hom.snd f)) R m)) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n) := by
  -- This is the case of the Serre class of zero objects.
  exact (ObjectProperty.isoModSerre_isZero_iff _).1 <| isoModSerre_homologyMap_fst R IsZero f n
    (ObjectProperty.epiModSerre_of_epi _ _) (ObjectProperty.isoModSerre_of_isIso _ _)
    (ObjectProperty.isoModSerre_of_isIso _ _)
    fun m hm ↦ have := hsnd' m hm; ObjectProperty.monoModSerre_of_mono _ _

/-- A map of pairs $`f : (X, \emptyset) \longrightarrow (X', \emptyset)` whose subspaces are empty
induces an isomorphism modulo a Serre class {lean}`Q` on $`H_n(X) \longrightarrow H_n(X')` if it
induces one on $`H_n(X, \emptyset) \longrightarrow H_n(X', \emptyset)`. Only the target subspace
needs to be assumed empty, since {lean}`f` maps the source subspace into it. -/
lemma isoModSerre_homologyMap_fst_of_isEmpty [IsEmpty P'.snd] (n : ℕ)
    (hrel : Q.isoModSerre (TopPair.singularHomologyMap f R n)) :
    Q.isoModSerre (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n) := by
  have : IsEmpty P.snd := ⟨fun a ↦ isEmptyElim (Hom.snd f a)⟩
  -- For a pair `T` with empty subspace, `Hₙ(X) ⟶ Hₙ(X, ∅)` is an isomorphism.
  have hπ (T : TopPair.{w}) [IsEmpty T.snd] : IsIso (T.singularHomologyπ R n) := inferInstance
  -- Through these isomorphisms, the map on `Hₙ(X)` is the map on `Hₙ(X, ∅)`.
  have h : Q.isoModSerre (SSet.homologyMap (TopCat.toSSet.map (Hom.fst f)) R n ≫
      P'.singularHomologyπ R n) := by
    rw [singularHomologyπ_naturality]
    exact Q.isoModSerre.comp_mem _ _ (Q.isomorphisms_le_isoModSerre _ (hπ P)) hrel
  exact Q.isoModSerre.of_postcomp _ _ (Q.isomorphisms_le_isoModSerre _ (hπ P')) h

end TopPair
