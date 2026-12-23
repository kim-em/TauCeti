/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Projective.LinearYoneda
public import TauCeti.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.Empty

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision
public import TauCeti.AlgebraicTopology.Singular.Relative

set_option doc.verso true

/-!
# Relative singular cohomology and the long exact sequence of a pair

The relative singular cochain complex of a topological pair $`(X, A)` is obtained by applying the
contravariant functor $`\operatorname{Hom}(-, M)` to its relative singular chain complex $`C(X, A)`.
In each degree the short exact sequence of chain complexes $`0 \to C(A) \to C(X) \to C(X, A) \to 0`
splits, since the singular simplices of $`A` form a subset of those of $`X`. Applying
$`\operatorname{Hom}(-, M)` therefore gives a short exact sequence of cochain complexes

$`0 \to C^*(X, A) \to C^*(X) \to C^*(A) \to 0`,

whose long exact cohomology sequence is the long exact sequence of the pair

$`\cdots \to H^n(X, A) \to H^n(X) \to H^n(A) \to H^{n+1}(X, A) \to \cdots`.

A map of pairs $`(X, A) \to (Y, B)` induces maps from the relative cochains and cohomology of
$`(Y, B)` to those of $`(X, A)`, and the connecting morphism is natural for these maps.

## Main declarations

* {forward}`SSetPair.cochainComplexMap`: the map of relative cochain complexes induced by a map of
  pairs of simplicial sets, a quasi-isomorphism when it is one on both components
  ({forward}`SSetPair.quasiIso_cochainComplexMap`); in particular for the inclusion of a restricted
  pair ({forward}`SSetPair.quasiIso_cochainComplexMap_restrictι`). A map of pairs bijecting the
  simplices outside the subspaces induces an isomorphism of relative cochain complexes
  ({forward}`SSetPair.isIso_cochainComplexMap_of_relativeSimplex_equiv`).
* {forward}`SSetPair.cochainComplexπ`: the map from relative to ambient cochains of a pair of
  simplicial sets, natural in maps of pairs ({forward}`SSetPair.cochainComplexπ_naturality`).
* {forward}`TopPair.singularCochainComplex`, {forward}`TopPair.singularCohomology`, and the maps
  {forward}`TopPair.singularCochainComplexMap` and {forward}`TopPair.singularCohomologyMap` induced
  by maps of pairs, with {forward}`TopPair.singularCohomologyFunctor` the functor
  {forward_lean (ns := CategoryTheory)}`TopPairᵒᵖ ⥤ ModuleCat k`;
  {forward}`TopPair.singularCohomologyMap_eq` identifies
  {forward_lean}`TopPair.singularCohomologyMap f` with the map induced by
  {forward}`SSetPair.cochainComplexMap` on cohomology; {forward}`TopPair.singularCohomologyMapIso`
  is the isomorphism on relative cohomology induced by an isomorphism of pairs.
* {forward}`TopPair.isIso_singularCohomologyMap_of_forall_isIso`: a map of pairs inducing
  isomorphisms on the cohomology of the ambient spaces and of the subspaces in every degree induces
  isomorphisms on relative cohomology.
* {forward}`TopPair.isZero_singularCohomology_of_isZero_singularHomology`: relative cohomology
  vanishes in degree $`n` when relative homology with projective coefficients vanishes up to degree
  $`n`.
* {forward}`TopPair.singularCohomologyMap_eq_zero_of_fac` and
  {forward}`TopPair.isZero_singularCohomology_of_surjective_map`: a map of pairs factoring through
  the target subspace induces zero on cohomology; in particular, a pair with surjective subspace map
  has vanishing relative cohomology in every degree.
* {forward}`TopPair.shortExact_singularCochainComplexShortComplex`: the cochain sequence of a pair
  is short exact. In particular the cochains of $`X` coming from relative cochains are those
  vanishing on the singular simplices of $`A`
  ({forward}`TopPair.mem_range_linearYonedaFunctor_map_singularChainComplexπ_f_iff`).
* {forward}`TopPair.singularCohomologyδ`: the connecting morphism $`H^n(A) \to H^m(X, A)` for
  $`n + 1 = m`, with the three exactness statements
  {forward}`TopPair.singularCohomology_exact_relative`,
  {forward}`TopPair.singularCohomology_exact_space` and
  {forward}`TopPair.singularCohomology_exact_subspace`, and its naturality
  {forward}`TopPair.singularCohomologyδ_naturality`.
* {forward}`TopPair.isIso_singularCohomologyMap_map_of_isZero`: if $`H^n(X, A)` and $`H^{n+1}(X, A)`
  vanish, restriction $`H^n(X) \to H^n(A)` is an isomorphism.
* {forward}`TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap`: the map to absolute
  cohomology is natural under maps of pairs induced by continuous maps.
* {forward}`TopPair.singularCohomologyChainCoefficientMap`: the change of chain coefficients
  $`H^n(X, A; R, M) \to H^n(X, A; R', M)` along $`R' \to R`, with its naturality in the pair
  ({forward}`TopPair.singularCohomologyChainCoefficientMap_naturality`) and its compatibility with
  the map to absolute cohomology
  ({forward}`TopPair.singularCohomologyπ_comp_singularCohomologyChainCoefficientMap`);
  {forward}`TopPair.singularCohomologyπ_comp_homologyMap_linearYonedaObjMap` is the same
  compatibility for a change of cochain values.
* {forward}`TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ`: for
  $`S' \subseteq S`, the map $`H^n(X, S) \to H^n(X)` factors through $`H^n(X, S')`; and
  {forward}`TopPair.singularCohomologyπ_ofSubset_univ`: the map $`H^n(X, X) \to H^n(X)` vanishes.
  Their elementwise forms are {forward}`TopPair.mem_range_singularCohomologyπ_of_subset` and
  {forward}`TopPair.eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ`.
* {forward}`TopPair.isIso_singularCohomologyπ_of_isEmpty`: for an empty subspace,
  $`H^n(X, \emptyset) \to H^n(X)` is an isomorphism.
* {forward}`TopCat.singularCohomologyComplRestrict`: the restriction
  $`H^n(X, X \setminus S) \to H^n(X, X \setminus T)` for $`S \subseteq T`, with its composition
  lemma {forward}`TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict` and
  its compatibility {forward}`TopCat.singularCohomologyπ_singularCohomologyComplRestrict_apply` with
  the maps to absolute cohomology.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.1.
* S. Eilenberg and N. Steenrod, _Foundations of Algebraic Topology_, Chapters I--III.
* J. Riou and A. Yang, [relative homology of simplicial-set pairs in
  Mathlib](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/AlgebraicTopology/SimplicialSet/Homology/Relative.lean).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe w v u

namespace SSetPair

open TauCeti.ChainComplex

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C}

/-- The map of relative cochain complexes
$`\operatorname{Hom}(C(Q; R), M) \longrightarrow \operatorname{Hom}(C(P; R), M)` induced by a map
$`f : P \longrightarrow Q` of pairs of simplicial sets: precomposition with the relative chain map
of {lean}`f`. -/
abbrev cochainComplexMap {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    (Q.chainComplex R).linearYonedaObj k M ⟶ (P.chainComplex R).linearYonedaObj k M :=
  (linearYonedaFunctor k M).map (chainComplexMap f R).op

@[simp]
lemma cochainComplexMap_id (P : SSetPair.{w}) :
    cochainComplexMap (R := R) (k := k) (M := M) (𝟙 P) = 𝟙 _ := by
  simp [cochainComplexMap]

@[reassoc]
lemma cochainComplexMap_comp {P Q S : SSetPair.{w}} (f : P ⟶ Q) (g : Q ⟶ S) :
    cochainComplexMap (R := R) (k := k) (M := M) (f ≫ g) =
      cochainComplexMap g ≫ cochainComplexMap f := by
  simp [cochainComplexMap]

/-- A map of pairs of simplicial sets which induces quasi-isomorphisms on the cochains of the
subobjects and of the ambient simplicial sets induces a quasi-isomorphism on relative cochains. -/
lemma quasiIso_cochainComplexMap {P Q : SSetPair.{w}} (f : P ⟶ Q)
    [QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) f.left)]
    [QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) f.right)] :
    QuasiIso (cochainComplexMap (R := R) (k := k) (M := M) f) := by
  -- `Hom(-, M)` carries the morphism of chain sequences `C(X) ⟶ C(Y) ⟶ C(Y, X)` induced by `f` to
  -- a morphism between the short exact cochain sequences of `Q` and of `P`, whose first component
  -- is the relative cochain map and whose other two are the cochain maps of the components.
  have h := HomologicalComplex.HomologySequence.quasiIso_τ₁
    ((linearYonedaFunctor k M).mapShortComplex.map
      (ShortComplex.opMap (chainComplexShortComplexMap f R)))
    (shortExact_map_linearYonedaFunctor k M (Q.shortExact_chainComplexShortComplex R))
    (shortExact_map_linearYonedaFunctor k M (P.shortExact_chainComplexShortComplex R))
    (by
      rw [Functor.mapShortComplex_map_τ₂, ShortComplex.opMap_τ₂, chainComplexShortComplexMap_τ₂]
      exact ‹QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) f.right)›)
    (by
      rw [Functor.mapShortComplex_map_τ₃, ShortComplex.opMap_τ₃, chainComplexShortComplexMap_τ₁]
      exact ‹QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) f.left)›)
  rwa [Functor.mapShortComplex_map_τ₁, ShortComplex.opMap_τ₁, chainComplexShortComplexMap_τ₃] at h

/-- A map of simplicial-set pairs that bijects the ambient simplices outside the subspaces in
every degree induces an isomorphism of relative cochain complexes. -/
theorem isIso_cochainComplexMap_of_relativeSimplex_equiv {P P' : SSetPair.{w}} (f : P ⟶ P')
    (e : ∀ n, P.RelativeSimplex n ≃ P'.RelativeSimplex n)
    (he : ∀ n (x : P.RelativeSimplex n),
      (e n x).val = f.right.app (Opposite.op (SimplexCategory.mk n)) x.val) :
    IsIso (cochainComplexMap (R := R) (k := k) (M := M) f) := by
  have := isIso_chainComplexMap_of_relativeSimplex_equiv f R e he
  exact (linearYonedaFunctor k M).map_isIso (chainComplexMap f R).op

/-- If restricting cochains along the inclusions of a subcomplex {lean}`S` of the ambient simplicial
set of a pair {lean}`P` and of its preimage in the subcomplex of {lean}`P` are quasi-isomorphisms,
then so is restricting relative cochains along the inclusion of the restricted pair. -/
lemma quasiIso_cochainComplexMap_restrictι {P : SSetPair.{w}} (S : P.right.Subcomplex)
    (h₁ : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (S.preimage P.hom).ι))
    (h₂ : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) S.ι)) :
    QuasiIso (cochainComplexMap (R := R) (k := k) (M := M) (P.restrictι S)) := by
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (P.restrictι S).left) := by
    rwa [restrictι_left]
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (P.restrictι S).right) := by
    rwa [restrictι_right]
  exact quasiIso_cochainComplexMap _

variable (R k M) in
/-- The map $`\operatorname{Hom}(C(P), M) \longrightarrow \operatorname{Hom}(C(Y), M)`, where $`Y`
is {lean}`P.right`, from relative to ambient cochains of a pair of simplicial sets: precomposition
with the quotient map from ambient to relative chains. -/
abbrev cochainComplexπ (P : SSetPair.{w}) :
    (P.chainComplex R).linearYonedaObj k M ⟶ (P.right.chainComplex R).linearYonedaObj k M :=
  (linearYonedaFunctor k M).map (P.chainComplexπ R).op

variable (R k M) in
/-- The maps {name}`cochainComplexπ` from relative to ambient cochains are natural in maps of pairs
of simplicial sets. -/
@[reassoc]
lemma cochainComplexπ_naturality {P Q : SSetPair.{w}} (f : P ⟶ Q) :
    cochainComplexπ R k M Q ≫ SSet.cochainComplexMap f.right =
      cochainComplexMap f ≫ cochainComplexπ R k M P := by
  have h := congrArg (fun φ ↦ (linearYonedaFunctor k M).map φ.op) (chainComplexπ_naturality R f)
  simp only [op_comp, Functor.map_comp] at h
  exact h

end SSetPair

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (P : TopPair.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The relative singular cochain complex of a topological pair: in degree $`n`, the
{lean}`k`-module of morphisms from the relative singular $`n`-chains with coefficients in {lean}`R`
to {lean}`M`. -/
abbrev singularCochainComplex : CochainComplex (ModuleCat.{v} k) ℕ :=
  (P.singularChainComplex R).linearYonedaObj k M

variable {P R k M}

/-- The cochain map on relative singular cochains induced by a map of topological pairs. -/
abbrev singularCochainComplexMap {P P' : TopPair.{w}} (f : P ⟶ P') :
    P'.singularCochainComplex R k M ⟶ P.singularCochainComplex R k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map (singularChainComplexMap f R).op

/-- The relative cochain map is the image under $`\operatorname{Hom}(-, M)` of the relative singular
chain map of the associated simplicial-set pair. -/
lemma singularCochainComplexMap_eq {P P' : TopPair.{w}} (f : P ⟶ P') :
    singularCochainComplexMap (R := R) (k := k) (M := M) f =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (SSetPair.chainComplexMap (toSSetPair.map f) R).op := rfl

/-- The cochain map on ambient spaces is the image under $`\operatorname{Hom}(-, M)` of the ambient
component of the induced simplicial-set-pair map. -/
lemma singularCochainComplexMap_fst_eq {P P' : TopPair.{w}} (f : P ⟶ P') :
    TopCat.singularCochainComplexMap (R := R) (k := k) (M := M) (Hom.fst f) =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (SSet.chainComplexMap (toSSetPair.map f).right R).op := by
  rw [toSSetPair_map_right]
  rfl

/-- The degree-{lean}`n` component of the cochain map induced by {lean}`f` acts by precomposition
with the degree-{lean}`n` component of the induced relative singular chain map. -/
@[simp]
lemma singularCochainComplexMap_f_apply {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ)
    (g : (P'.singularCochainComplex R k M).X n) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    (singularCochainComplexMap (R := R) (k := k) (M := M) f).f n g =
      (singularChainComplexMap f R).f n ≫ g := rfl

@[simp]
lemma singularCochainComplexMap_id (P : TopPair.{w}) :
    singularCochainComplexMap (R := R) (k := k) (M := M) (𝟙 P) = 𝟙 _ := by
  simp [singularCochainComplexMap, singularChainComplexMap]

@[reassoc]
lemma singularCochainComplexMap_comp {P P' P'' : TopPair.{w}} (f : P ⟶ P') (g : P' ⟶ P'') :
    singularCochainComplexMap (R := R) (k := k) (M := M) (f ≫ g) =
      singularCochainComplexMap g ≫ singularCochainComplexMap f := by
  simp [singularCochainComplexMap, singularChainComplexMap]

variable (P R k M)

/-- The relative singular cohomology of a topological pair in degree {lean}`n`. -/
protected abbrev singularCohomology (n : ℕ) : ModuleCat.{v} k :=
  (P.singularCochainComplex R k M).homology n

variable {P R k M}

/-- The map on relative singular cohomology induced by a map of topological pairs. -/
protected abbrev singularCohomologyMap {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    P'.singularCohomology R k M n ⟶ P.singularCohomology R k M n :=
  HomologicalComplex.homologyMap (singularCochainComplexMap f) n

@[simp]
lemma singularCohomologyMap_id (P : TopPair.{w}) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (𝟙 P) n = 𝟙 _ := by
  simp [TopPair.singularCohomologyMap]

@[reassoc]
lemma singularCohomologyMap_comp {P P' P'' : TopPair.{w}} (f : P ⟶ P') (g : P' ⟶ P'') (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (f ≫ g) n =
      TopPair.singularCohomologyMap g n ≫ TopPair.singularCohomologyMap f n := by
  simp [TopPair.singularCohomologyMap, singularCochainComplexMap_comp,
    HomologicalComplex.homologyMap_comp]

/-- Changing cochain coefficients by {lean}`f` commutes with pullback along any map of pairs
{lean}`g`. -/
@[reassoc]
lemma singularCohomologyMap_comp_homologyMap_linearYonedaObjMap {P P' : TopPair.{w}} (g : P ⟶ P')
    {N : C} (f : M ⟶ N) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) g n ≫
        HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k f) n =
      HomologicalComplex.homologyMap ((P'.singularChainComplex R).linearYonedaObjMap k f) n ≫
        TopPair.singularCohomologyMap g n := by
  have hc : singularCochainComplexMap (R := R) (k := k) (M := M) g ≫
        (P.singularChainComplex R).linearYonedaObjMap k f =
      (P'.singularChainComplex R).linearYonedaObjMap k f ≫ singularCochainComplexMap g :=
    (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
      (singularChainComplexMap g R) f).symm
  simpa only [HomologicalComplex.homologyMap_comp] using
    congrArg (fun a ↦ HomologicalComplex.homologyMap a n) hc

/-- {name}`TopPair.singularCohomologyMap_comp` evaluated at a class: the map induced by a composite
of maps of pairs is the composite of the induced maps. -/
lemma singularCohomologyMap_comp_apply {P P' P'' : TopPair.{w}} (f : P ⟶ P') (g : P' ⟶ P'')
    (n : ℕ) (x : P''.singularCohomology R k M n) :
    TopPair.singularCohomologyMap (f ≫ g) n x =
      TopPair.singularCohomologyMap f n (TopPair.singularCohomologyMap g n x) := by
  rw [singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- The map $`H^n(X, A; R, M) \longrightarrow H^n(X, A; R', M)` induced by a morphism
$`f : R' \longrightarrow R` of chain coefficients: precomposition with the induced map of relative
singular chains $`C(X, A; R') \longrightarrow C(X, A; R)`. The relative counterpart of
{name}`TopCat.singularCohomologyChainCoefficientMap`. -/
abbrev singularCohomologyChainCoefficientMap (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]
    (M : C) {R R' : C} (f : R' ⟶ R) (n : ℕ) :
    P.singularCohomology R k M n ⟶ P.singularCohomology R' k M n :=
  HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
    (((SSetPair.chainComplexFunctor C).map f).app (toSSetPair.obj P)).op) n

@[simp]
lemma singularCohomologyChainCoefficientMap_id (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] (M : C) {R : C} (n : ℕ) :
    P.singularCohomologyChainCoefficientMap k M (𝟙 R) n = 𝟙 _ := by
  simp only [singularCohomologyChainCoefficientMap, CategoryTheory.Functor.map_id,
    NatTrans.id_app, op_id]
  exact HomologicalComplex.homologyMap_id _ _

@[reassoc]
lemma singularCohomologyChainCoefficientMap_comp (P : TopPair.{w}) (k : Type*) [Ring k]
    [Linear k C] (M : C) {R R' R'' : C} (f : R'' ⟶ R') (g : R' ⟶ R) (n : ℕ) :
    P.singularCohomologyChainCoefficientMap k M (f ≫ g) n =
      P.singularCohomologyChainCoefficientMap k M g n ≫
        P.singularCohomologyChainCoefficientMap k M f n := by
  simp only [singularCohomologyChainCoefficientMap, Functor.map_comp, NatTrans.comp_app, op_comp]
  exact HomologicalComplex.homologyMap_comp _ _ _

/-- The change of chain coefficients commutes with the maps induced by maps of pairs. -/
@[reassoc]
lemma singularCohomologyChainCoefficientMap_naturality {P P' : TopPair.{w}} (g : P ⟶ P')
    (k : Type*) [Ring k] [Linear k C] (M : C) {R R' : C} (f : R' ⟶ R) (n : ℕ) :
    TopPair.singularCohomologyMap g n ≫ P.singularCohomologyChainCoefficientMap k M f n =
      P'.singularCohomologyChainCoefficientMap k M f n ≫ TopPair.singularCohomologyMap g n := by
  have h := congrArg (fun φ ↦ (TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op)
    (((SSetPair.chainComplexFunctor C).map f).naturality (toSSetPair.map g))
  simp only [op_comp, Functor.map_comp] at h
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h.symm).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- The change of chain coefficients commutes with the change of cochain values. -/
@[reassoc]
lemma homologyMap_linearYonedaObjMap_comp_singularCohomologyChainCoefficientMap
    (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C] {R R' M M' : C} (f : R' ⟶ R)
    (g : M ⟶ M') (n : ℕ) :
    HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k g) n ≫
        P.singularCohomologyChainCoefficientMap k M' f n =
      P.singularCohomologyChainCoefficientMap k M f n ≫
        HomologicalComplex.homologyMap ((P.singularChainComplex R').linearYonedaObjMap k g) n := by
  have h := ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
    (((SSetPair.chainComplexFunctor C).map f).app (toSSetPair.obj P)) g
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

variable (R k M) in
/-- An isomorphism of topological pairs $`e : P \cong P'` induces an isomorphism
$`H^n(P') \cong H^n(P)` on relative singular cohomology. -/
def singularCohomologyMapIso {P P' : TopPair.{w}} (e : P ≅ P') (n : ℕ) :
    P'.singularCohomology R k M n ≅ P.singularCohomology R k M n where
  hom := TopPair.singularCohomologyMap e.hom n
  inv := TopPair.singularCohomologyMap e.inv n
  hom_inv_id := by rw [← singularCohomologyMap_comp, e.inv_hom_id, singularCohomologyMap_id]
  inv_hom_id := by rw [← singularCohomologyMap_comp, e.hom_inv_id, singularCohomologyMap_id]

@[simp]
lemma singularCohomologyMapIso_hom {P P' : TopPair.{w}} (e : P ≅ P') (n : ℕ) :
    (singularCohomologyMapIso R k M e n).hom = TopPair.singularCohomologyMap e.hom n :=
  (rfl)

@[simp]
lemma singularCohomologyMapIso_inv {P P' : TopPair.{w}} (e : P ≅ P') (n : ℕ) :
    (singularCohomologyMapIso R k M e n).inv = TopPair.singularCohomologyMap e.inv n :=
  (rfl)

/-- Two maps of pairs of subspaces that agree on points induce the same map on relative singular
cohomology, up to the identifications of the pairs along equalities of the subspaces. This is the
cohomological counterpart of {name}`TopPair.singularHomologyMap_comp_eqToHom_of_eq`. -/
lemma singularCohomologyMap_comp_eqToHom_of_eq {X Y : TopCat.{w}} {s t s₁ t₁ : Set X}
    {s' t' s₁' t₁' : Set Y} {h : s ⊆ t} {h₁ : s₁ ⊆ t₁} {h' : s' ⊆ t'} {h₁' : s₁' ⊆ t₁'}
    (hs : s = s₁) (ht : t = t₁) (hs' : s' = s₁') (ht' : t' = t₁')
    (φ : ofInclusion h ⟶ ofInclusion h') (ψ : ofInclusion h₁ ⟶ ofInclusion h₁')
    (hφψ : ∀ x : t, (Hom.fst φ x).val = (Hom.fst ψ ⟨x, ht ▸ x.property⟩).val) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) φ n ≫
        eqToHom (congrArg (TopPair.singularCohomology · R k M n) (ofInclusion_congr h h₁ hs ht)) =
      eqToHom (congrArg (TopPair.singularCohomology · R k M n) (ofInclusion_congr h' h₁' hs' ht')) ≫
        TopPair.singularCohomologyMap ψ n := by
  subst hs ht hs' ht'
  obtain rfl : φ = ψ := hom_ext_of_fst _ (by ext x; exact Subtype.ext (hφψ x))
  simp

/-- The map induced on relative singular cohomology by a map of topological pairs is the one
induced on the relative cochains of the associated map of pairs of simplicial sets. -/
lemma singularCohomologyMap_eq {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n =
      HomologicalComplex.homologyMap (SSetPair.cochainComplexMap (toSSetPair.map f)) n :=
  congrArg (HomologicalComplex.homologyMap · n) (singularCochainComplexMap_eq f)

/-- A map of topological pairs $`(X, A) \longrightarrow (Y, B)` which induces isomorphisms
$`H^n(Y) \cong H^n(X)` and $`H^n(B) \cong H^n(A)` in every degree induces isomorphisms
$`H^n(Y, B) \cong H^n(X, A)` in every degree. -/
lemma isIso_singularCohomologyMap_of_forall_isIso {P P' : TopPair.{w}} (f : P ⟶ P')
    (hfst : ∀ n, IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (Hom.fst f) n))
    (hsnd : ∀ n, IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (Hom.snd f) n))
    (n : ℕ) : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n) := by
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (toSSetPair.map f).left) :=
    (quasiIso_iff _).2 fun m ↦ (quasiIsoAt_iff_isIso_homologyMap _ m).2 (hsnd m)
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M) (toSSetPair.map f).right) :=
    (quasiIso_iff _).2 fun m ↦ (quasiIsoAt_iff_isIso_homologyMap _ m).2 (hfst m)
  rw [singularCohomologyMap_eq]
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1
    ((quasiIso_iff _).1 (SSetPair.quasiIso_cochainComplexMap (toSSetPair.map f)) n)

variable (R k M)

/-- Relative singular cohomology in degree {lean}`n` as a contravariant functor from topological
pairs to {lean}`k`-modules. -/
-- `@[expose]` is mandated by the module system: without it `map` cannot be characterised at
-- all, since the statement that `map f` is `singularCohomologyMap f.unop n` only typechecks once
-- `obj` unfolds, and an exported statement may unfold only exposed definitions.
@[expose, simps]
def singularCohomologyFunctor (n : ℕ) : TopPair.{w}ᵒᵖ ⥤ ModuleCat.{v} k where
  obj P := P.unop.singularCohomology R k M n
  map f := TopPair.singularCohomologyMap f.unop n
  map_comp f g := singularCohomologyMap_comp g.unop f.unop n

variable (P) {k} in
/-- *Relative cohomology vanishes up to the degree where relative homology does*: for a projective
coefficient object {lean}`R`, if $`H_j(X, A; R) = 0` for $`j \le n`, then $`H^n(X, A; R, M) = 0` for
every object {lean}`M`. The relative singular chains are projective, since they are a direct summand
of the singular chains of $`X`, so their dual $`\operatorname{Hom}(C(X, A; R), M)` is exact wherever
they are ({name}`ChainComplex.exactAt_linearYonedaObj_of_projective`). -/
theorem isZero_singularCohomology_of_isZero_singularHomology [Projective R] (n : ℕ)
    (h : ∀ j ≤ n, IsZero (P.singularHomology R j)) : IsZero (P.singularCohomology R k M n) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ChainComplex.exactAt_linearYonedaObj_of_projective k _ M
    (fun i _ ↦ SSetPair.projective_chainComplex_X R (toSSetPair.obj P) i)
    (fun j hj ↦ (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (h j hj)) le_rfl

/-- A map of pairs $`f : (X, A) \longrightarrow (X', A')` whose map of ambient spaces factors
through the subspace $`A'` induces the zero map on relative singular cohomology. -/
lemma singularCohomologyMap_eq_zero_of_fac {P P' : TopPair.{w}} (f : P ⟶ P')
    (g : P.fst ⟶ P'.snd) (hg : g ≫ P'.map = Hom.fst f) (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) f n = 0 := by
  have hzero : singularCochainComplexMap (R := R) (k := k) (M := M) f = 0 := by
    rw [singularCochainComplexMap, singularChainComplexMap_eq_zero_of_fac f R g hg, op_zero,
      Functor.map_zero]
    rfl
  rw [TopPair.singularCohomologyMap, hzero, HomologicalComplex.homologyMap_zero]

variable (P) in
/-- *A pair whose subspace is everything has no relative cohomology.* If the embedding of the
subspace of {lean}`P` is surjective, the relative singular cohomology of {lean}`P` vanishes in every
degree. -/
lemma isZero_singularCohomology_of_surjective_map (hP : Function.Surjective P.map) (n : ℕ) :
    IsZero (P.singularCohomology R k M n) := by
  -- The identity of `P` factors through the subspace, so it induces zero.
  rw [IsZero.iff_id_eq_zero, ← singularCohomologyMap_id]
  exact singularCohomologyMap_eq_zero_of_fac R k M (𝟙 P)
    (TopCat.ofHom (P.liftSnd (.id _) fun x ↦ hP x)) (by ext x; exact P.map_liftSnd _ _ x) n

/-- *Excising nothing gives no relative cohomology.* If $`T \subseteq X` is empty,
$`H^n(X, X \setminus T)` vanishes in every degree. -/
lemma isZero_singularCohomology_ofSubset_compl_of_eq_empty {X : TopCat.{w}} {T : Set X}
    (hT : T = ∅) (n : ℕ) : IsZero ((ofSubset Tᶜ).singularCohomology R k M n) :=
  isZero_singularCohomology_of_surjective_map (R := R) (k := k) (M := M) (P := ofSubset Tᶜ)
    (fun x ↦ ⟨⟨x, fun hx ↦ by rw [hT] at hx; exact hx⟩,
    -- The subspace map of `ofSubset` is `Subtype.val`, by definition.
    by rw [ofSubset_map]; rfl⟩) n

section LongExactSequence

variable (P)

/-- The cochain sequence $`C\cdot(X, A) \longrightarrow C\cdot(X) \longrightarrow C\cdot(A)` of a
topological pair $`(X, A)`: its maps are induced by the quotient map from the chains of $`X` to the
relative chains of $`(X, A)`, and by the inclusion of $`A` into $`X`. -/
abbrev singularCochainComplexShortComplex : ShortComplex (CochainComplex (ModuleCat.{v} k) ℕ) :=
  ShortComplex.mk (X₁ := P.singularCochainComplex R k M) (X₂ := P.fst.singularCochainComplex R k M)
    (X₃ := P.snd.singularCochainComplex R k M)
    ((TauCeti.ChainComplex.linearYonedaFunctor k M).map (P.singularChainComplexπ R).op)
    (TopCat.singularCochainComplexMap P.map)
    -- The chain sequence of `P` has the chains of `P.fst` and `P.snd` as its middle and left terms
    -- by definition (`toSSetPair_obj_right`, `toSSetPair_obj_left`), so applying `Hom(-, M)` to it
    -- gives this sequence on the nose.
    ((P.singularChainComplexShortComplex R).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor k M)).zero

/-- The cochain sequence of a pair is the image under $`\operatorname{Hom}(-, M)` of its singular
chain sequence. -/
lemma singularCochainComplexShortComplex_eq_map :
    P.singularCochainComplexShortComplex R k M =
      (P.singularChainComplexShortComplex R).op.map
        (TauCeti.ChainComplex.linearYonedaFunctor k M) := rfl

/-- The first map of the cochain sequence is the image under $`\operatorname{Hom}(-, M)` of the
quotient map from ambient to relative singular chains. -/
@[simp]
lemma singularCochainComplexShortComplex_f_eq :
    (P.singularCochainComplexShortComplex R k M).f =
      (TauCeti.ChainComplex.linearYonedaFunctor k M).map (P.singularChainComplexπ R).op := rfl

/-- The second map of the cochain sequence is restriction from the ambient space to the
subspace. -/
@[simp]
lemma singularCochainComplexShortComplex_g_eq :
    (P.singularCochainComplexShortComplex R k M).g =
      TopCat.singularCochainComplexMap P.map := rfl

/-- The cochain sequence
$`0 \longrightarrow C\cdot(X, A) \longrightarrow C\cdot(X) \longrightarrow C\cdot(A) \longrightarrow 0`
of a topological pair is short exact. -/
lemma shortExact_singularCochainComplexShortComplex :
    (P.singularCochainComplexShortComplex R k M).ShortExact :=
  by
    rw [singularCochainComplexShortComplex_eq_map]
    exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k M
      (P.shortExact_singularChainComplexShortComplex R)

/-- *Relative cochains are the cochains vanishing on the subspace.* A singular cochain of the
ambient space of a pair $`(X, A)` comes from a relative cochain exactly when it vanishes on every
singular simplex of $`X` whose image lies in $`A`. -/
theorem mem_range_linearYonedaFunctor_map_singularChainComplexπ_f_iff (n : ℕ)
    (y : ((TopCat.toSSet.obj P.fst).chainComplex R).X n ⟶ M) :
    y ∈ LinearMap.range (((TauCeti.ChainComplex.linearYonedaFunctor k M).map
        (P.singularChainComplexπ R).op).f n).hom ↔
      ∀ σ : (TopCat.toSSet.obj P.fst) _⦋n⦌,
        Set.range (P.fst.toSSetObjEquiv _ σ) ⊆ Set.range P.map →
          (TopCat.toSSet.obj P.fst).ιChainComplex (R := R) σ ≫ y = 0 := by
  have hS := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (P.shortExact_singularCochainComplexShortComplex R k M) n
  refine (SetLike.ext_iff.1 hS.exact.moduleCat_range_eq_ker y).trans
    ((LinearMap.mem_ker (f := ModuleCat.Hom.hom _)).trans ?_)
  -- In degree `n` the restriction of cochains to the subspace is precomposition with the chain
  -- map of the inclusion.
  refine (congrArg (· = 0) (TopCat.singularCochainComplexMap_f_apply P.map n y)).to_iff.trans ?_
  have hP := P.isEmbedding_map.isInducing
  constructor
  · intro h σ hσ
    obtain ⟨τ, rfl⟩ := (hP.mem_range_toSSet_map_app_iff _ σ).2 hσ
    rw [← SSet.ι_chainComplexMap_f_assoc, h]
    exact comp_zero
  · intro h
    refine SSet.chainComplex_hom_ext fun τ ↦ ?_
    rw [SSet.ι_chainComplexMap_f_assoc]
    exact (h _ ((hP.mem_range_toSSet_map_app_iff _ _).1 ⟨τ, rfl⟩)).trans comp_zero.symm

/-- The map $`H^n(X, A) \longrightarrow H^n(X)` from relative to absolute singular cohomology,
induced by the quotient map from the singular chains of $`X` to the relative chains of $`(X, A)`. -/
abbrev singularCohomologyπ (n : ℕ) :
    P.singularCohomology R k M n ⟶ P.fst.singularCohomology R k M n :=
  HomologicalComplex.homologyMap (P.singularCochainComplexShortComplex R k M).f n

/-- The connecting morphism $`H^n(A) \longrightarrow H^m(X, A)` of the long exact sequence of a
topological pair $`(X, A)`, where $`n + 1 = m`. -/
abbrev singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    P.snd.singularCohomology R k M n ⟶ P.singularCohomology R k M m :=
  (P.shortExact_singularCochainComplexShortComplex R k M).δ n m (by simpa)

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma singularCohomologyπ_comp_singularCohomologyMap (n : ℕ) :
    P.singularCohomologyπ R k M n ≫ TopCat.singularCohomologyMap P.map n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, (P.singularCochainComplexShortComplex R k M).zero,
    HomologicalComplex.homologyMap_zero]

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma singularCohomologyMap_comp_singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    TopCat.singularCohomologyMap P.map n ≫ P.singularCohomologyδ R k M n m h = 0 :=
  (P.shortExact_singularCochainComplexShortComplex R k M).comp_δ n m (by simpa)

@[reassoc, elementwise]
lemma singularCohomologyδ_comp_singularCohomologyπ (n m : ℕ) (h : n + 1 = m := by lia) :
    P.singularCohomologyδ R k M n m h ≫ P.singularCohomologyπ R k M m = 0 :=
  (P.shortExact_singularCochainComplexShortComplex R k M).δ_comp n m (by simpa)

-- Only the element-wise form is `simp`: the parent is already proved by simp through Mathlib's
-- `ShortComplex.ShortExact.δ_comp`, so `elementwise (attr := simp)` would fail simpNF.
attribute [simp] singularCohomologyδ_comp_singularCohomologyπ_apply

/-- Exactness at relative cohomology: $`H^n(A) \longrightarrow H^m(X, A) \longrightarrow H^m(X)` is
exact for $`n + 1 = m`. -/
lemma singularCohomology_exact_relative (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _
      ((P.shortExact_singularCochainComplexShortComplex R k M).δ_comp n m (by simpa))).Exact :=
  (P.shortExact_singularCochainComplexShortComplex R k M).homology_exact₁ n m (by simpa)

/-- The map from relative to absolute zeroth singular cohomology is a monomorphism. -/
instance : Mono (P.singularCohomologyπ R k M 0) := by
  let _ : Mono (P.singularCochainComplexShortComplex R k M).f :=
    (P.shortExact_singularCochainComplexShortComplex R k M).mono_f
  let _ : Mono ((P.singularCochainComplexShortComplex R k M).f.f 0) :=
    Functor.map_mono (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℕ) 0)
      (P.singularCochainComplexShortComplex R k M).f
  exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel
    (P.singularCochainComplexShortComplex R k M).f 0 fun i h ↦ by
      rw [ComplexShape.up_Rel] at h
      omega

/-- For a pair $`(X, A)` with $`A` empty, the map $`H^n(X, A) \longrightarrow H^n(X)` is an
isomorphism: the relative singular chains of $`(X, \emptyset)` are the singular chains of $`X`. -/
instance isIso_singularCohomologyπ_of_isEmpty [IsEmpty P.snd] (n : ℕ) :
    IsIso (P.singularCohomologyπ R k M n) := by
  have : IsIso (P.singularChainComplexπ R) := SSetPair.isIso_chainComplexπ _ R
  have : IsIso (P.singularCochainComplexShortComplex R k M).f := by
    rw [singularCochainComplexShortComplex_f_eq]
    exact Functor.map_isIso _ _
  exact (HomologicalComplex.homologyFunctor _ _ n).map_isIso _

/-- Exactness at ambient cohomology: $`H^n(X, A) \longrightarrow H^n(X) \longrightarrow H^n(A)` is
exact. -/
lemma singularCohomology_exact_space (n : ℕ) :
    (ShortComplex.mk _ _ (P.singularCohomologyπ_comp_singularCohomologyMap R k M n)).Exact :=
  (P.shortExact_singularCochainComplexShortComplex R k M).homology_exact₂ n

/-- Exactness at subspace cohomology: $`H^n(X) \longrightarrow H^n(A) \longrightarrow H^m(X, A)` is
exact for $`n + 1 = m`. -/
lemma singularCohomology_exact_subspace (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (P.singularCohomologyMap_comp_singularCohomologyδ R k M n m h)).Exact :=
  (P.shortExact_singularCochainComplexShortComplex R k M).homology_exact₃ n m (by simpa)

/-- If $`H^n(X, A)` and $`H^{n+1}(X, A)` vanish, the inclusion of the subspace induces an
isomorphism $`H^n(X) \cong H^n(A)`. -/
lemma isIso_singularCohomologyMap_map_of_isZero {n : ℕ}
    (h₀ : IsZero (P.singularCohomology R k M n))
    (h₁ : IsZero (P.singularCohomology R k M (n + 1))) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n) :=
  have : Mono (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n) :=
    (P.singularCohomology_exact_space R k M n).mono_g (h₀.eq_of_src _ _)
  have : Epi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n) :=
    (P.singularCohomology_exact_subspace R k M n (n + 1)).epi_f (h₁.eq_of_tgt _ _)
  isIso_of_mono_of_epi _

variable {P R k M}

/-- The morphism of cochain sequences
$`C\cdot(Y, B) \longrightarrow C\cdot(Y) \longrightarrow C\cdot(B)` to
$`C\cdot(X, A) \longrightarrow C\cdot(X) \longrightarrow C\cdot(A)` induced by a map of pairs
$`(X, A) \longrightarrow (Y, B)`. -/
def singularCochainComplexShortComplexMap {P P' : TopPair.{w}} (f : P ⟶ P') :
    P'.singularCochainComplexShortComplex R k M ⟶ P.singularCochainComplexShortComplex R k M where
  τ₁ := singularCochainComplexMap f
  τ₂ := TopCat.singularCochainComplexMap (Hom.fst f)
  τ₃ := TopCat.singularCochainComplexMap (Hom.snd f)
  comm₁₂ := by
    rw [singularCochainComplexMap_eq, singularCochainComplexMap_fst_eq,
      singularCochainComplexShortComplex_f_eq]
    exact (SSetPair.cochainComplexπ_naturality _ k M (toSSetPair.map f)).symm
  comm₂₃ := by
    rw [← TopCat.singularCochainComplexMap_comp, ← TopCat.singularCochainComplexMap_comp, Hom.w]

@[simp]
lemma singularCochainComplexShortComplexMap_τ₁ {P P' : TopPair.{w}} (f : P ⟶ P') :
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₁ =
      singularCochainComplexMap f := (rfl)

@[simp]
lemma singularCochainComplexShortComplexMap_τ₂ {P P' : TopPair.{w}} (f : P ⟶ P') :
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₂ =
      TopCat.singularCochainComplexMap (Hom.fst f) := (rfl)

@[simp]
lemma singularCochainComplexShortComplexMap_τ₃ {P P' : TopPair.{w}} (f : P ⟶ P') :
    (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₃ =
      TopCat.singularCochainComplexMap (Hom.snd f) := (rfl)

/-- On cohomology, the ambient component of the morphism of cochain sequences induced by a map of
pairs {lean}`f` is the singular cohomology map of {lean}`Hom.fst f`. -/
lemma homologyMap_singularCochainComplexShortComplexMap_τ₂ {P P' : TopPair.{w}} (f : P ⟶ P')
    (n : ℕ) :
    HomologicalComplex.homologyMap
        (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₂ n =
      TopCat.singularCohomologyMap (Hom.fst f) n := by
  rw [singularCochainComplexShortComplexMap_τ₂]

/-- On cohomology, the subspace component of the morphism of cochain sequences induced by a map of
pairs {lean}`f` is the singular cohomology map of {lean}`Hom.snd f`. -/
lemma homologyMap_singularCochainComplexShortComplexMap_τ₃ {P P' : TopPair.{w}} (f : P ⟶ P')
    (n : ℕ) :
    HomologicalComplex.homologyMap
        (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).τ₃ n =
      TopCat.singularCohomologyMap (Hom.snd f) n := by
  rw [singularCochainComplexShortComplexMap_τ₃]

/-- The map from relative to absolute cohomology is natural in the pair. -/
@[reassoc]
lemma singularCohomologyπ_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ) :
    P'.singularCohomologyπ R k M n ≫ TopCat.singularCohomologyMap (Hom.fst f) n =
      TopPair.singularCohomologyMap f n ≫ P.singularCohomologyπ R k M n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
    (congrArg (HomologicalComplex.homologyMap · n)
      (singularCochainComplexShortComplexMap (R := R) (k := k) (M := M) f).comm₁₂).symm.trans
        (HomologicalComplex.homologyMap_comp _ _ n)

/-- The change of chain coefficients commutes with the map $`H^n(X, A) \longrightarrow H^n(X)` to
absolute cohomology. -/
@[reassoc]
lemma singularCohomologyπ_comp_singularCohomologyChainCoefficientMap (P : TopPair.{w})
    (k : Type*) [Ring k] [Linear k C] (M : C) {R R' : C} (f : R' ⟶ R) (n : ℕ) :
    P.singularCohomologyπ R k M n ≫ P.fst.singularCohomologyChainCoefficientMap k M f n =
      P.singularCohomologyChainCoefficientMap k M f n ≫ P.singularCohomologyπ R' k M n := by
  have h := congrArg (fun φ ↦ (TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op)
    (NatTrans.congr_app ((SSetPair.chainComplexFunctorπ C).naturality f) (toSSetPair.obj P))
  simp only [NatTrans.comp_app, op_comp, Functor.map_comp] at h
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- Changing cochain values by {lean}`g` commutes with the map $`H^n(X, A) \longrightarrow H^n(X)`
to absolute cohomology. -/
@[reassoc]
lemma singularCohomologyπ_comp_homologyMap_linearYonedaObjMap (P : TopPair.{w}) (k : Type*)
    [Ring k] [Linear k C] {R N : C} (M : C) (g : M ⟶ N) (n : ℕ) :
    P.singularCohomologyπ R k M n ≫ HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj P.fst).chainComplex R).linearYonedaObjMap k g) n =
      HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k g) n ≫
        P.singularCohomologyπ R k N n :=
  (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
        (P.singularChainComplexπ R) g).symm).trans (HomologicalComplex.homologyMap_comp _ _ _))

/-- The image in absolute cohomology of a class pulled back along the map of pairs induced by a
continuous map $`g : X \longrightarrow Y` carrying {lean}`B` into {lean}`A` is the pull-back along
{lean}`g` of its image. -/
lemma singularCohomologyπ_singularCohomologyMap_ofSubsetMap {X Y : TopCat.{w}} {A : Set Y}
    {B : Set X} (g : X ⟶ Y) (hg : Set.MapsTo g B A) (n : ℕ)
    (x : (ofSubset A).singularCohomology R k M n) :
    (ofSubset B).singularCohomologyπ R k M n
        (TopPair.singularCohomologyMap (ofSubsetMap g hg) n x) =
      TopCat.singularCohomologyMap g n ((ofSubset A).singularCohomologyπ R k M n x) := by
  have h := ConcreteCategory.congr_hom (singularCohomologyπ_naturality (R := R) (k := k)
    (M := M) (ofSubsetMap g hg) n) x
  rw [ofSubsetMap_fst] at h
  simp only [ConcreteCategory.comp_apply] at h
  exact h.symm

/-- The connecting morphism of the long exact sequence of a topological pair is natural: for a map
of pairs $`f : (X, A) \longrightarrow (Y, B)`, following $`H^n(B) \longrightarrow H^m(Y, B)` by the
map induced by {lean}`f` on relative cohomology agrees with following the map induced by {lean}`f`
on $`H^n(B)` by $`H^n(A) \longrightarrow H^m(X, A)`. -/
@[reassoc]
lemma singularCohomologyδ_naturality {P P' : TopPair.{w}} (f : P ⟶ P') (n m : ℕ)
    (h : n + 1 = m := by lia) :
    P'.singularCohomologyδ R k M n m h ≫ TopPair.singularCohomologyMap f m =
      TopCat.singularCohomologyMap (Hom.snd f) n ≫ P.singularCohomologyδ R k M n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (singularCochainComplexShortComplexMap f)
    (P'.shortExact_singularCochainComplexShortComplex R k M)
    (P.shortExact_singularCochainComplexShortComplex R k M) n m (by simpa)

/-- For subsets $`S' \subseteq S` of {lean}`X`, the map $`H^n(X, S) \longrightarrow H^n(X)` factors
through $`H^n(X, S') \longrightarrow H^n(X)`, via the map induced by the identity of {lean}`X` as a
map of pairs $`(X, S') \longrightarrow (X, S)`. -/
@[reassoc]
lemma singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ {X : TopCat.{w}}
    {S S' : Set X} (h : Set.MapsTo (𝟙 X) S' S) (n : ℕ) :
    TopPair.singularCohomologyMap (ofSubsetMap (𝟙 X) h) n ≫
        (ofSubset S').singularCohomologyπ R k M n =
      (ofSubset S).singularCohomologyπ R k M n := by
  have hid : TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (Hom.fst (ofSubsetMap (𝟙 X) h)) n = 𝟙 _ := by
    rw [ofSubsetMap_fst]
    exact TopCat.singularCohomologyMap_id X n
  rw [← singularCohomologyπ_naturality, hid]
  exact Category.comp_id _

/-- The map $`H^n(X, X) \longrightarrow H^n(X)` vanishes: it is killed by the restriction
$`H^n(X) \longrightarrow H^n(X)` along the inclusion of the subspace {lean}`X`, which is a split
monomorphism. -/
lemma singularCohomologyπ_ofSubset_univ (X : TopCat.{w}) (n : ℕ) :
    (ofSubset (Set.univ : Set X)).singularCohomologyπ R k M n = 0 := by
  let P := ofSubset (Set.univ : Set X)
  let r : P.fst ⟶ P.snd := TopCat.ofHom ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, by fun_prop⟩
  have hr : r ≫ P.map = 𝟙 P.fst := TopCat.ext fun _ ↦ rfl
  have : Mono (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) P.map n) := by
    refine SplitMono.mono ⟨TopCat.singularCohomologyMap r n, ?_⟩
    rw [← TopCat.singularCohomologyMap_comp, hr, TopCat.singularCohomologyMap_id]
  rw [← cancel_mono (TopCat.singularCohomologyMap P.map n),
    singularCohomologyπ_comp_singularCohomologyMap, zero_comp]

/-- A class of $`H^n(X)` coming from $`H^n(X, S)` comes from $`H^n(X, S')` for every
$`S' \subseteq S`. -/
lemma mem_range_singularCohomologyπ_of_subset {X : TopCat.{w}} {S S' : Set X} (h : S' ⊆ S)
    {n : ℕ} {x : X.singularCohomology R k M n}
    (hx : x ∈ Set.range ((ofSubset S).singularCohomologyπ R k M n)) :
    x ∈ Set.range ((ofSubset S').singularCohomologyπ R k M n) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨_, ConcreteCategory.congr_hom
    (singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ (R := R) (k := k) (M := M)
      (fun _ hx ↦ h hx) n) a⟩

/-- A class of $`H^n(X)` coming from $`H^n(X, S)` with $`S = X` vanishes. -/
lemma eq_zero_of_mem_range_singularCohomologyπ_ofSubset_univ {X : TopCat.{w}} {S : Set X}
    (hS : S = Set.univ) {n : ℕ} {x : X.singularCohomology R k M n}
    (hx : x ∈ Set.range ((ofSubset S).singularCohomologyπ R k M n)) : x = 0 := by
  subst hS
  obtain ⟨a, rfl⟩ := hx
  exact ConcreteCategory.congr_hom (singularCohomologyπ_ofSubset_univ X n) a

end LongExactSequence

end TopPair

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (k : Type*) [Ring k] [Linear k C] (M : C) {X : TopCat.{w}}

/-- The restriction $`H^n(X, X \setminus S) \longrightarrow H^n(X, X \setminus T)` for
$`S \subseteq T`, induced by the identity of {lean}`X`. -/
abbrev singularCohomologyComplRestrict {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    (TopPair.ofSubset Sᶜ).singularCohomology R k M n ⟶
      (TopPair.ofSubset Tᶜ).singularCohomology R k M n :=
  TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_compl h)) n

variable {R k M}

/-- Restricting from the complement of {lean}`S` to the complement of {lean}`T`, then to the
complement of {lean}`Q`, is restricting from the complement of {lean}`S` to the complement of
{lean}`Q`. -/
@[simp]
lemma singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict {S T Q : Set X}
    (h : S ⊆ T) (h' : T ⊆ Q) (n : ℕ) (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    singularCohomologyComplRestrict R k M h' n (singularCohomologyComplRestrict R k M h n a) =
      singularCohomologyComplRestrict R k M (h.trans h') n a := by
  rw [← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (mapsTo_id_compl (h.trans h'))
      (Category.id_comp _)]

/-- Restricting from the complement of {lean}`S` to the complement of {lean}`S` is the identity. -/
@[simp]
lemma singularCohomologyComplRestrict_self_apply {S : Set X} (h : S ⊆ S) (n : ℕ)
    (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    singularCohomologyComplRestrict R k M h n a = a := by
  dsimp only [singularCohomologyComplRestrict]
  rw [TopPair.ofSubsetMap_id, TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- Restricting from the complement of {lean}`S` to the complement of {lean}`T` commutes with the
maps to $`H^n(X)`. -/
@[simp]
lemma singularCohomologyπ_singularCohomologyComplRestrict_apply {S T : Set X} (h : S ⊆ T)
    (n : ℕ) (a : (TopPair.ofSubset Sᶜ).singularCohomology R k M n) :
    (TopPair.ofSubset Tᶜ).singularCohomologyπ R k M n
        (singularCohomologyComplRestrict R k M h n a) =
      (TopPair.ofSubset Sᶜ).singularCohomologyπ R k M n a := by
  rw [← ConcreteCategory.comp_apply,
    TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ]

end TopCat
