/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Singular.Triple
import scripts.DocRoles

set_option doc.verso true

/-!
# The long exact sequence of a triple in relative singular cohomology

For a triple $`B \subseteq A \subseteq X` of topological spaces, the relative singular chain
sequence
$`0 \longrightarrow C(A, B) \longrightarrow C(X, B) \longrightarrow C(X, A) \longrightarrow 0` is
short exact and split in each degree
({name}`TauCeti.TopTriple.isSplitMono_singularChainComplexMap_innerToTotal_f`). Applying
$`\operatorname{Hom}(-, M)` therefore gives a short exact sequence of relative singular cochain
complexes

$`0 \longrightarrow C\cdot(X, A) \longrightarrow C\cdot(X, B) \longrightarrow C\cdot(A, B) \longrightarrow 0`

({forward}`TauCeti.TopTriple.shortExact_singularCochainComplexShortComplex`), whose long exact
cohomology sequence is the long exact sequence of the triple

$`\cdots \longrightarrow H^n(X, A) \longrightarrow H^n(X, B) \longrightarrow H^n(A, B) \longrightarrow H^{n+1}(X, A) \longrightarrow \cdots`.

It is the cohomological counterpart of the long exact sequence of a triple in relative singular
homology ({name}`TauCeti.TopTriple.singularHomologyδ`). The short exactness identifies the graded
pieces of the filtration of singular cochains by relative cochains, which underlies the cohomology
spectral sequence of a filtered space.

## Main declarations

* {forward}`TauCeti.TopTriple.singularCochainComplexShortComplex`: the cochain sequence of a triple.
* {forward}`TauCeti.TopTriple.shortExact_singularCochainComplexShortComplex`: it is short exact.
* {forward}`TauCeti.TopTriple.singularCohomologyδ`: the connecting morphism
  $`H^n(A, B) \longrightarrow H^{n+1}(X, A)`, with the zero composites
  {forward}`TauCeti.TopTriple.singularCohomologyMap_totalToOuter_comp_innerToTotal`,
  {forward}`TauCeti.TopTriple.singularCohomologyδ_comp` and
  {forward}`TauCeti.TopTriple.comp_singularCohomologyδ`, the exactness statements
  {forward}`TauCeti.TopTriple.singularCohomology_exact_outer`,
  {forward}`TauCeti.TopTriple.singularCohomology_exact_total` and
  {forward}`TauCeti.TopTriple.singularCohomology_exact_inner`, its naturality
  {forward}`TauCeti.TopTriple.singularCohomologyδ_naturality`, and its factorization through the
  connecting morphism of the outer pair
  {forward}`TauCeti.TopTriple.singularCohomologyδ_eq_singularCohomologyπ_comp`.
* {forward}`TauCeti.TopTriple.isIso_biprod_lift_singularCohomology`: when retractions out of
  $`H^n(X, B)` and $`H^{n+1}(X, B)` split the outer maps
  $`H\cdot(X, A) \longrightarrow H\cdot(X, B)` up to isomorphism, the connecting morphism vanishes
  and $`H^n(X, B)` splits as a binary biproduct.
* {forward}`TauCeti.TopTriple.isIso_singularCohomologyMap_totalToOuter_of_isZero`: if $`H^n(A, B)`
  vanishes, and so does $`H^{n-1}(A, B)` when $`n > 0`, restriction
  $`H^n(X, A) \longrightarrow H^n(X, B)` is an isomorphism.
* {forward}`TauCeti.TopTriple.isIso_singularCohomologyMap_innerToTotal_of_isZero`: if $`H^n(X, A)`
  and $`H^{n+1}(X, A)` vanish, restriction $`H^n(X, B) \longrightarrow H^n(A, B)` is an isomorphism.

## References

* S. Eilenberg and N. Steenrod, _Foundations of Algebraic Topology_, Chapters I--III.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti

namespace TopTriple

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (T : TopTriple.{w}) (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The cochain sequence $`C\cdot(X, A) \longrightarrow C\cdot(X, B) \longrightarrow C\cdot(A, B)`
of a triple $`(X, A, B)`: the image under $`\operatorname{Hom}(-, M)` of its relative singular chain
sequence. -/
abbrev singularCochainComplexShortComplex : ShortComplex (CochainComplex (ModuleCat.{v} k) ℕ) :=
  (T.singularChainComplexShortComplex R).op.map (TauCeti.ChainComplex.linearYonedaFunctor k M)

/-- The cochain sequence
$`0 \longrightarrow C\cdot(X, A) \longrightarrow C\cdot(X, B) \longrightarrow C\cdot(A, B) \longrightarrow 0`
of a triple is short exact. -/
lemma shortExact_singularCochainComplexShortComplex :
    (T.singularCochainComplexShortComplex R k M).ShortExact :=
  TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k M
    (T.shortExact_singularChainComplexShortComplex R)

/-- The connecting morphism $`H^n(A, B) \longrightarrow H^m(X, A)` in the long exact sequence of a
triple $`(X, A, B)`, where $`n + 1 = m`. -/
abbrev singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    (innerPair.obj T).singularCohomology R k M n ⟶ (outerPair.obj T).singularCohomology R k M m :=
  (T.shortExact_singularCochainComplexShortComplex R k M).δ n m (by simpa)

/-- The maps $`H^n(X, A) \longrightarrow H^n(X, B) \longrightarrow H^n(A, B)` of a triple compose to
zero. -/
@[reassoc (attr := simp)]
lemma singularCohomologyMap_totalToOuter_comp_innerToTotal (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (totalToOuter.app T) n ≫
      TopPair.singularCohomologyMap (innerToTotal.app T) n = 0 :=
  ((T.singularCochainComplexShortComplex R k M).map (HomologicalComplex.homologyFunctor _ _ n)).zero

/-- The connecting morphism $`H^n(A, B) \longrightarrow H^m(X, A)` followed by
$`H^m(X, A) \longrightarrow H^m(X, B)` is zero. -/
@[reassoc (attr := simp)]
lemma singularCohomologyδ_comp (n m : ℕ) (h : n + 1 = m := by lia) :
    T.singularCohomologyδ R k M n m h ≫ TopPair.singularCohomologyMap (totalToOuter.app T) m = 0 :=
  (T.shortExact_singularCochainComplexShortComplex R k M).δ_comp n m (by simpa)

/-- The map $`H^n(X, B) \longrightarrow H^n(A, B)` followed by the connecting morphism
$`H^n(A, B) \longrightarrow H^m(X, A)` is zero. -/
@[reassoc (attr := simp)]
lemma comp_singularCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    TopPair.singularCohomologyMap (innerToTotal.app T) n ≫ T.singularCohomologyδ R k M n m h = 0 :=
  (T.shortExact_singularCochainComplexShortComplex R k M).comp_δ n m (by simpa)

/-- Exactness of $`H^n(A, B) \longrightarrow H^m(X, A) \longrightarrow H^m(X, B)` in the long exact
sequence of a triple, for $`n + 1 = m`. -/
lemma singularCohomology_exact_outer (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (T.singularCohomologyδ_comp R k M n m h)).Exact :=
  (T.shortExact_singularCochainComplexShortComplex R k M).homology_exact₁ n m (by simpa)

/-- Exactness of $`H^n(X, A) \longrightarrow H^n(X, B) \longrightarrow H^n(A, B)` in the long exact
sequence of a triple. -/
lemma singularCohomology_exact_total (n : ℕ) :
    ((T.singularCochainComplexShortComplex R k M).map
      (HomologicalComplex.homologyFunctor _ _ n)).Exact :=
  (T.shortExact_singularCochainComplexShortComplex R k M).homology_exact₂ n

/-- Exactness of $`H^n(X, B) \longrightarrow H^n(A, B) \longrightarrow H^m(X, A)` in the long exact
sequence of a triple, for $`n + 1 = m`. -/
lemma singularCohomology_exact_inner (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (T.comp_singularCohomologyδ R k M n m h)).Exact :=
  (T.shortExact_singularCochainComplexShortComplex R k M).homology_exact₃ n m (by simpa)

variable {R k M} in
/-- The connecting morphism of the long exact cohomology sequence of a triple is natural: for a
morphism of triples $`\varphi : (X, A, B) \longrightarrow (X', A', B')`, following
$`H^n(A', B') \longrightarrow H^m(X', A')` by the map induced by {lean}`φ` on $`H^m(X', A')` agrees
with following the map induced by {lean}`φ` on $`H^n(A', B')` by
$`H^n(A, B) \longrightarrow H^m(X, A)`. -/
@[reassoc]
lemma singularCohomologyδ_naturality {T T' : TopTriple.{w}} (φ : T ⟶ T') (n m : ℕ)
    (h : n + 1 = m := by lia) :
    T'.singularCohomologyδ R k M n m h ≫ TopPair.singularCohomologyMap (outerPair.map φ) m =
      TopPair.singularCohomologyMap (innerPair.map φ) n ≫ T.singularCohomologyδ R k M n m h :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((TauCeti.ChainComplex.linearYonedaFunctor k M).mapShortComplex.map
      (ShortComplex.opMap (singularChainComplexShortComplexMap φ R)))
    (T'.shortExact_singularCochainComplexShortComplex R k M)
    (T.shortExact_singularCochainComplexShortComplex R k M) n m (by simpa)

/-- The connecting morphism $`H^n(A, B) \longrightarrow H^m(X, A)` of a triple $`(X, A, B)` is the
map $`H^n(A, B) \longrightarrow H^n(A)` followed by the connecting morphism
$`H^n(A) \longrightarrow H^m(X, A)` of the pair $`(X, A)`. This is the cohomological counterpart of
{name}`TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ`. -/
@[reassoc]
lemma singularCohomologyδ_eq_singularCohomologyπ_comp (n m : ℕ) (h : n + 1 = m := by lia) :
    T.singularCohomologyδ R k M n m h =
      (innerPair.obj T).singularCohomologyπ R k M n ≫
        (outerPair.obj T).singularCohomologyδ R k M n m h := by
  -- The quotient maps from the chain sequence of the pair `(X, A)` to that of the triple induce,
  -- under `Hom(-, M)`, a morphism from the cochain sequence of the triple to that of the pair.
  have key := HomologicalComplex.HomologySequence.δ_naturality
    ((TauCeti.ChainComplex.linearYonedaFunctor k M).mapShortComplex.map
      (ShortComplex.opMap (outerPairToShortComplexMap T R)))
    (T.shortExact_singularCochainComplexShortComplex R k M)
    ((outerPair.obj T).shortExact_singularCochainComplexShortComplex R k M) n m (by simpa)
  simp only [Functor.mapShortComplex_map_τ₁, Functor.mapShortComplex_map_τ₃,
    ShortComplex.opMap_τ₁, ShortComplex.opMap_τ₃, outerPairToShortComplexMap_τ₁,
    outerPairToShortComplexMap_τ₃, op_id] at key
  -- The identity on the cochains of `(X, A)` is presented through `Hom(-, M)`, so it is unfolded up
  -- to reducible defeq.
  erw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id, Category.comp_id] at key
  exact key

/-- *Splitting the cohomology sequence of a triple.* In a triple $`T = (X, A, B)`, if morphisms out
of $`H^n(X, B)` and $`H^{n+1}(X, B)` compose with $`H\cdot(X, A) \longrightarrow H\cdot(X, B)` to
isomorphisms, then $`H^n(X, B) \longrightarrow B_0 \oplus H^n(A, B)` is an isomorphism. -/
theorem isIso_biprod_lift_singularCohomology (n : ℕ) {B₀ B₁ : ModuleCat.{v} k}
    (p₀ : (totalPair.obj T).singularCohomology R k M n ⟶ B₀)
    (p₁ : (totalPair.obj T).singularCohomology R k M (n + 1) ⟶ B₁)
    (hp₀ : IsIso (TopPair.singularCohomologyMap (totalToOuter.app T) n ≫ p₀))
    (hp₁ : IsIso (TopPair.singularCohomologyMap (totalToOuter.app T) (n + 1) ≫ p₁)) :
    IsIso (biprod.lift p₀ (TopPair.singularCohomologyMap (innerToTotal.app T) n)) := by
  let q₀ := TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (totalToOuter.app T) n
  let q₁ := TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (totalToOuter.app T) (n + 1)
  let i₀ := TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (innerToTotal.app T) n
  have hδ : T.singularCohomologyδ R k M n (n + 1) rfl = 0 := by
    rw [← Category.comp_id (T.singularCohomologyδ R k M n (n + 1) rfl),
      ← IsIso.hom_inv_id (q₁ ≫ p₁), ← Category.assoc, ← Category.assoc,
      T.singularCohomologyδ_comp R k M n (n + 1) rfl, zero_comp, zero_comp]
  have hepi : Epi i₀ := (T.singularCohomology_exact_inner R k M n (n + 1) rfl).epi_f hδ
  let r' : (totalPair.obj T).singularCohomology R k M n ⟶
      (outerPair.obj T).singularCohomology R k M n := p₀ ≫ inv (q₀ ≫ p₀)
  have hr' : q₀ ≫ r' = 𝟙 _ := by
    dsimp only [r']
    rw [← Category.assoc]
    exact IsIso.hom_inv_id _
  let spl := ShortComplex.Splitting.ofExactOfRetraction _
    (T.singularCohomology_exact_total R k M n) r' hr' hepi
  have hspl : IsIso (biprod.lift r' i₀) := spl.isoBinaryBiproduct.isIso_hom
  have hfac : biprod.lift r' i₀ ≫ (biprod.mapIso (asIso (q₀ ≫ p₀)) (Iso.refl _)).hom =
      biprod.lift p₀ i₀ :=
    biprod.hom_ext _ _ (by simp [r', biprod.lift_fst_assoc]) (by simp)
  rw [← hfac]
  infer_instance

/-- *Removing an acyclic inner pair*: if $`H^n(A, B)` vanishes, and so does $`H^m(A, B)` for
$`m + 1 = n`, then restriction $`H^n(X, A) \longrightarrow H^n(X, B)` is an isomorphism. -/
theorem isIso_singularCohomologyMap_totalToOuter_of_isZero (n : ℕ)
    (hn : IsZero ((innerPair.obj T).singularCohomology R k M n))
    (hm : ∀ m, m + 1 = n → IsZero ((innerPair.obj T).singularCohomology R k M m)) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (totalToOuter.app T) n) := by
  have : Epi (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (totalToOuter.app T) n) :=
    (T.singularCohomology_exact_total R k M n).epi_f (hn.eq_of_tgt _ _)
  have :
      Mono (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (totalToOuter.app T) n) := by
    cases n with
    | zero =>
      -- In degree `0` there is no earlier term: the cochain map is injective in degree `0`.
      have := (T.shortExact_singularCochainComplexShortComplex R k M).mono_f
      have : Mono ((T.singularCochainComplexShortComplex R k M).f.f 0) := inferInstance
      exact HomologicalComplex.mono_homologyMap_of_mono_of_not_rel
        (T.singularCochainComplexShortComplex R k M).f 0 (by simp)
    | succ m =>
      exact (T.singularCohomology_exact_outer R k M m (m + 1)).mono_g ((hm m rfl).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- *Removing an acyclic outer pair*: if $`H^n(X, A)` and $`H^{n+1}(X, A)` vanish, then restriction
$`H^n(X, B) \longrightarrow H^n(A, B)` is an isomorphism. This is the cohomology form of
{name}`TauCeti.TopTriple.isIso_singularHomologyMap_innerToTotal_of_isZero`. -/
theorem isIso_singularCohomologyMap_innerToTotal_of_isZero (n : ℕ)
    (hn : IsZero ((outerPair.obj T).singularCohomology R k M n))
    (hn' : IsZero ((outerPair.obj T).singularCohomology R k M (n + 1))) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (innerToTotal.app T) n) := by
  have : Mono (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (innerToTotal.app T) n) :=
    (T.singularCohomology_exact_total R k M n).mono_g (hn.eq_of_src _ _)
  have : Epi (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (innerToTotal.app T) n) :=
    (T.singularCohomology_exact_inner R k M n (n + 1)).epi_f (hn'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end TopTriple

end TauCeti
