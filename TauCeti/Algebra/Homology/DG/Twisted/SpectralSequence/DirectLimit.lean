/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.Basic
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Continuation
public import TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.SecondPageMap
public import TauCeti.Algebra.Homology.SpectralSequence.Colimit
public import TauCeti.Algebra.Homology.SpectralSequence.Reindex
import scripts.DocRoles

set_option doc.verso true

/-!
# The index spectral sequence of a continuation system and its direct limit

Let $`S` be a continuation system over a preorder $`\iota` ({name}`TauCeti.ContinuationSystem`):
twisting cocycles $`m(i)` with continuation cocycles $`\nu : m i \to m j` for $`i \le j`, which
compose only up to parametrized cocycles. Each twisted complex carries its index spectral sequence
({name}`TauCeti.TwistingCocycle.indexSpectralSequence`), and each continuation cocycle a morphism of
index spectral sequences ({name}`TauCeti.ContinuationCocycle.indexSpectralSequenceMap`), as soon as
the continuation cocycles do not raise the index.

Suppose that the algebra is concentrated in cohomological degrees $`\le 0`, as the cubical chains on
a loop space are. Then no continuation cocycle raises the index, and the homotopies given by the
parametrized cocycles raise the index filtration by at most one, so homotopic continuation cocycles
induce the same morphisms from the second page $`E_2` on
({name}`TauCeti.ParametrizedCocycle.indexSpectralSequenceMap_hom_eq`). On the first page they need
not. Read from $`E_2` on (page $`3` in Mathlib's numbering, through
{name}`CategoryTheory.SpectralSequence.reindex` with no page shift), they induce the same morphism
of spectral sequences
({forward}`TauCeti.ParametrizedCocycle.reindexMap_indexSpectralSequenceMap_eq`). So the index
spectral sequences of the system, read from $`E_2` on, form a functor on $`\iota`
({forward}`TauCeti.ContinuationSystem.indexSpectralSequenceFunctor`). This is the spectral sequence
counterpart of the cohomology functor {name}`TauCeti.ContinuationSystem.homologyFunctor`, whose maps
are also only functorial up to these homotopies.

When colimits of shape $`\iota` of modules exist and are exact, as filtered colimits are, spectral
sequences have colimits of shape $`\iota`, computed page by page
({name}`CategoryTheory.SpectralSequence.hasColimitsOfShape`). Each term of the colimit of the index
spectral sequences of the system, from $`E_2` on, is the colimit over $`\iota` of the corresponding
terms of the index spectral sequences
({forward}`TauCeti.ContinuationSystem.isColimitPageXMapCocone`). For a system of Floer complexes of
Hamiltonians of increasing slopes, with coefficients in a DG local system $`\mathcal{F}`, this
colimit is the spectral sequence of symplectic homology with DG coefficients of
Barraud–Damian–Humilière–Oancea (Theorem 3.49).

The $`E_2` term of each index spectral sequence is the homology of its classical complex
({name}`TauCeti.TwistingCocycle.indexSpectralSequenceSecondPageXIso`), and the morphism induced by a
continuation cocycle on it is the map induced by the classical continuation map
({name}`TauCeti.ContinuationCocycle.indexSpectralSequenceMap_hom_three_f_comp_secondPageXIso_hom`).
So the classical continuation maps of the system induce a functor on the homology of the classical
complexes ({forward}`TauCeti.ContinuationSystem.indexClassicalHomologyFunctor`), although they
compose only up to homotopy: on homology the classical continuation map of $`i \le i` is the
identity and those of $`i \le j \le l` compose
({forward}`TauCeti.ContinuationSystem.homologyMap_indexClassicalMap_refl`,
{forward}`TauCeti.ContinuationSystem.homologyMap_indexClassicalMap_trans`). This functor is the
second page of
{forward (full := TauCeti.ContinuationSystem.indexSpectralSequenceFunctor)}`indexSpectralSequenceFunctor`
({forward}`TauCeti.ContinuationSystem.indexSpectralSequenceFunctorSecondPageXNatIso`), so the second
page of the colimit is the colimit of the classical homologies
({forward}`TauCeti.ContinuationSystem.isColimitColimitSecondPageXCocone`). This is the algebraic
content of Theorem 3.49(i) of Barraud–Damian–Humilière–Oancea: applied to a system of Floer
complexes with coefficients in a DG local system $`\mathcal{F}`, it identifies the second page of
the colimit with the direct limit of the classical Floer homologies with coefficients in the
cohomology of $`\mathcal{F}`. The classical complexes are the complexes of families in
$`H^k(\mathcal{M})` whose differentials and continuation maps are the matrices of the actions of the
classes of the entries ({name}`TauCeti.TwistingCocycle.indexClassicalComplexIso`,
{name}`TauCeti.ContinuationCocycle.indexClassicalComplexIso_hom_comp_indexCohomologyMap`), and the
classical homology functor is isomorphic to their homology
({forward}`TauCeti.ContinuationSystem.indexCohomologyHomologyNatIso`). The convergence of the
colimit (Theorem 3.49(ii)) is treated in its vanishing case, for coefficients whose cohomology is
bounded below, in {module -checked}`TauCeti.Algebra.Homology.DG.Twisted.DirectLimit.BoundedBelow`,
and, under a common lower bound on the indices with coefficients in degrees $`\le 0`, the later
pages of the colimit are identified with the direct limits of the graded pieces of the abutments in
{module -checked}`TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.Convergence`.

For a constant continuation system both functors have identity maps
({forward}`TauCeti.ContinuationSystem.indexSpectralSequenceFunctor_const_map`,
{forward}`TauCeti.ContinuationSystem.indexClassicalHomologyFunctor_const_map`).

## Main definitions

* {forward}`TauCeti.ContinuationSystem.indexSpectralSequenceFunctor`: the index spectral sequences
  of a continuation system from $`E_2` on, as a functor on $`\iota`.
* {forward}`TauCeti.ContinuationSystem.indexSpectralSequenceFunctorObjPageXIso`: its terms are those
  of the index spectral sequences.
* {forward}`TauCeti.ContinuationSystem.indexClassicalHomologyFunctor`: the homology of the classical
  complexes of the system, with the maps induced by the classical continuation maps.
* {forward}`TauCeti.ContinuationSystem.indexCohomologyHomologyFunctor`: the same on the complexes of
  families in $`H^k(\mathcal{M})`, isomorphic to it by
  {forward (full := TauCeti.ContinuationSystem.indexCohomologyHomologyNatIso)}`indexCohomologyHomologyNatIso`.
* {forward}`TauCeti.ContinuationSystem.indexSpectralSequenceFunctorSecondPageXNatIso`: it is
  isomorphic to the functor of the $`E_2` terms of the index spectral sequences.
* {forward}`TauCeti.ContinuationSystem.colimitSecondPageXCocone`: the $`E_2` term of the colimit
  spectral sequence, as a cocone over the classical homology.

## Main results

* {forward}`TauCeti.ParametrizedCocycle.reindexMap_indexSpectralSequenceMap_eq`: homotopic
  continuation cocycles induce the same morphism of index spectral sequences from $`E_2` on.
* {forward}`TauCeti.ContinuationSystem.indexSpectralSequenceFunctor_map_hom_f`: the maps of the
  functor are those of the continuation cocycles.
* {forward}`TauCeti.ContinuationSystem.isColimitPageXMapCocone`: from $`E_2` on, a term of a page of
  the colimit of the functor is the colimit of the corresponding terms.
* {forward}`TauCeti.ContinuationSystem.indexSpectralSequenceFunctor_map_hom_three_f_comp_secondPageXIso_hom`:
  on $`E_2`, the maps of the functor are induced by the classical continuation maps.
* {forward}`TauCeti.ContinuationSystem.homologyMap_indexClassicalMap_refl`,
  {forward}`TauCeti.ContinuationSystem.homologyMap_indexClassicalMap_trans`: the classical
  continuation maps of the system are functorial on homology.
* {forward}`TauCeti.ContinuationSystem.isColimitColimitSecondPageXCocone`: the $`E_2` term of the
  colimit spectral sequence is the colimit of the classical homology (Theorem 3.49(i)).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorem 3.49 and its proof.
* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  Theorem 2.6.15 (filtered colimits of modules are exact).
-/

public section

open CategoryTheory Limits

namespace TauCeti

universe w uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM}
  [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

namespace ParametrizedCocycle

variable {h : IsDGAlgebra 𝒜 d} {P Q : Type uP} [Fintype P] [Fintype Q] {ind : P → ℤ}
  {indQ : Q → ℤ} {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {ν₀ ν₁ : ContinuationCocycle mP mQ}

/-- *Homotopic continuation cocycles induce the same morphism of index spectral sequences from
$`E_2` on*: over an algebra concentrated in degrees $`\le 0`, continuation cocycles joined by a
parametrized cocycle induce the same morphism once the first pages are dropped. -/
theorem reindexMap_indexSpectralSequenceMap_eq (η : ParametrizedCocycle ν₀ ν₁)
    (hM : IsDGRightModule h ℳ dM) (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥) :
    SpectralSequence.reindexMap (c' := fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))
        (r₀' := 3) 0 (Equiv.refl _) (fun _ _ _ ↦ by simp) (by lia)
        (ν₀.indexSpectralSequenceMap hM fun _ _ ↦ ν₀.ν_eq_zero_of_lt_of_nonpos h𝒜) =
      SpectralSequence.reindexMap (c' := fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))
        (r₀' := 3) 0 (Equiv.refl _) (fun _ _ _ ↦ by simp) (by lia)
        (ν₁.indexSpectralSequenceMap hM fun _ _ ↦ ν₁.ν_eq_zero_of_lt_of_nonpos h𝒜) :=
  SpectralSequence.reindexMap_congr _ _ _ _ fun r _ ↦ η.indexSpectralSequenceMap_hom_eq hM _ _
    (fun _ _ ↦ η.h_eq_zero_of_add_one_lt_of_nonpos h𝒜) (r + 0) (by lia)

end ParametrizedCocycle

namespace ContinuationSystem

variable {h : IsDGAlgebra 𝒜 d} {ι : Type w} [Preorder ι]
  (S : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι) (hM : IsDGRightModule h ℳ dM)
  (h𝒜 : ∀ n, 0 < n → 𝒜 n = ⊥)

/-- *The index spectral sequences of a continuation system*, from the second page $`E_2` on (page
$`3` in Mathlib's numbering), as a functor on {lean}`ι`: $`i` goes to the index spectral sequence of
the twisted complex of $`m(i)` with its first page dropped, and $`i \le j` to the morphism induced
by the continuation cocycle {name}`ν`. It is a functor because, over an algebra concentrated in
degrees $`\le 0`, homotopic continuation cocycles induce the same morphisms from $`E_2` on. The body
is exposed because the statements of {forward}`indexSpectralSequenceFunctor_map` and
{forward}`indexSpectralSequenceFunctor_const_map` only typecheck by unfolding its values. -/
@[expose]
noncomputable def indexSpectralSequenceFunctor :
    ι ⥤ CohomologicalSpectralSequence (ModuleCat.{max uP uM} R) 3 where
  obj i := ((S.m i).indexSpectralSequence dM hM).reindex 0 (Equiv.refl _) (fun _ _ _ ↦ by simp)
    (by lia)
  map g := SpectralSequence.reindexMap 0 (Equiv.refl _) (fun _ _ _ ↦ by simp) (by lia)
    ((S.ν (leOfHom g)).indexSpectralSequenceMap hM fun _ _ ↦
      (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜)
  map_id i := by
    obtain ⟨η⟩ := S.nonempty_refl i
    rw [← η.reindexMap_indexSpectralSequenceMap_eq hM h𝒜,
      ContinuationCocycle.indexSpectralSequenceMap_refl, SpectralSequence.reindexMap_id]
  map_comp g g' := by
    obtain ⟨η⟩ := S.nonempty_comp (leOfHom g) (leOfHom g')
    rw [← η.reindexMap_indexSpectralSequenceMap_eq hM h𝒜,
      ContinuationCocycle.indexSpectralSequenceMap_comp hM _ _
        (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜)
        (fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜),
      SpectralSequence.reindexMap_comp]

/-- The value of {name}`indexSpectralSequenceFunctor` at {lean}`i` is the index spectral sequence of
$`m(i)` from $`E_2` on. -/
@[simp]
theorem indexSpectralSequenceFunctor_obj (i : ι) :
    (S.indexSpectralSequenceFunctor hM h𝒜).obj i =
      ((S.m i).indexSpectralSequence dM hM).reindex (r₀' := 3) 0 (Equiv.refl _)
        (fun _ _ _ ↦ by simp) (by lia) :=
  (rfl)

/-- The maps of {name}`indexSpectralSequenceFunctor` are the morphisms of index spectral sequences
of the continuation cocycles, with their first pages dropped. -/
@[simp]
theorem indexSpectralSequenceFunctor_map {i j : ι} (g : i ⟶ j) :
    (S.indexSpectralSequenceFunctor hM h𝒜).map g =
      SpectralSequence.reindexMap (r₀' := 3) 0 (Equiv.refl _) (fun _ _ _ ↦ by simp) (by lia)
        ((S.ν (leOfHom g)).indexSpectralSequenceMap hM fun _ _ ↦
          (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) :=
  (rfl)

/-- A term of a page of {name}`indexSpectralSequenceFunctor` at {lean}`i` is the corresponding term
of the index spectral sequence of $`m(i)`. -/
noncomputable def indexSpectralSequenceFunctorObjPageXIso (i : ι) (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page r).X pq ≅
      (((S.m i).indexSpectralSequence dM hM).page r).X pq :=
  ((S.m i).indexSpectralSequence dM hM).reindexPageXIso 0 (Equiv.refl _) (fun _ _ _ ↦ by simp)
    (by lia) r r hr (by lia) pq pq rfl

/-- The differentials of {name}`indexSpectralSequenceFunctor` are those of the index spectral
sequences, under the identifications {name}`indexSpectralSequenceFunctorObjPageXIso` of their terms.
-/
theorem indexSpectralSequenceFunctor_obj_page_d (i : ι) (r : ℤ) (hr : 3 ≤ r) (a b : ℤ × ℤ) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page r hr).d a b =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr a).hom ≫
        (((S.m i).indexSpectralSequence dM hM).page r (by omega)).d a b ≫
          (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr b).inv :=
  SpectralSequence.reindex_page_d_eq 0 (Equiv.refl _) (fun _ _ _ ↦ by simp) (by lia) _ r r hr
    (by lia) a b a b rfl rfl

/-- *The identifications {name}`indexSpectralSequenceFunctorObjPageXIso` are natural in continuation
cocycles between stages of two systems*: for a continuation cocycle {name}`ν` from the twisting
cocycle of {lean}`S` at {lean}`i` to that of a continuation system {lean}`S'` at {lean}`j`, with no
entries strictly increasing the index, the morphism of index spectral sequences of {name}`ν` with
its first page dropped is, on the terms of the pages, the morphism of index spectral sequences of
{name}`ν`. -/
@[reassoc]
theorem reindexMap_indexSpectralSequenceMap_hom_f_comp_objPageXIso_hom
    (S' : ContinuationSystem.{w, uR, uA, uP} 𝒜 d h ι) {i j : ι}
    (ν : ContinuationCocycle (S.m i) (S'.m j)) (hν : ∀ x y, S.ind i x < S'.ind j y → ν.ν x y = 0)
    (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) :
    ((SpectralSequence.reindexMap (c' := fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ))
        (r₀' := 3) 0 (Equiv.refl _) (fun _ _ _ ↦ by simp) (by lia)
        (ν.indexSpectralSequenceMap hM hν)).hom r hr).f pq ≫
        (S'.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 j r hr pq).hom =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        ((ν.indexSpectralSequenceMap hM hν).hom r (by lia)).f pq :=
  SpectralSequence.reindexMap_hom_f_comp_reindexPageXIso_hom 0 (Equiv.refl _)
    (fun _ _ _ ↦ by simp) (by lia) _ r r hr (by lia) pq pq rfl

/-- *The maps of {name}`indexSpectralSequenceFunctor` are those of the continuation cocycles*: on
the terms of the pages, identified with those of the index spectral sequences by
{name}`indexSpectralSequenceFunctorObjPageXIso`, the map of $`i \le j` is the morphism of index
spectral sequences of {name}`ν`. -/
@[reassoc]
theorem indexSpectralSequenceFunctor_map_hom_f {i j : ι} (g : i ⟶ j) (r : ℤ) (hr : 3 ≤ r)
    (pq : ℤ × ℤ) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).map g).hom r).f pq ≫
        (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 j r hr pq).hom =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i r hr pq).hom ≫
        (((S.ν (leOfHom g)).indexSpectralSequenceMap hM fun _ _ ↦
          (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜).hom r).f pq :=
  -- The map of `g` is by definition the reindexed morphism of `S.ν (leOfHom g)`
  -- (`indexSpectralSequenceFunctor_map`).
  S.reindexMap_indexSpectralSequenceMap_hom_f_comp_objPageXIso_hom hM h𝒜 S (S.ν (leOfHom g)) _ r hr
    pq

section Const

variable {P : Type uP} [Fintype P] [DecidableEq P] {ind : P → ℤ} (m : TwistingCocycle 𝒜 d P ind)

/-- The index spectral sequence functor of a constant continuation system has identity maps. -/
theorem indexSpectralSequenceFunctor_const_map {i j : ι} (g : i ⟶ j) :
    ((const h ι m).indexSpectralSequenceFunctor hM h𝒜).map g = 𝟙 _ := by
  have hm := congrArg (SpectralSequence.reindexMap
    (c' := fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) (r₀' := 3) 0 (Equiv.refl _)
    (fun _ _ _ ↦ by simp) (by lia)) (ContinuationCocycle.indexSpectralSequenceMap_refl (mP := m)
      hM fun _ _ ↦ ContinuationCocycle.ν_eq_zero_of_lt_of_nonpos _ h𝒜)
  rw [SpectralSequence.reindexMap_id] at hm
  rw [indexSpectralSequenceFunctor_map, const_ν]
  -- `(const h ι m).m i` is `m` by definition (`const_m`).
  exact hm

end Const

/-! ### The second page and the classical continuation maps -/

/-- The term at $`(a, b)` of the second page of {name}`indexSpectralSequenceFunctor` at {lean}`i` is
the homology in degree $`b + 1` of the classical complex of $`m(i)` in coefficient degree
$`a + 2 \cdot b + 1` ({name}`TauCeti.TwistingCocycle.indexSpectralSequenceSecondPageXIso`). -/
noncomputable def indexSpectralSequenceFunctorObjSecondPageXIso (i : ι) (a b : ℤ) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).obj i).page 3).X (a, b) ≅
      ((S.m i).indexClassicalComplex hM (a + 2 * b + 1)).homology (b + 1) :=
  S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i 3 le_rfl (a, b) ≪≫
    (S.m i).indexSpectralSequenceSecondPageXIso hM a b

/-- {name}`indexSpectralSequenceFunctorObjSecondPageXIso` is
{name}`indexSpectralSequenceFunctorObjPageXIso` followed by
{name}`TauCeti.TwistingCocycle.indexSpectralSequenceSecondPageXIso`. -/
@[reassoc]
theorem indexSpectralSequenceFunctorObjSecondPageXIso_hom (i : ι) (a b : ℤ) :
    (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).hom =
      (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i 3 le_rfl (a, b)).hom ≫
        ((S.m i).indexSpectralSequenceSecondPageXIso hM a b).hom :=
  (rfl)

/-- The inverse of {name}`indexSpectralSequenceFunctorObjSecondPageXIso` is that of
{name}`TauCeti.TwistingCocycle.indexSpectralSequenceSecondPageXIso` followed by that of
{name}`indexSpectralSequenceFunctorObjPageXIso`. -/
@[reassoc]
theorem indexSpectralSequenceFunctorObjSecondPageXIso_inv (i : ι) (a b : ℤ) :
    (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).inv =
      ((S.m i).indexSpectralSequenceSecondPageXIso hM a b).inv ≫
        (S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i 3 le_rfl (a, b)).inv :=
  (rfl)

/-- {name}`indexSpectralSequenceFunctorObjSecondPageXIso` is
{name}`indexSpectralSequenceFunctorObjPageXIso` on page $`3` followed by the second-page isomorphism
of the index spectral sequence of $`m(i)`. -/
theorem indexSpectralSequenceFunctorObjSecondPageXIso_eq (i : ι) (a b : ℤ) :
    S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b =
      S.indexSpectralSequenceFunctorObjPageXIso hM h𝒜 i 3 le_rfl (a, b) ≪≫
        (S.m i).indexSpectralSequenceSecondPageXIso hM a b :=
  (rfl)

/-- *On the second page, the maps of {name}`indexSpectralSequenceFunctor` are the classical
continuation maps*: under the identifications {name}`indexSpectralSequenceFunctorObjSecondPageXIso`,
the map of $`i \le j` at $`(a, b)` is the map induced on homology in degree $`b + 1` by the
classical continuation map of {name}`ν` in coefficient degree $`a + 2 \cdot b + 1`. -/
@[reassoc]
theorem indexSpectralSequenceFunctor_map_hom_three_f_comp_secondPageXIso_hom {i j : ι}
    (g : i ⟶ j) (a b : ℤ) :
    (((S.indexSpectralSequenceFunctor hM h𝒜).map g).hom 3).f (a, b) ≫
        (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 j a b).hom =
      (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).hom ≫
        HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
          (fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) (a + 2 * b + 1)) (b + 1) := by
  rw [indexSpectralSequenceFunctorObjSecondPageXIso_hom,
    indexSpectralSequenceFunctorObjSecondPageXIso_hom, Category.assoc,
    indexSpectralSequenceFunctor_map_hom_f_assoc,
    ContinuationCocycle.indexSpectralSequenceMap_hom_three_f_comp_secondPageXIso_hom]

/-- *The classical continuation map of $`i \le i` is the identity on homology*: the continuation
cocycle {name}`ν` of $`i \le i` is only homotopic to the Kronecker cocycle, but over an algebra
concentrated in degrees $`\le 0` its classical continuation map induces the identity on the
homology of the classical complex of $`m(i)`. -/
theorem homologyMap_indexClassicalMap_refl (i : ι) (k q : ℤ) :
    HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
      (fun _ _ ↦ (S.ν (le_refl i)).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q = 𝟙 _ := by
  -- Every pair `(k, q)` is `(a + 2 * b + 1, b + 1)` for a term `(a, b)` of the second page.
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : ℤ, k = a + 2 * b + 1 ∧ q = b + 1 :=
    ⟨k - 2 * q + 1, q - 1, by ring, by ring⟩
  rw [← cancel_epi (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).hom,
    ← S.indexSpectralSequenceFunctor_map_hom_three_f_comp_secondPageXIso_hom hM h𝒜 (𝟙 i),
    CategoryTheory.Functor.map_id, SpectralSequence.id_hom, HomologicalComplex.id_f,
    Category.id_comp, Category.comp_id]

/-- *The classical continuation maps compose on homology*: for $`i \le j \le l` the classical
continuation map of $`i \le l` induces on the homology of the classical complexes the composite of
those of $`i \le j` and $`j \le l`, although the continuation cocycles only compose up to homotopy.
-/
theorem homologyMap_indexClassicalMap_trans {i j l : ι} (hij : i ≤ j) (hjl : j ≤ l) (k q : ℤ) :
    HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
      (fun _ _ ↦ (S.ν (hij.trans hjl)).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q =
      HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
        (fun _ _ ↦ (S.ν hij).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q ≫
      HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
        (fun _ _ ↦ (S.ν hjl).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q := by
  -- Every pair `(k, q)` is `(a + 2 * b + 1, b + 1)` for a term `(a, b)` of the second page.
  obtain ⟨a, b, rfl, rfl⟩ : ∃ a b : ℤ, k = a + 2 * b + 1 ∧ q = b + 1 :=
    ⟨k - 2 * q + 1, q - 1, by ring, by ring⟩
  rw [← cancel_epi (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).hom,
    ← S.indexSpectralSequenceFunctor_map_hom_three_f_comp_secondPageXIso_hom hM h𝒜
      (homOfLE (hij.trans hjl)),
    ← S.indexSpectralSequenceFunctor_map_hom_three_f_comp_secondPageXIso_hom_assoc hM h𝒜
      (homOfLE hij),
    ← S.indexSpectralSequenceFunctor_map_hom_three_f_comp_secondPageXIso_hom hM h𝒜
      (homOfLE hjl),
    ← homOfLE_comp hij hjl, CategoryTheory.Functor.map_comp, SpectralSequence.comp_hom,
    HomologicalComplex.comp_f, Category.assoc]

/-- *The classical homology of a continuation system* in coefficient degree {lean}`k` and degree
{lean}`q`: the functor on {lean}`ι` sending $`i` to the homology in degree {lean}`q` of the
classical complex of $`m(i)` in coefficient degree {lean}`k`, and $`i \le j` to the map induced by
the classical continuation map of {name}`ν`. It is a functor over an algebra concentrated in degrees
$`\le 0`, by {name}`homologyMap_indexClassicalMap_refl` and
{name}`homologyMap_indexClassicalMap_trans`. The body is exposed because the statements of
{forward}`indexClassicalHomologyFunctor_obj`, {forward}`indexClassicalHomologyFunctor_map` and
{forward}`indexSpectralSequenceFunctorSecondPageXNatIso` only typecheck by unfolding its values. -/
@[expose]
noncomputable def indexClassicalHomologyFunctor (k q : ℤ) : ι ⥤ ModuleCat.{max uP uM} R where
  obj i := ((S.m i).indexClassicalComplex hM k).homology q
  map g := HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
    (fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q
  map_id i := S.homologyMap_indexClassicalMap_refl hM h𝒜 i k q
  map_comp g g' := S.homologyMap_indexClassicalMap_trans hM h𝒜 (leOfHom g) (leOfHom g') k q

/-- The value of {name}`indexClassicalHomologyFunctor` at {lean}`i` is the homology of the classical
complex of $`m(i)`. -/
@[simp]
theorem indexClassicalHomologyFunctor_obj (k q : ℤ) (i : ι) :
    (S.indexClassicalHomologyFunctor hM h𝒜 k q).obj i =
      ((S.m i).indexClassicalComplex hM k).homology q :=
  (rfl)

/-- The maps of {name}`indexClassicalHomologyFunctor` are induced by the classical continuation
maps. -/
@[simp]
theorem indexClassicalHomologyFunctor_map (k q : ℤ) {i j : ι} (g : i ⟶ j) :
    (S.indexClassicalHomologyFunctor hM h𝒜 k q).map g =
      HomologicalComplex.homologyMap (ContinuationCocycle.indexClassicalMap hM
        (fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q :=
  (rfl)

/-- *The second pages of the index spectral sequences of a continuation system are its classical
homology*: the functor of the terms at $`(a, b)` of the second pages of
{name}`indexSpectralSequenceFunctor` is isomorphic to {name}`indexClassicalHomologyFunctor`, through
the identifications {name}`indexSpectralSequenceFunctorObjSecondPageXIso`. -/
noncomputable def indexSpectralSequenceFunctorSecondPageXNatIso (a b : ℤ) :
    S.indexSpectralSequenceFunctor hM h𝒜 ⋙ SpectralSequence.pageFunctor _ _ 3 3 le_rfl ⋙
        HomologicalComplex.eval _ _ (a, b) ≅
      S.indexClassicalHomologyFunctor hM h𝒜 (a + 2 * b + 1) (b + 1) :=
  NatIso.ofComponents (fun i ↦ S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b)
    fun g ↦ S.indexSpectralSequenceFunctor_map_hom_three_f_comp_secondPageXIso_hom hM h𝒜 g a b

/-- The components of {name}`indexSpectralSequenceFunctorSecondPageXNatIso` are the identifications
{name}`indexSpectralSequenceFunctorObjSecondPageXIso`. -/
@[simp]
theorem indexSpectralSequenceFunctorSecondPageXNatIso_hom_app (a b : ℤ) (i : ι) :
    (S.indexSpectralSequenceFunctorSecondPageXNatIso hM h𝒜 a b).hom.app i =
      (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).hom :=
  (rfl)

/-- The components of the inverse of {name}`indexSpectralSequenceFunctorSecondPageXNatIso` are the
inverses of the identifications {name}`indexSpectralSequenceFunctorObjSecondPageXIso`. -/
@[simp]
theorem indexSpectralSequenceFunctorSecondPageXNatIso_inv_app (a b : ℤ) (i : ι) :
    (S.indexSpectralSequenceFunctorSecondPageXNatIso hM h𝒜 a b).inv.app i =
      (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).inv :=
  (rfl)

/-- *The classical homology of a continuation system on families in $`H^k(\mathcal{M})`* in
coefficient degree {lean}`k` and degree {lean}`q`: the functor on {lean}`ι` sending $`i` to the
homology in degree {lean}`q` of the complex
{name (full := TauCeti.TwistingCocycle.indexCohomologyComplex)}`indexCohomologyComplex` of $`m(i)`,
of families indexed by the generators with values in $`H^k(\mathcal{M})`, and $`i \le j` to the map
induced by the matrix of the actions on $`H^k(\mathcal{M})` of the classes of the entries of
{name}`ν` ({name}`TauCeti.ContinuationCocycle.indexCohomologyMap`). It is isomorphic to
{name}`indexClassicalHomologyFunctor` ({forward}`indexCohomologyHomologyNatIso`). The body is
exposed because the statements of {forward}`indexCohomologyHomologyFunctor_obj`,
{forward}`indexCohomologyHomologyFunctor_map` and {forward}`indexCohomologyHomologyNatIso` only
typecheck by unfolding its values. -/
@[expose]
noncomputable def indexCohomologyHomologyFunctor (k q : ℤ) : ι ⥤ ModuleCat.{max uP uM} R where
  obj i := ((S.m i).indexCohomologyComplex hM k).homology q
  map g := HomologicalComplex.homologyMap (ContinuationCocycle.indexCohomologyMap hM
    (fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q
  map_id i := by
    rw [ContinuationCocycle.homologyMap_indexCohomologyMap,
      S.homologyMap_indexClassicalMap_refl hM h𝒜 i k q, Category.id_comp, Iso.inv_hom_id]
  map_comp g g' := by
    simp only [ContinuationCocycle.homologyMap_indexCohomologyMap, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [S.homologyMap_indexClassicalMap_trans hM h𝒜 (leOfHom g) (leOfHom g') k q, Category.assoc]

@[simp]
theorem indexCohomologyHomologyFunctor_obj (k q : ℤ) (i : ι) :
    (S.indexCohomologyHomologyFunctor hM h𝒜 k q).obj i =
      ((S.m i).indexCohomologyComplex hM k).homology q :=
  (rfl)

@[simp]
theorem indexCohomologyHomologyFunctor_map (k q : ℤ) {i j : ι} (g : i ⟶ j) :
    (S.indexCohomologyHomologyFunctor hM h𝒜 k q).map g =
      HomologicalComplex.homologyMap (ContinuationCocycle.indexCohomologyMap hM
        (fun _ _ ↦ (S.ν (leOfHom g)).ν_eq_zero_of_lt_of_nonpos h𝒜) k) q :=
  (rfl)

/-- *The classical homology of a continuation system is its classical homology on families in
$`H^k(\mathcal{M})`*, naturally in {lean}`ι`, through the isomorphisms
{name (full := TauCeti.TwistingCocycle.indexClassicalComplexIso)}`indexClassicalComplexIso` of the
classical complexes with the complexes of families. Composed with
{name}`indexSpectralSequenceFunctorSecondPageXNatIso`, it reads the second pages of the index
spectral sequences of the system as the homology of the classical complexes with coefficients in
$`H^k(\mathcal{M})`, along the classical continuation maps. -/
noncomputable def indexCohomologyHomologyNatIso (k q : ℤ) :
    S.indexClassicalHomologyFunctor hM h𝒜 k q ≅ S.indexCohomologyHomologyFunctor hM h𝒜 k q :=
  NatIso.ofComponents
    (fun i ↦ HomologicalComplex.homologyMapIso ((S.m i).indexClassicalComplexIso hM k) q)
    fun g ↦ by
      simp only [indexClassicalHomologyFunctor_map, indexCohomologyHomologyFunctor_map,
        ContinuationCocycle.homologyMap_indexCohomologyMap]
      exact (Iso.hom_inv_id_assoc _ _).symm

@[simp]
theorem indexCohomologyHomologyNatIso_hom_app (k q : ℤ) (i : ι) :
    (S.indexCohomologyHomologyNatIso hM h𝒜 k q).hom.app i =
      HomologicalComplex.homologyMap ((S.m i).indexClassicalComplexIso hM k).hom q :=
  (rfl)

@[simp]
theorem indexCohomologyHomologyNatIso_inv_app (k q : ℤ) (i : ι) :
    (S.indexCohomologyHomologyNatIso hM h𝒜 k q).inv.app i =
      HomologicalComplex.homologyMap ((S.m i).indexClassicalComplexIso hM k).inv q :=
  (rfl)

section Const

variable {P : Type uP} [Fintype P] [DecidableEq P] {ind : P → ℤ} (m : TwistingCocycle 𝒜 d P ind)

/-- The classical homology functor of a constant continuation system has identity maps. -/
theorem indexClassicalHomologyFunctor_const_map (k q : ℤ) {i j : ι} (g : i ⟶ j) :
    ((const h ι m).indexClassicalHomologyFunctor hM h𝒜 k q).map g = 𝟙 _ :=
  -- The continuation cocycles of `const h ι m` are all the Kronecker cocycle of `m` (`const_ν`).
  (const h ι m).homologyMap_indexClassicalMap_refl hM h𝒜 i k q

end Const

/-! ### The direct limit -/

section Colimit

variable [HasColimitsOfShape ι (ModuleCat.{max uP uM} R)]
  [HasExactColimitsOfShape ι (ModuleCat.{max uP uM} R)]

/-- *The terms of the colimit spectral sequence are the colimits of the terms*: from $`E_2` on, the
term at {lean}`pq` on page {lean}`r` of the colimit of {name}`indexSpectralSequenceFunctor` is the
colimit over {lean}`ι` of the terms at {lean}`pq` on page {lean}`r` of the index spectral sequences
of the system, through the maps into the colimit. -/
noncomputable def isColimitPageXMapCocone (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ) :
    IsColimit ((SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 r hr ⋙
      HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ pq).mapCocone
        (colimit.cocone (S.indexSpectralSequenceFunctor hM h𝒜))) :=
  -- Instance search gets stuck on the universe constraints of the instances of `ModuleCat` when
  -- looking for this instance, so it is supplied by hand.
  haveI := SpectralSequence.preservesColimitsOfShape_pageFunctor (C := ModuleCat.{max uP uM} R)
    (c := fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) (r₀ := 3) (J := ι) r hr
  isColimitOfPreserves _ (colimit.isColimit _)

/-- The cocone over {name}`indexClassicalHomologyFunctor` with vertex the term at $`(a, b)` of the
second page $`E_2` (page $`3` in Mathlib's numbering) of the colimit of
{name}`indexSpectralSequenceFunctor`: its leg at $`i` is the inverse of
{name}`indexSpectralSequenceFunctorObjSecondPageXIso` followed by the map of second pages into the
colimit. The body is exposed because the statements of {forward}`colimitSecondPageXCocone_pt` and
{forward}`colimitSecondPageXCocone_ι_app` only typecheck by unfolding its values. -/
@[expose]
noncomputable def colimitSecondPageXCocone (a b : ℤ) :
    Cocone (S.indexClassicalHomologyFunctor hM h𝒜 (a + 2 * b + 1) (b + 1)) :=
  (Cocone.precompose (S.indexSpectralSequenceFunctorSecondPageXNatIso hM h𝒜 a b).inv).obj
    ((SpectralSequence.pageFunctor (ModuleCat.{max uP uM} R) _ 3 3 le_rfl ⋙
      HomologicalComplex.eval (ModuleCat.{max uP uM} R) _ (a, b)).mapCocone
        (colimit.cocone (S.indexSpectralSequenceFunctor hM h𝒜)))

/-- The vertex of {name}`colimitSecondPageXCocone` is the term at $`(a, b)` of the second page of
the colimit spectral sequence. -/
@[simp]
theorem colimitSecondPageXCocone_pt (a b : ℤ) :
    (S.colimitSecondPageXCocone hM h𝒜 a b).pt =
      ((colimit (S.indexSpectralSequenceFunctor hM h𝒜)).page 3).X (a, b) :=
  (rfl)

/-- The leg of {name}`colimitSecondPageXCocone` at {lean}`i` is the inverse of
{name}`indexSpectralSequenceFunctorObjSecondPageXIso` followed by the map of second pages into the
colimit spectral sequence. -/
@[simp]
theorem colimitSecondPageXCocone_ι_app (a b : ℤ) (i : ι) :
    (S.colimitSecondPageXCocone hM h𝒜 a b).ι.app i =
      (S.indexSpectralSequenceFunctorObjSecondPageXIso hM h𝒜 i a b).inv ≫
        ((colimit.ι (S.indexSpectralSequenceFunctor hM h𝒜) i).hom 3).f (a, b) :=
  (rfl)

/-- *The second page of the direct limit spectral sequence is the direct limit of the classical
homology* (BDHO, Theorem 3.49(i)): the term at $`(a, b)` of the second page $`E_2` (page $`3` in
Mathlib's numbering) of the colimit of {name}`indexSpectralSequenceFunctor` is the colimit over
{lean}`ι` of the homology in degree $`b + 1` of the classical complexes in coefficient degree
$`a + 2 \cdot b + 1`, along the classical continuation maps, through the cocone
{name}`colimitSecondPageXCocone`. For Floer complexes of Hamiltonians of increasing slopes with
coefficients in a DG local system $`\mathcal{F}`, this identifies $`E_2` with the classical
symplectic homology with coefficients in the local system $`H(\mathcal{F})`. -/
noncomputable def isColimitColimitSecondPageXCocone (a b : ℤ) :
    IsColimit (S.colimitSecondPageXCocone hM h𝒜 a b) :=
  (IsColimit.precomposeInvEquiv _ _).symm (S.isColimitPageXMapCocone hM h𝒜 3 le_rfl (a, b))

end Colimit

end ContinuationSystem

end TauCeti
