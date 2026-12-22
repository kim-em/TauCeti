/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.SpectralSequence.Splitting
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.TopColumn
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Range
import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.TopIndex
import TauCeti.Algebra.Homology.Subobject
import scripts.DocRoles

set_option doc.verso true

/-!
# The top column of the index spectral sequence of a row-finite twisted complex

Let $`m` be a one-sided row-finite twisting cocycle on an arbitrary set $`P` of generators whose
indices are all at most $`q + 1`, and let $`\mathcal{M} \otimes \langle P\rangle` be its twisted
complex on the finite-support vectors finitely supported functions from $`P` to $`M`
({name}`TauCeti.RowFiniteTwistingCocycle.coefficientCochainComplex`). This file extends to
row-finite cocycles the description of the top column of the index spectral sequence that
{name (scope := "TauCeti.Algebra.Homology.DG.Twisted.SpectralSequence.TopColumn")}`TauCeti.TwistingCocycle.indexToTopColumnEInfty_eq_zero_iff`
gives for finitely many generators.

Restricting a vector to the generators of top index $`q + 1` is a cochain map from the twisted
complex to the complex of finite-support families of coefficients on those generators
({forward}`TauCeti.RowFiniteTwistingCocycle.topIndexRestriction`). It kills exactly the classes
coming from the generators of index at most $`q`
({forward}`TauCeti.RowFiniteTwistingCocycle.homologyMap_topIndexRestriction_eq_zero_iff`), which is
also the kernel of the projection of the cohomology onto the top column $`E_\infty` of the limit
page of the index spectral sequence
({forward}`TauCeti.RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff`). So the top column
of the limit page embeds into the cohomology of the generators of top index
({forward}`TauCeti.RowFiniteTwistingCocycle.indexTopColumnEInftyToHomology`).

Evaluating at one generator $`x` of top index is again a cochain map
({forward}`TauCeti.RowFiniteTwistingCocycle.topComponent`), and in cohomology it sends the class of
a cycle $`f` to the class of $`f(x)` in $`H(\mathcal{M})`
({forward}`TauCeti.RowFiniteTwistingCocycle.topComponentCohomology`). When $`x` is the only
generator of top index, a class vanishes on the top column of the limit page exactly when its
component at $`x` vanishes in $`H(\mathcal{M})`
({forward (full := TauCeti.RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero)}`RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero`).

For a Brown model with a single generator of top index, such as Brown's model of a CW complex with a
single top cell, this is the top-column form of the characterization by Barraud, Damian, Humilière
and Oancea of the classes living over the fundamental class of the base (their Proposition 2.6); see
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.LivesOver")}`TauCeti.BrownModel.livesOverFundamentalClass_iff_indexToTopColumnEInfty_ne_zero`.

## Main definitions

* {forward}`TauCeti.RowFiniteTwistingCocycle.topIndexRestriction`: restriction to the generators of
  top index, a cochain map from the twisted complex.
* {forward}`TauCeti.RowFiniteTwistingCocycle.indexToTopColumnEInfty`: the projection of the
  cohomology of the twisted complex onto the top column of the limit page of the index spectral
  sequence.
* {forward}`TauCeti.RowFiniteTwistingCocycle.indexTopColumnEInftyToHomology`: the embedding of that
  top column into the cohomology of the generators of top index.
* {forward}`TauCeti.RowFiniteTwistingCocycle.topComponent`: evaluation at a generator of top index.
* {forward}`TauCeti.RowFiniteTwistingCocycle.topComponentCohomology`: its map
  $`H^k(\mathcal{M} \otimes \langle P\rangle) \to H^{k + q + 1}(\mathcal{M})` in cohomology.

## Main results

* {forward}`TauCeti.RowFiniteTwistingCocycle.homologyMap_topIndexRestriction_eq_zero_iff`: a class
  restricts to zero on the generators of top index exactly when it comes from the generators of
  lower index.
* {forward}`TauCeti.RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff`: a class vanishes
  on the top column of the limit page exactly when its restriction to the generators of top index
  does.
* {forward}`TauCeti.RowFiniteTwistingCocycle.topComponentCohomology_eq_zero_iff`: at the only
  generator of top index, a class has zero component exactly when it comes from the generators of
  lower index.
* {forward (full := TauCeti.RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero)}`RowFiniteTwistingCocycle.indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero`:
  and exactly when it vanishes on the top column of the limit page.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Propositions 2.5 and 2.6.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {M : Type uM} {P : Type uP}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {ind : P → ℤ} {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA} {dM : M →ₗ[R] M}

namespace RowFiniteTwistingCocycle

variable (m : RowFiniteTwistingCocycle 𝒜 dA P ind) (hM : IsDGRightModule hA ℳ dM)
  (hm : ∀ x y, ind x ≤ ind y → m.m x y = 0) {q : ℤ} (hq : ∀ x, ind x ≤ q + 1)
include hm

/-! ### Restriction to the generators of top index -/

include hq in
/-- *Restriction to the generators of top index.* When every generator has index at most $`q + 1`,
restricting a vector of {lean}`P →₀ M` to the generators of index $`q + 1` is a cochain map from the
twisted complex $`\mathcal{M} \otimes \langle P\rangle` to the complex of finite-support families of
coefficients on those generators: no twisting term ends at a generator of top index. It is the
projection {name}`indexCochainComplexProj` of the last stage $`F_{q+1}` of the index filtration,
which is the whole twisted complex, onto its graded piece. -/
noncomputable def topIndexRestriction :
    m.coefficientCochainComplex hM ⟶ rowFiniteIndexGradedPieceComplex ind hM (q + 1) :=
  haveI := m.isIso_indexCochainComplexι hM hm hq
  inv (m.indexCochainComplexι hM hm (q + 1)) ≫ m.indexCochainComplexProj hM hm (q + 1)

/-- On the last stage $`F_{q+1}` of the index filtration, which is the whole twisted complex,
{name}`topIndexRestriction` is the restriction {name}`indexCochainComplexProj` onto the graded piece
of index $`q + 1`. -/
@[reassoc (attr := simp)]
theorem indexCochainComplexι_comp_topIndexRestriction :
    m.indexCochainComplexι hM hm (q + 1) ≫ m.topIndexRestriction hM hm hq =
      m.indexCochainComplexProj hM hm (q + 1) := by
  have := m.isIso_indexCochainComplexι hM hm hq
  rw [topIndexRestriction, IsIso.hom_inv_id_assoc]

/-- In each degree, {name}`topIndexRestriction` restricts a vector to the generators of top index.
-/
@[simp]
theorem topIndexRestriction_f_apply (n : ℤ) (f : (m.coefficientCochainComplex hM).X n) :
    (rowFiniteIndexGradedPieceComplexXEquiv hM (q + 1) n
        (((m.topIndexRestriction hM hm hq).f n).hom f) : {x // ind x = q + 1} →₀ M) =
      (m.coefficientCochainComplexXEquiv hM n f : P →₀ M).subtypeDomain (ind · = q + 1) := by
  have := m.isIso_indexCochainComplexι hM hm hq
  -- Write `f` as the image of a vector `g` of the last stage `F_{q+1}` of the index filtration.
  obtain ⟨g, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((m.indexCochainComplexι hM hm (q + 1)).f n)) f
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    indexCochainComplexι_comp_topIndexRestriction, indexCochainComplexProj_f_apply,
    indexCochainComplexι_apply]
  ext x
  rw [rowFiniteIndexProjection_apply, Finsupp.subtypeDomain_apply]

/-- *The kernel of the restriction to the generators of top index.* A cohomology class of the
twisted complex restricts to zero on the generators of top index $`q + 1` exactly when it comes
from the subcomplex $`F_q` spanned by the generators of index at most {lean}`q`. -/
theorem homologyMap_topIndexRestriction_eq_zero_iff {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    (homologyMap (m.topIndexRestriction hM hm hq) k).hom α = 0 ↔
      α ∈ LinearMap.range (homologyMap (m.indexCochainComplexι hM hm q) k).hom := by
  have := m.isIso_indexCochainComplexι hM hm hq
  set ι := m.indexCochainComplexι hM hm (q + 1)
  set e := homologyMapIso (asIso ι) k
  -- Through the isomorphism `ι : F_{q+1} ⟶ ℳ ⊗ ⟨P⟩`, the restriction is the projection of
  -- `F_{q+1}` onto its graded piece, whose kernel on cohomology is the image of `H^k(F_q)` by the
  -- long exact sequence of `F_q ⟶ F_{q+1} ⟶ ⊕_{ind x = q + 1} ℳ`.
  have hE : LinearMap.range
        (homologyMap (m.indexCochainComplexMap hM hm (Int.le_add_one le_rfl)) k).hom =
      LinearMap.ker (homologyMap (m.indexCochainComplexProj hM hm (q + 1)) k).hom :=
    ((m.indexShortComplex_shortExact hM hm q).homology_exact₂ k).moduleCat_range_eq_ker
  have hr : m.topIndexRestriction hM hm hq = inv ι ≫ m.indexCochainComplexProj hM hm (q + 1) := by
    rw [IsIso.eq_inv_comp, indexCochainComplexι_comp_topIndexRestriction]
  set j := homologyMap (m.indexCochainComplexMap hM hm (Int.le_add_one le_rfl)) k
  have hinv : homologyMap (inv ι) k = e.inv := by simp [e]
  have hj : homologyMap (m.indexCochainComplexι hM hm q) k = j ≫ e.hom := by
    simp [e, ι, j, ← homologyMap_comp]
  rw [hr, homologyMap_comp, hinv, ModuleCat.hom_comp, LinearMap.comp_apply, ← LinearMap.mem_ker,
    ← hE, hj, ModuleCat.mem_range_comp_iso_hom]

/-! ### The top column of the index spectral sequence -/

/-- *The projection onto the top column of the index spectral sequence.* When every generator
has index at most $`q + 1`, the cohomology of the twisted complex is the last piece of the
filtration of the abutment of the index spectral sequence, and this is its projection onto the
limit object $`E_\infty` at {lean}`q`, the top column of the limit page. -/
noncomputable abbrev indexToTopColumnEInfty (k : ℤ) :
    (m.coefficientCochainComplex hM).homology k ⟶
      (CochainComplex.spectralObject (m.indexFiltrationFunctor hM hm)).EInfty q k :=
  CochainComplex.filtrationToTopColumnEInfty _ _ (m.indexSubobject_eq_top hM hm hq) k

/-- *Classes detected on the top column.* A cohomology class of the twisted complex vanishes on
the top column of the limit page of the index spectral sequence exactly when its restriction to
the generators of top index vanishes in cohomology. -/
theorem indexToTopColumnEInfty_eq_zero_iff {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    (m.indexToTopColumnEInfty hM hm hq k).hom α = 0 ↔
      (homologyMap (m.topIndexRestriction hM hm hq) k).hom α = 0 := by
  rw [CochainComplex.filtrationToTopColumnEInfty_eq_zero_iff,
    homologyMap_topIndexRestriction_eq_zero_iff, m.indexSubobject_eq_mk hM hm q,
    Subobject.range_homologyMap_mk_arrow_hom]

/-- *The top column of the limit page embeds in the top column of the first page.* The
restriction to the generators of top index factors through the projection onto the top column of
the limit page of the index spectral sequence, by a monomorphism into the cohomology of the
complex of families on the generators of top index. -/
noncomputable def indexTopColumnEInftyToHomology (k : ℤ) :
    (CochainComplex.spectralObject (m.indexFiltrationFunctor hM hm)).EInfty q k ⟶
      (rowFiniteIndexGradedPieceComplex ind hM (q + 1)).homology k :=
  Abelian.epiDesc (m.indexToTopColumnEInfty hM hm hq k)
    (homologyMap (m.topIndexRestriction hM hm hq) k) <| by
      ext x
      have hx := congrArg (fun f ↦ f.hom x) (kernel.condition (m.indexToTopColumnEInfty hM hm hq k))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hx ⊢
      exact (m.indexToTopColumnEInfty_eq_zero_iff hM hm hq _).1 hx

/-- The projection onto the top column of the limit page, followed by its embedding in the
cohomology of the generators of top index, is the restriction to those generators. -/
@[reassoc (attr := simp)]
theorem indexToTopColumnEInfty_comp_indexTopColumnEInftyToHomology (k : ℤ) :
    m.indexToTopColumnEInfty hM hm hq k ≫ m.indexTopColumnEInftyToHomology hM hm hq k =
      homologyMap (m.topIndexRestriction hM hm hq) k :=
  Abelian.comp_epiDesc _ _ _

instance (k : ℤ) : Mono (m.indexTopColumnEInftyToHomology hM hm hq k) := by
  refine (ModuleCat.mono_iff_injective _).2 <| (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨α, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi (m.indexToTopColumnEInfty hM hm hq k)) x
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    indexToTopColumnEInfty_comp_indexTopColumnEInftyToHomology] at hx
  exact (m.indexToTopColumnEInfty_eq_zero_iff hM hm hq α).2 hx

/-! ### The component at a generator of top index -/

/-- *The component at a generator of top index.* When every generator has index at most $`q + 1`,
evaluating a vector of {lean}`P →₀ M` at a generator {lean}`x` of index $`q + 1` is a cochain map
from the twisted complex $`\mathcal{M} \otimes \langle P\rangle` to the complex of {lean}`ℳ`
reindexed so that its degree-$`n` term is $`\mathcal{M} (n + q + 1)`
({name}`TauCeti.shiftedModuleComplex`): no twisting term ends at {lean}`x`. It is the restriction to
the generators of top index followed by the evaluation at {lean}`x`. -/
noncomputable def topComponent (x : {x // ind x = q + 1}) :
    m.coefficientCochainComplex hM ⟶ shiftedModuleComplex.{uR, uA, uM, uP} hM (q + 1) :=
  m.topIndexRestriction hM hm hq ≫ rowFiniteIndexGradedPieceEval hM ind x

/-- In each degree, {name}`topComponent` evaluates a vector at the generator. -/
@[simp]
theorem shiftedModuleComplexXEquiv_topComponent_f (x : {x // ind x = q + 1}) (n : ℤ)
    (f : (m.coefficientCochainComplex hM).X n) :
    (shiftedModuleComplexXEquiv hM (q + 1) n (((m.topComponent hM hm hq x).f n).hom f) : M) =
      (m.coefficientCochainComplexXEquiv hM n f : P →₀ M) x := by
  rw [topComponent, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    shiftedModuleComplexXEquiv_rowFiniteIndexGradedPieceEval_f, topIndexRestriction_f_apply,
    Finsupp.subtypeDomain_apply]

include hq in
/-- The component of a cycle of the twisted complex at a generator of top index is a cycle of
{lean}`ℳ`. -/
theorem dM_coefficientCochainComplexXEquiv_apply_eq_zero (x : {x // ind x = q + 1}) {k : ℤ}
    (f : (m.coefficientCochainComplex hM).X k)
    (hf : ((m.coefficientCochainComplex hM).d k (k + 1)).hom f = 0) :
    dM ((m.coefficientCochainComplexXEquiv hM k f : P →₀ M) x) = 0 := by
  refine dM_apply_eq_zero_of_coefficientDifferential_eq_zero (m := m) hM hm (p := q + 1) ?_ ?_
    x.property
  · rw [rowFiniteIndexFiltration_eq_top ind hq]
    exact Submodule.mem_top
  · exact (m.coefficientCochainComplex_d_eq_zero_iff hM rfl f).1 hf

/-- *The kernel of the component at the only generator of top index.* If {lean}`x` is the only
generator of index $`q + 1`, a cohomology class of the twisted complex has zero component at
{lean}`x` in cohomology exactly when it comes from the subcomplex $`F_q` spanned by the generators
of index at most {lean}`q`. -/
theorem homologyMap_topComponent_eq_zero_iff (x : {x // ind x = q + 1})
    (hx : ∀ y : {x // ind x = q + 1}, y = x) {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    (homologyMap (m.topComponent hM hm hq x) k).hom α = 0 ↔
      α ∈ LinearMap.range (homologyMap (m.indexCochainComplexι hM hm q) k).hom := by
  rw [← m.homologyMap_topIndexRestriction_eq_zero_iff hM hm hq, topComponent, homologyMap_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    map_eq_zero_iff _ (injective_homologyMap_rowFiniteIndexGradedPieceEval hM ind x hx k)]

/-- *The component at a generator of top index in cohomology*,
$`H^k(\mathcal{M} \otimes \langle P\rangle) \to H^{k + q + 1}(\mathcal{M})`: the class of a cycle
$`f` goes to the class in $`H(\mathcal{M})` of its component $`f(x)`
({forward}`TauCeti.RowFiniteTwistingCocycle.topComponentCohomology_homologyπ`). -/
noncomputable def topComponentCohomology (x : {x // ind x = q + 1}) (k : ℤ) :
    (m.coefficientCochainComplex hM).homology k →ₗ[R] hM.cohomologyGrading (k + (q + 1)) :=
  (shiftedModuleComplexHomologyEquiv.{uR, uA, uM, uP} hM (q + 1) k).toLinearMap ∘ₗ
    (homologyMap (m.topComponent hM hm hq x) k).hom

/-- {name}`topComponentCohomology` sends the class of a cycle {lean}`f` to the class in
$`H(\mathcal{M})` of its component at the generator. -/
@[simp]
theorem topComponentCohomology_homologyπ (x : {x // ind x = q + 1}) {k : ℤ}
    (f : (m.coefficientCochainComplex hM).X k)
    (hf : ((m.coefficientCochainComplex hM).d k (k + 1)).hom f = 0) :
    (m.topComponentCohomology hM hm hq x k (((m.coefficientCochainComplex hM).homologyπ k).hom
        ((m.coefficientCochainComplex hM).moduleCatCyclesMk f (k + 1) (by simp) hf)) :
        hM.Cohomology) =
      Submodule.Quotient.mk ⟨(m.coefficientCochainComplexXEquiv hM k f : P →₀ M) x,
        hM.mem_cycles.mpr
          (m.dM_coefficientCochainComplexXEquiv_apply_eq_zero hM hm hq x f hf)⟩ := by
  rw [topComponentCohomology, LinearMap.comp_apply, homologyMap_homologyπ_moduleCatCyclesMk,
    LinearEquiv.coe_toLinearMap, shiftedModuleComplexHomologyEquiv_homologyπ]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

/-- {name}`topComponentCohomology` vanishes on the class of a cycle {lean}`f` exactly when the
component $`f(x)` is a boundary of {lean}`ℳ`. -/
theorem topComponentCohomology_homologyπ_eq_zero_iff (x : {x // ind x = q + 1}) {k : ℤ}
    (f : (m.coefficientCochainComplex hM).X k)
    (hf : ((m.coefficientCochainComplex hM).d k (k + 1)).hom f = 0) :
    m.topComponentCohomology hM hm hq x k (((m.coefficientCochainComplex hM).homologyπ k).hom
        ((m.coefficientCochainComplex hM).moduleCatCyclesMk f (k + 1) (by simp) hf)) = 0 ↔
      (m.coefficientCochainComplexXEquiv hM k f : P →₀ M) x ∈ LinearMap.range dM := by
  rw [← Submodule.coe_eq_zero, topComponentCohomology_homologyπ, hM.quotientMk_eq_zero_iff,
    hM.mem_boundaries]

/-- *The chain characterization of the classes coming from the lower generators.* If {lean}`x` is
the only generator of index $`q + 1`, a cohomology class of the twisted complex has zero component
at {lean}`x` in $`H(\mathcal{M})` exactly when it comes from the subcomplex $`F_q` spanned by the
generators of index at most {lean}`q`. -/
theorem topComponentCohomology_eq_zero_iff (x : {x // ind x = q + 1})
    (hx : ∀ y : {x // ind x = q + 1}, y = x) {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    m.topComponentCohomology hM hm hq x k α = 0 ↔
      α ∈ LinearMap.range (homologyMap (m.indexCochainComplexι hM hm q) k).hom := by
  rw [topComponentCohomology, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.map_eq_zero_iff, m.homologyMap_topComponent_eq_zero_iff hM hm hq x hx]

/-- *Classes detected on the top column, by their component at the top generator.* If {lean}`x` is
the only generator of index $`q + 1`, a cohomology class of the twisted complex vanishes on the top
column of the limit page of the index spectral sequence exactly when its component at {lean}`x`
vanishes in $`H(\mathcal{M})`. -/
theorem indexToTopColumnEInfty_eq_zero_iff_topComponentCohomology_eq_zero
    (x : {x // ind x = q + 1}) (hx : ∀ y : {x // ind x = q + 1}, y = x) {k : ℤ}
    (α : (m.coefficientCochainComplex hM).homology k) :
    (m.indexToTopColumnEInfty hM hm hq k).hom α = 0 ↔
      m.topComponentCohomology hM hm hq x k α = 0 := by
  rw [indexToTopColumnEInfty_eq_zero_iff, homologyMap_topIndexRestriction_eq_zero_iff,
    m.topComponentCohomology_eq_zero_iff hM hm hq x hx]

end RowFiniteTwistingCocycle

end TauCeti
