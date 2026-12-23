/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Lifting
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.From
import scripts.DocRoles

set_option doc.verso true

/-!
# Brown models of the chains on the based path space

Let $`R` be a commutative ring and $`B` a space with a point $`b`. The normalized cubical chains
$`C_*(P_b B; R)` on the Moore paths starting at $`b` form a differential graded left module over the
chain algebra $`C_*(\Omega_b B; R)` of the Moore loops at $`b`, which act by concatenation in front
({name}`TauCeti.pathFromChain_isDGLeftModule`). Brown's twisted tensor products model this module by
a semi-free one. A *Brown model* ({forward}`TauCeti.BrownModel`) packages such a model:

* a row-finite twisting cocycle $`m` over $`C_*(\Omega_b B; R)` on a graded set of generators $`P`,
  whose row relation is well-founded, so that its free module $`K_m`, the finitely supported
  functions from $`P` to $`C_*(\Omega_b B; R)` is semi-free;
* the images in $`C_*(P_b B; R)` of the generators, a generator of index $`n` going to a chain of
  dimension $`n`, such that the induced map $`K_m \to C_*(P_b B; R)`, linear over the loop chains,
  commutes with the differentials ({forward}`TauCeti.BrownModel.linearCombination_differential`);
* the statement that this map is a quasi-isomorphism, written on elements: every relative cycle is
  a relative boundary.

For a CW complex, Brown's construction gives a model with one generator for each cell
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.SemifreeModel")}`TauCeti.brownModel`),
and for the circle the two-cell resolution
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.CircleResolution")}`TauCeti.loopCellCocycle`
is one
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.Circle")}`TauCeti.loopCellBrownModel`).
This file shows that a Brown model does not depend on the choices made to build it: any two Brown
models of the same space at the same point, for instance those of two CW structures or of two
choices of paths to the cells, are homologous
({forward}`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy`), even when their generators live
in different universes. When the generators share a universe (after relabelling both models along
{lean}`Equiv.ulift.symm` into the larger of the two universes with
{name}`TauCeti.RowFiniteHomologous.reindex` if needed), their twisted complexes with coefficients in
every DG right module are therefore homotopy equivalent. The homology is compatible with the
comparisons with $`C_*(P_b B; R)`, up to a specified homotopy, and conversely every continuation
cocycle compatible with the comparisons up to homotopy is part of a homology
({forward}`TauCeti.BrownModel.exists_rowFiniteHomologous_ν_eq_of_homotopy`).

The comparison holds for pairs. Let $`Z \subseteq B`, and let the generators of $`M` and $`M'`
contain sets closed under the row relations which span semi-free models of the chains on the paths
from $`b` ending in $`Z`, as Brown's model of a subcomplex sits inside the model of the ambient CW
complex
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Subcomplex")}`TauCeti.exists_brownModel_subcomplex`).
Then the homology can be chosen to restrict to these sub-models: its continuation cocycles and
homotopies carry each set of generators to vectors carried by the corresponding set, and the
homotopy compatible with the comparisons sends them to chains on the paths ending in $`Z`
({forward}`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy_rel`, and
{forward}`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy_inl` for models on generators
$`P_0 \oplus P_1` extending models on $`P_0`). Two compatible choices of Brown models of a CW pair
are therefore homotopy equivalent compatibly with the inclusion. A Brown model can be moved to any
other phantom parameter $`H` of the chains on the path space
({forward}`TauCeti.BrownModel.changePhantom`), so the models built with two phantom parameters are
homologous too. Every Brown model computes the derived tensor product with the ground ring
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor")}`TauCeti.BrownModel.nonempty_localizedFunctor_iso_derivedTensor`,
in {module -checked}`TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor`).

The *base chain* of a generator $`x` ({forward}`TauCeti.BrownModel.baseChain`) is the push-forward
$`e_x` to $`B` of its image, along the end point map $`P_b B \to B`. The end point does not see a
loop concatenated in front, so this push-forward is linear over the augmentation $`\varepsilon` of
the loop chains ({name}`TauCeti.cubicalChainModuleLinearMap_endpoint_smul`), and the equation
$`g(m_x) = \partial (g x)` of the model gives $`\partial e_x = \sum_y \varepsilon(m_{x,y}) e_y`
({forward}`TauCeti.BrownModel.cubicalChainModuleDifferential_baseChain`). So $`x \mapsto e_x` is a
chain map to $`C_*(B; R)` from the twisted complex $`R \otimes_{C_*(\Omega_b B; R)} K_m` of the
ground ring.

## Main definitions

* {forward}`TauCeti.BrownModel` applied to $`B`, $`b`, $`H`, $`R`, $`P` and $`\operatorname{ind}`: a
  semi-free model of $`C_*(P_b B; R)` over $`C_*(\Omega_b B; R)` on the generators $`P` with indices
  $`\operatorname{ind}`.
* {forward}`TauCeti.BrownModel.changePhantom` applied to $`H` and $`M`: the Brown model $`M` moved
  to the phantom parameter $`H`.
* {forward}`TauCeti.BrownModel.baseChain` applied to $`M` and $`x`: the base chain of the generator
  $`x` of $`M`.

## Main results

* {forward}`TauCeti.BrownModel.linearCombination_differential`: the comparison of a Brown model
  commutes with the differentials.
* {forward}`TauCeti.BrownModel.cocycle_m_eq_zero_of_le`: the cocycle of a Brown model is one-sided.
* {forward}`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy`: two Brown models are
  homologous, compatibly with their comparisons.
* {forward}`TauCeti.BrownModel.exists_rowFiniteHomologous_ν_eq_of_homotopy`: a continuation cocycle
  compatible with the comparisons of two Brown models is part of a homology.
* {forward}`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy_rel`: two Brown models containing
  semi-free models of the chains on the paths ending in a subset are homologous compatibly with
  these sub-models.
* {forward}`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy_inl`: the same for Brown models
  on generators $`P_0 \oplus P_1` extending models on $`P_0`, the shape of the models of a CW pair.
* {forward}`TauCeti.BrownModel.cubicalChainModuleDifferential_baseChain`:
  $`\partial e_x = \sum_y \varepsilon(m_{x,y}) e_y` for the base chains $`e_x`.

## References

* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4.
-/

public section

noncomputable section

open Finsupp

universe uB uH uH' uR uP uQ

namespace TauCeti

variable (B : Type uB) [TopologicalSpace B] (b : B) (H : Type uH) (R : Type uR) [CommRing R]
  (P : Type uP) (ind : P → ℤ)

/-- A *Brown model* of the chains $`C_*(P_b B; R)` on the Moore paths starting at {lean}`b`, over
the chains $`C_*(\Omega_b B; R)` on the Moore loops at {lean}`b`: a semi-free row-finite twisting
cocycle $`m` on the generators {lean}`P`, and a quasi-isomorphism from its free module $`K_m` to
$`C_*(P_b B; R)`, linear over the loop chains and given by the images of the generators. The
quasi-isomorphism is stated on elements: every relative cycle $`(u, w)`, with $`D u = 0` and
$`g(u) = d w`, is a relative boundary $`(D u', g(u') + d w')`. -/
@[ext]
structure BrownModel where
  /-- The twisting cocycle, whose free module models the chains on the based path space. -/
  cocycle : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B b R)
    (cubicalChainGrading (MooreLoopSpace B b) R) (cubicalChainDifferential (MooreLoopSpace B b) R)
    P ind
  /-- The row relation of the cocycle is well-founded: the model is semi-free. -/
  wellFounded : WellFounded fun y x ↦ y ∈ (cocycle.m x).support
  /-- The images of the generators in the chains on the based path space. -/
  comparison : P → cubicalChainModule (MoorePathFrom B b) H R
  /-- A generator of index $`n` goes to a chain of dimension $`n`. -/
  comparison_mem : ∀ x, comparison x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x)
  /-- The comparison sends the row of a generator to the boundary of its image. -/
  linearCombination_comparison_m : ∀ x,
    linearCombination (loopChainAlgebra B b R) comparison (cocycle.m x) =
      cubicalChainModuleDifferential (MoorePathFrom B b) H R (comparison x)
  /-- The comparison is a quasi-isomorphism: every relative cycle is a relative boundary. -/
  exists_differential_eq_and_linearCombination_add_eq : ∀ u w,
    rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
      (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
      (d := cubicalChainDifferential (MooreLoopSpace B b) R) cocycle.m u = 0 →
    linearCombination (loopChainAlgebra B b R) comparison u =
      cubicalChainModuleDifferential (MoorePathFrom B b) H R w →
    ∃ u' w', rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) cocycle.m u' = u ∧
      linearCombination (loopChainAlgebra B b R) comparison u' +
        cubicalChainModuleDifferential (MoorePathFrom B b) H R w' = w

namespace BrownModel

variable {B b H R P ind}

/-- *The comparison of a Brown model commutes with the differentials*: it sends the twisted
differential $`D f` of every element {lean}`f` of the free module to the boundary of the image of
{lean}`f`. -/
theorem linearCombination_differential (M : BrownModel B b H R P ind)
    (f : P →₀ loopChainAlgebra B b R) :
    linearCombination (loopChainAlgebra B b R) M.comparison
        (rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
          (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m f) =
      cubicalChainModuleDifferential (MoorePathFrom B b) H R
        (linearCombination (loopChainAlgebra B b R) M.comparison f) :=
  linearCombination_rowFiniteTwistedDifferential (pathFromChain_isDGLeftModule B b H R)
    M.cocycle.m M.linearCombination_comparison_m f

/-- *The cocycle of a Brown model is one-sided*: its entry {lean}`M.cocycle.m x y` vanishes when
{lean}`ind x ≤ ind y`, since it has cohomological degree {lean}`ind y - ind x + 1 > 0` and the loop
chains have no elements of positive degree. -/
theorem cocycle_m_eq_zero_of_le (M : BrownModel B b H R P ind) {x y : P} (h : ind x ≤ ind y) :
    M.cocycle.m x y = 0 :=
  TwistingCocycle.one_sided_of_nonpos _ M.cocycle.mem_graded
    (fun _ hi ↦ cubicalChainGrading_eq_bot (MooreLoopSpace B b) R hi) x y h

variable (H) in
/-- *Changing the phantom parameter of a Brown model.* The same cocycle, with the comparison
composed with the change of phantom monoid {name}`TauCeti.cubicalChainModuleLeftPhantomEquiv` of the
chains on the based path space, is a Brown model for the phantom parameter {lean}`H`. -/
def changePhantom {H' : Type uH'} (M : BrownModel B b H' R P ind) : BrownModel B b H R P ind where
  cocycle := M.cocycle
  wellFounded := M.wellFounded
  comparison :=
    cubicalChainModuleLeftPhantomEquiv (MooreLoopSpace B b) (MoorePathFrom B b) H' H R ∘
      M.comparison
  comparison_mem x := cubicalChainModuleLeftPhantomEquiv_mem (M.comparison_mem x)
  linearCombination_comparison_m x := by
    let L := cubicalChainModuleLeftPhantomEquiv (MooreLoopSpace B b) (MoorePathFrom B b) H' H R
    have hL : L (linearCombination (loopChainAlgebra B b R) M.comparison (M.cocycle.m x)) =
        linearCombination (loopChainAlgebra B b R) (L ∘ M.comparison) (M.cocycle.m x) :=
      apply_linearCombination _ L.toLinearMap _ _
    rw [← hL, M.linearCombination_comparison_m, Function.comp_apply,
      cubicalChainModuleDifferential_leftPhantomEquiv]
  exists_differential_eq_and_linearCombination_add_eq u w hDu huw := by
    let L := cubicalChainModuleLeftPhantomEquiv (MooreLoopSpace B b) (MoorePathFrom B b) H' H R
    have hL (u) : L (linearCombination (loopChainAlgebra B b R) M.comparison u) =
        linearCombination (loopChainAlgebra B b R) (L ∘ M.comparison) u :=
      apply_linearCombination _ L.toLinearMap _ u
    obtain ⟨u', w', hu', hw'⟩ := M.exists_differential_eq_and_linearCombination_add_eq u
      (L.symm w) hDu <| L.injective <| by
        rw [hL, huw, ← cubicalChainModuleDifferential_leftPhantomEquiv, L.apply_symm_apply]
    refine ⟨u', L w', hu', ?_⟩
    rw [← hL, cubicalChainModuleDifferential_leftPhantomEquiv, ← map_add, hw', L.apply_symm_apply]

/-- Changing the phantom parameter keeps the cocycle. -/
@[simp]
theorem changePhantom_cocycle {H' : Type uH'} (M : BrownModel B b H' R P ind) :
    (M.changePhantom H).cocycle = M.cocycle :=
  (rfl)

/-- Changing the phantom parameter composes the comparison with the change of phantom monoid. -/
theorem changePhantom_comparison {H' : Type uH'} (M : BrownModel B b H' R P ind) (x : P) :
    (M.changePhantom H).comparison x =
      cubicalChainModuleLeftPhantomEquiv (MooreLoopSpace B b) (MoorePathFrom B b) H' H R
        (M.comparison x) :=
  (rfl)

/-- *Brown models are unique up to homotopy.* Two Brown models {lean}`M` and {lean}`M'` of the
chains on the based path space, with generators in any two universes, are homologous: there are
continuation cocycles in both directions whose composites are homotopic to the identities. When the
generators share a universe (otherwise first relabel both models along {lean}`Equiv.ulift.symm` into
{lean}`Type (max uP uQ)` with {name}`TauCeti.RowFiniteHomologous.reindex`), the twisted complexes of
{lean}`M` and {lean}`M'` with coefficients in every DG right module are therefore homotopy
equivalent ({name}`TauCeti.RowFiniteHomologous.homotopyEquiv`). The continuation cocycle $`\nu` from
{lean}`M` to {lean}`M'` is compatible with the comparisons: a homotopy $`k`, of degree $`-1` and
given on the generators, joins the comparison of {lean}`M` to the comparison of {lean}`M'` composed
with $`\nu`. This applies to the models of two CW structures on the same space, or of two choices of
paths to the cells. -/
theorem exists_rowFiniteHomologous_homotopy {Q : Type uQ} {indQ : Q → ℤ}
    (M : BrownModel B b H R P ind) (M' : BrownModel B b H R Q indQ) :
    ∃ (E : RowFiniteHomologous (loopChain_isDGAlgebra B b R) M.cocycle M'.cocycle)
      (k : P → cubicalChainModule (MoorePathFrom B b) H R),
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathFrom B b) H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k (M.cocycle.m x) =
        M.comparison x - linearCombination (loopChainAlgebra B b R) M'.comparison (E.ν.ν x) :=
  TauCeti.exists_rowFiniteHomologous_homotopy M.wellFounded M'.wellFounded
    (pathFromChain_isDGLeftModule B b H R) M.comparison_mem M'.comparison_mem
    M.linearCombination_comparison_m M'.linearCombination_comparison_m
    M.exists_differential_eq_and_linearCombination_add_eq
    M'.exists_differential_eq_and_linearCombination_add_eq

/-- *A continuation cocycle compatible with the comparisons of two Brown models is a homotopy
equivalence.* For Brown models {lean}`M` and {lean}`M'` at {lean}`b` and a continuation cocycle
{lean}`ν` from the cocycle of {lean}`M` to that of {lean}`M'` such that a homotopy {lean}`k`, of
degree $`-1` and given on the generators, joins the comparison of {lean}`M` to the comparison of
{lean}`M'` composed with {lean}`ν`, the cocycles are homologous through {lean}`ν`: there is a
continuation cocycle back with both composites homotopic to the identities. So when the generators
share a universe, the coefficient maps of {lean}`ν` are homotopy equivalences of twisted complexes
with coefficients in every DG right module ({name}`TauCeti.RowFiniteHomologous.homotopyEquiv`). -/
theorem exists_rowFiniteHomologous_ν_eq_of_homotopy {Q : Type uQ} {indQ : Q → ℤ}
    (M : BrownModel B b H R P ind) (M' : BrownModel B b H R Q indQ)
    (ν : RowFiniteContinuationCocycle M.cocycle M'.cocycle)
    {k : P → cubicalChainModule (MoorePathFrom B b) H R}
    (hk_mem : ∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x - 1))
    (hk : ∀ x, cubicalChainModuleDifferential (MoorePathFrom B b) H R (k x) +
        rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k (M.cocycle.m x) =
      M.comparison x - linearCombination (loopChainAlgebra B b R) M'.comparison (ν.ν x)) :
    ∃ E : RowFiniteHomologous (loopChain_isDGAlgebra B b R) M.cocycle M'.cocycle, E.ν = ν :=
  ν.exists_rowFiniteHomologous_ν_eq_of_homotopy M.wellFounded M'.wellFounded
    (pathFromChain_isDGLeftModule B b H R) M.comparison_mem M'.comparison_mem
    M'.linearCombination_comparison_m M.exists_differential_eq_and_linearCombination_add_eq
    M'.exists_differential_eq_and_linearCombination_add_eq hk_mem hk

/-- *Brown models of a pair are unique up to homotopy of pairs.* Let {lean}`M` and {lean}`M'` be
Brown models at {lean}`b`, let {lean}`Z` be a subset of {lean}`B`, and let {lean}`s` and {lean}`t`
be sets of generators of {lean}`M` and {lean}`M'`, closed under the row relations, whose images are
chains on the Moore paths from {lean}`b` ending in {lean}`Z`, and on which the comparisons are
quasi-isomorphisms onto those chains: every relative cycle $`(u, w)` with $`u` carried by {lean}`s`
and $`w` a chain on the paths ending in {lean}`Z` is a relative boundary $`(D u', g(u') + d w')`
with $`u'` carried by {lean}`s` and $`w'` a chain on the paths ending in {lean}`Z`, and likewise for
{lean}`t`. So the generators in {lean}`s` and in {lean}`t` span semi-free models of the chains on
the paths from {lean}`b` ending in {lean}`Z`, inside the models {lean}`M` and {lean}`M'` of all the
chains on the paths from {lean}`b`; Brown's model of a subcomplex inside the model of the ambient CW
complex is one ({forward}`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy_inl`).

Then {lean}`M` and {lean}`M'` are homologous compatibly with these sub-models, as in
{name}`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy`: the continuation cocycles $`\nu` and
$`\nu'` in both directions carry {lean}`s` to vectors carried by {lean}`t` and {lean}`t` to vectors
carried by {lean}`s`, the homotopies joining their composites to the identities carry {lean}`s` and
{lean}`t` to vectors carried by {lean}`s` and {lean}`t`, and the homotopy $`k` joining the
comparison of {lean}`M` to the comparison of {lean}`M'` composed with $`\nu` sends {lean}`s` to
chains on the paths ending in {lean}`Z`. -/
theorem exists_rowFiniteHomologous_homotopy_rel {Q : Type uQ} {indQ : Q → ℤ}
    (M : BrownModel B b H R P ind) (M' : BrownModel B b H R Q indQ) {Z : Set B} {s : Set P}
    {t : Set Q} (hs : ∀ x ∈ s, ∀ y ∈ (M.cocycle.m x).support, y ∈ s)
    (ht : ∀ x ∈ t, ∀ y ∈ (M'.cocycle.m x).support, y ∈ t)
    (hsZ : ∀ x ∈ s,
      M.comparison x ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z))
    (htZ : ∀ x ∈ t,
      M'.comparison x ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z))
    (hsrel : ∀ u w, u ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) s →
      w ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) →
      rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u = 0 →
      linearCombination (loopChainAlgebra B b R) M.comparison u =
        cubicalChainModuleDifferential (MoorePathFrom B b) H R w →
      ∃ u' w', u' ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) s ∧
        w' ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) ∧
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
          (d := cubicalChainDifferential (MooreLoopSpace B b) R) M.cocycle.m u' = u ∧
        linearCombination (loopChainAlgebra B b R) M.comparison u' +
          cubicalChainModuleDifferential (MoorePathFrom B b) H R w' = w)
    (htrel : ∀ u w, u ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) t →
      w ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) →
      rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) M'.cocycle.m u = 0 →
      linearCombination (loopChainAlgebra B b R) M'.comparison u =
        cubicalChainModuleDifferential (MoorePathFrom B b) H R w →
      ∃ u' w', u' ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) t ∧
        w' ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) ∧
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
          (d := cubicalChainDifferential (MooreLoopSpace B b) R) M'.cocycle.m u' = u ∧
        linearCombination (loopChainAlgebra B b R) M'.comparison u' +
          cubicalChainModuleDifferential (MoorePathFrom B b) H R w' = w) :
    ∃ (E : RowFiniteHomologous (loopChain_isDGAlgebra B b R) M.cocycle M'.cocycle)
      (k : P → cubicalChainModule (MoorePathFrom B b) H R),
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-ind x - 1)) ∧
      (∀ x, cubicalChainModuleDifferential (MoorePathFrom B b) H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k (M.cocycle.m x) =
        M.comparison x - linearCombination (loopChainAlgebra B b R) M'.comparison (E.ν.ν x)) ∧
      (∀ x ∈ s, E.ν.ν x ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) t ∧
        k x ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z)) ∧
      (∀ y ∈ t, E.ν'.ν y ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) s) ∧
      (∀ x ∈ s, E.homP.h x ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) s) ∧
      ∀ y ∈ t, E.homQ.h y ∈ supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) t := by
  -- The chains on the paths ending in `Z` form a submodule over the loop chains, since
  -- concatenating a loop in front does not move the end point.
  let N₀ : Submodule (loopChainAlgebra B b R) (cubicalChainModule (MoorePathFrom B b) H R) :=
    cubicalChainModuleLeftSupportedIn H R (S := MoorePathFrom.endpoint B b ⁻¹' Z) fun ω γ hγ ↦ by
      simpa only [Set.mem_preimage, MoorePathFrom.smul_eq_leftAct,
        MoorePathFrom.endpoint_leftAct] using hγ
  have hN₀ (w : cubicalChainModule (MoorePathFrom B b) H R) :
      w ∈ N₀ ↔ w ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) :=
    mem_cubicalChainModuleLeftSupportedIn _
  obtain ⟨E, k, hk, hkd, hνk, hν', hP, hQ⟩ := TauCeti.exists_rowFiniteHomologous_homotopy_rel
    M.wellFounded M'.wellFounded (pathFromChain_isDGLeftModule B b H R) M.comparison_mem
    M'.comparison_mem M.linearCombination_comparison_m M'.linearCombination_comparison_m
    M.exists_differential_eq_and_linearCombination_add_eq
    M'.exists_differential_eq_and_linearCombination_add_eq hs ht (N₀ := N₀)
    (fun i x hx ↦ (hN₀ _).2 (isHomogeneous_cubicalChainModuleSupportedIn _ i ((hN₀ x).1 hx)))
    (fun x hx ↦ (hN₀ _).2 (hsZ x hx)) (fun y hy ↦ (hN₀ _).2 (htZ y hy))
    (fun u w hu hw hDu huw ↦
      let ⟨u', w', hu', hw', hDu', huw'⟩ := hsrel u w hu ((hN₀ w).1 hw) hDu huw
      ⟨u', w', hu', (hN₀ w').2 hw', hDu', huw'⟩)
    fun u w hu hw hDu huw ↦
      let ⟨u', w', hu', hw', hDu', huw'⟩ := htrel u w hu ((hN₀ w).1 hw) hDu huw
      ⟨u', w', hu', (hN₀ w').2 hw', hDu', huw'⟩
  exact ⟨E, k, hk, hkd, fun x hx ↦ ⟨(hνk x hx).1, (hN₀ _).1 (hνk x hx).2⟩, hν', hP, hQ⟩

/-- *Brown models extending models of a subspace are homologous under the inclusion.* Let {lean}`M`
and {lean}`M'` be Brown models at {lean}`b` on the generators $`P_0 \oplus P_1` and
$`Q_0 \oplus Q_1`, extending semi-free models of the chains on the Moore paths from {lean}`b` ending
in a subset {lean}`Z` of {lean}`B`, on the generators {lean}`P₀` and {lean}`Q₀`: along
{name}`Sum.inl` the rows of {lean}`M` and {lean}`M'` are the rows {lean}`m₀` and {lean}`m₀'`
relabelled and their comparisons are {lean}`g₀` and {lean}`g₀'`, these are chains on the paths
ending in {lean}`Z`, and every relative cycle $`(u, w)` of {lean}`g₀` or {lean}`g₀'` with $`w` a
chain on those paths is a relative boundary $`(D u', g_0(u') + d w')` with $`w'` a chain on those
paths. This is the shape of the models given by
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.Subcomplex")}`TauCeti.exists_brownModel_subcomplex`
for a subcomplex {lean}`Z` of a CW complex, with {lean}`P₀` the cells of {lean}`Z` and {lean}`P₁`
the other cells, so it applies to the models built from any two choices of paths to the cells, or
from two CW structures on the pair.

Then {lean}`M` and {lean}`M'` are homologous compatibly with the sub-models, as in
{name}`TauCeti.BrownModel.exists_rowFiniteHomologous_homotopy_rel` for the generators in the range
of {name}`Sum.inl`: the continuation cocycles in both directions and the homotopies joining their
composites to the identities carry the generators {forward_lean}`Sum.inl x` to vectors carried by
the range of {name}`Sum.inl`, and the homotopy $`k` joining the comparison of {lean}`M` to the
comparison of {lean}`M'` composed with $`\nu` sends them to chains on the paths ending in {lean}`Z`.
So for every DG right module the coefficient vectors carried by the range of {name}`Sum.inl` form a
subcomplex of each twisted complex
({name}`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_mem_supported`), and the
coefficient maps and coefficient homotopies making up the homotopy equivalence of the twisted
complexes ({name}`TauCeti.RowFiniteHomologous.homotopyEquiv`) carry these subcomplexes to each other
({name}`TauCeti.RowFiniteContinuationCocycle.coefficientMap_mem_supported`,
{name}`TauCeti.RowFiniteParametrizedCocycle.coefficientHomotopy_mem_supported`). -/
theorem exists_rowFiniteHomologous_homotopy_inl {P₀ P₁ Q₀ Q₁ : Type*} {indP : P₀ ⊕ P₁ → ℤ}
    {indQ : Q₀ ⊕ Q₁ → ℤ} (M : BrownModel B b H R (P₀ ⊕ P₁) indP)
    (M' : BrownModel B b H R (Q₀ ⊕ Q₁) indQ) {Z : Set B}
    {m₀ : P₀ → P₀ →₀ loopChainAlgebra B b R} {m₀' : Q₀ → Q₀ →₀ loopChainAlgebra B b R}
    {g₀ : P₀ → cubicalChainModule (MoorePathFrom B b) H R}
    {g₀' : Q₀ → cubicalChainModule (MoorePathFrom B b) H R}
    (hm : ∀ x, M.cocycle.m (.inl x) = mapDomain Sum.inl (m₀ x))
    (hm' : ∀ y, M'.cocycle.m (.inl y) = mapDomain Sum.inl (m₀' y))
    (hg : ∀ x, M.comparison (.inl x) = g₀ x) (hg' : ∀ y, M'.comparison (.inl y) = g₀' y)
    (hgZ : ∀ x, g₀ x ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z))
    (hgZ' : ∀ y, g₀' y ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z))
    (hgrel : ∀ u w,
      rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) m₀ u = 0 →
      linearCombination (loopChainAlgebra B b R) g₀ u =
        cubicalChainModuleDifferential (MoorePathFrom B b) H R w →
      w ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) →
      ∃ u' w', w' ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) ∧
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
          (d := cubicalChainDifferential (MooreLoopSpace B b) R) m₀ u' = u ∧
        linearCombination (loopChainAlgebra B b R) g₀ u' +
          cubicalChainModuleDifferential (MoorePathFrom B b) H R w' = w)
    (hgrel' : ∀ u w,
      rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
        (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
        (d := cubicalChainDifferential (MooreLoopSpace B b) R) m₀' u = 0 →
      linearCombination (loopChainAlgebra B b R) g₀' u =
        cubicalChainModuleDifferential (MoorePathFrom B b) H R w →
      w ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) →
      ∃ u' w', w' ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) ∧
        rowFiniteTwistedDifferential (R := R) (A := loopChainAlgebra B b R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
          (d := cubicalChainDifferential (MooreLoopSpace B b) R) m₀' u' = u ∧
        linearCombination (loopChainAlgebra B b R) g₀' u' +
          cubicalChainModuleDifferential (MoorePathFrom B b) H R w' = w) :
    ∃ (E : RowFiniteHomologous (loopChain_isDGAlgebra B b R) M.cocycle M'.cocycle)
      (k : P₀ ⊕ P₁ → cubicalChainModule (MoorePathFrom B b) H R),
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B b) H R (-indP x - 1)) ∧
      (∀ x, cubicalChainModuleDifferential (MoorePathFrom B b) H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B b R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R) k (M.cocycle.m x) =
        M.comparison x - linearCombination (loopChainAlgebra B b R) M'.comparison (E.ν.ν x)) ∧
      (∀ x, E.ν.ν (.inl x) ∈
          supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) (Set.range Sum.inl) ∧
        k (.inl x) ∈ cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z)) ∧
      (∀ y, E.ν'.ν (.inl y) ∈
        supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) (Set.range Sum.inl)) ∧
      (∀ x, E.homP.h (.inl x) ∈
        supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) (Set.range Sum.inl)) ∧
      ∀ y, E.homQ.h (.inl y) ∈
        supported (loopChainAlgebra B b R) (loopChainAlgebra B b R) (Set.range Sum.inl) := by
  classical
  -- Relabelling along `Sum.inl` intertwines the differentials of the sub-models with those of the
  -- models, so the relative boundaries of the sub-models are those of the models carried by the
  -- range of `Sum.inl`.
  have hrel := (forall_exists_rowFiniteTwistedDifferential_eq_iff_of_mapDomain (R := R)
    (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
    (d := cubicalChainDifferential (MooreLoopSpace B b) R)
    (dM := cubicalChainModuleDifferential (MoorePathFrom B b) H R) Sum.inl Sum.inl_injective
    (rowFiniteTwistedDifferential_mapDomain Sum.inl m₀ hm) hg
    (cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) :
      Set (cubicalChainModule (MoorePathFrom B b) H R))).1 hgrel
  have hrel' := (forall_exists_rowFiniteTwistedDifferential_eq_iff_of_mapDomain (R := R)
    (𝒜 := cubicalChainGrading (MooreLoopSpace B b) R)
    (d := cubicalChainDifferential (MooreLoopSpace B b) R)
    (dM := cubicalChainModuleDifferential (MoorePathFrom B b) H R) Sum.inl Sum.inl_injective
    (rowFiniteTwistedDifferential_mapDomain Sum.inl m₀' hm') hg'
    (cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' Z) :
      Set (cubicalChainModule (MoorePathFrom B b) H R))).1 hgrel'
  obtain ⟨E, k, hk, hkd, hνk, hν', hP, hQ⟩ := M.exists_rowFiniteHomologous_homotopy_rel M'
    (s := Set.range Sum.inl) (t := Set.range Sum.inl)
    (by
      rintro _ ⟨x, rfl⟩ y hy
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support (hm x ▸ hy))
      exact ⟨y, rfl⟩)
    (by
      rintro _ ⟨x, rfl⟩ y hy
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support (hm' x ▸ hy))
      exact ⟨y, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact hg x ▸ hgZ x) (by rintro _ ⟨y, rfl⟩; exact hg' y ▸ hgZ' y)
    (fun u w hu hw hDu huw ↦
      let ⟨u', w', hu', hw', hDu', huw'⟩ := hrel u w ((mem_supported _ u).1 hu) hDu huw hw
      ⟨u', w', (mem_supported _ u').2 hu', hw', hDu', huw'⟩)
    fun u w hu hw hDu huw ↦
      let ⟨u', w', hu', hw', hDu', huw'⟩ := hrel' u w ((mem_supported _ u).1 hu) hDu huw hw
      ⟨u', w', (mem_supported _ u').2 hu', hw', hDu', huw'⟩
  exact ⟨E, k, hk, hkd, fun x ↦ hνk _ ⟨x, rfl⟩, fun y ↦ hν' _ ⟨y, rfl⟩, fun x ↦ hP _ ⟨x, rfl⟩,
    fun y ↦ hQ _ ⟨y, rfl⟩⟩

/-- The *base chain* of a generator {lean}`x` of a Brown model: the push-forward to {lean}`B`, along
the end point map $`P_b B \to B`, of the image of {lean}`x` in the chains on the based path space.
-/
def baseChain (M : BrownModel B b H R P ind) (x : P) : cubicalChainModule B H R :=
  cubicalChainModuleLinearMap R (MoorePathFrom.endpoint B b) (M.comparison x)

theorem baseChain_def (M : BrownModel B b H R P ind) (x : P) :
    M.baseChain x = cubicalChainModuleLinearMap R (MoorePathFrom.endpoint B b) (M.comparison x) :=
  (rfl)

/-- The base chain of a generator of index $`n` has dimension $`n`. -/
theorem baseChain_mem_cubicalChainModuleGrading (M : BrownModel B b H R P ind) (x : P) :
    M.baseChain x ∈ cubicalChainModuleGrading B H R (-ind x) :=
  cubicalChainModuleLinearMap_mem _ (M.comparison_mem x)

/-- *The augmented rows of a Brown model are the boundary coefficients of its base chains*:
$`\partial e_x = \sum_y \varepsilon(m_{x,y}) e_y`, where $`e_x` is the base chain of {lean}`x` and
$`\varepsilon` the augmentation of the loop chains. -/
theorem cubicalChainModuleDifferential_baseChain (M : BrownModel B b H R P ind) (x : P) :
    cubicalChainModuleDifferential B H R (M.baseChain x) =
      (M.cocycle.m x).sum fun y a ↦ loopChainAugmentation B b R a • M.baseChain y := by
  rw [baseChain, cubicalChainModuleDifferential_linearMap, ← M.linearCombination_comparison_m,
    linearCombination_apply, map_finsuppSum]
  simp only [cubicalChainModuleLinearMap_endpoint_smul, baseChain]

end BrownModel

end TauCeti
