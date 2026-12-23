/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Functoriality
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifts of based maps between Brown models are detected by augmentations

Let $`M` and $`N` be Brown models at $`b \in B` and $`b' \in B'` ({name}`TauCeti.BrownModel`), with
comparisons $`g_M : K_{m_M} \to C_*(P_b B)` and $`g_N : K_{m_N} \to C_*(P_{b'} B')`, and
$`\varphi : B \to B'` a map with $`\varphi b = b'`. The direct maps of homology with DG coefficients
and their identification with maps of total spaces
({name}`TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom`) are stated for
a continuation cocycle $`\nu` from $`C_*(\Omega\varphi) \circ m_M` to $`m_N` together with a
homotopy $`k`, of degree $`-1` and given on the generators, from $`g_N \circ \nu` to the
push-forward $`\varphi_* g_M`. This file shows that such a homotopy exists as soon as $`\nu`
preserves the augmentations of the generators of index zero,
$`\varepsilon(g_M(x)) = \varepsilon(g_N(\nu x))`
({forward}`TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`), and that the condition is
necessary when no generator has index $`-1`
({forward}`TauCeti.BrownModel.exists_homotopy_iff_augmentation_eq`). So a continuation cocycle lifts
$`\varphi` as soon as its degree-zero part does. Direct maps along such cocycles are functorial in
homology: they do not depend on the cocycle, the identity goes to the identity, and composites go to
composites ({forward}`TauCeti.BrownModel.homologyMap_directMap_eq_of_augmentation_eq`,
{forward}`TauCeti.BrownModel.homologyMap_directMap_id_of_augmentation_eq`,
{forward}`TauCeti.BrownModel.homologyMap_directMap_comp_of_augmentation_eq`). They also correspond
to the maps of total spaces under Brown's theorem
({forward (full := TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq)}`BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq`,
in the namespace TauCeti).

The reason is that the based path space is contractible: its augmentation
{name}`TauCeti.pathFromChainAugmentationHom` is a quasi-isomorphism of left modules over the loop
chains onto the ground ring $`R`, on which the loop chains act through their augmentation. Since
$`K_{m_M}` is semi-free, two chain maps out of it into $`C_*(P_{b'} B')` are homotopic as soon as
their composites with this quasi-isomorphism are
({name}`TauCeti.RowFiniteTwistingCocycle.exists_homotopy_of_homotopy_comp`). The two composites land
in $`R`, concentrated in degree zero with zero differential, so they are homotopic exactly when they
are equal, and they can only differ on the generators of index zero.

For the Barraud–Cornea cocycles of two Morse functions with their evaluated Latour cells
({name (scope := "TauCeti.Geometry.Manifold.Morse.DG.Fibration")}`TauCeti.IsAdaptedPseudoGradient.morseBrownModel`),
the generators are the critical points. When the Latour cell of each minimum carries a chain of
augmentation one, the condition at a minimum $`x` reads $`\sum_y \varepsilon(\nu_{x,y}) = 1`, the
sum over the minima $`y`: the degree-zero part of $`\nu`, the classical continuation map in degree
zero, preserves the augmentation. This is the form in which the part of Theorem 7.2.1 of Barraud,
Damian, Humilière and Oancea concerning direct maps needs no homotopy as input.

## Main results

* {forward}`TauCeti.BrownModel.exists_homotopy_of_augmentation_eq`: a continuation cocycle
  preserving the augmentations of the generators of index zero lifts $`\varphi_* g_M` along $`g_N`
  up to homotopy.
* {forward}`TauCeti.BrownModel.exists_homotopy_iff_augmentation_eq`: when no generator has index
  $`-1`, this condition is also necessary.
* {forward}`TauCeti.BrownModel.homologyMap_directMap_eq_of_augmentation_eq`,
  {forward}`TauCeti.BrownModel.homologyMap_directMap_id_of_augmentation_eq`,
  {forward}`TauCeti.BrownModel.homologyMap_directMap_comp_of_augmentation_eq`: under this condition,
  direct maps in homology are independent of the cocycle and functorial.
* {forward}`TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq`:
  under this condition, the direct map of a commutative square is the map of total spaces under the
  isomorphisms of Brown's theorem.

## References

* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (Theorem 7.2.1).
-/

public section

noncomputable section

open Finsupp CategoryTheory HomologicalComplex

namespace TauCeti

namespace BrownModel

section Lift

universe u uM

variable {B B' : Type u} [TopologicalSpace B] [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*}
  {R : Type u} [CommRing R] {P Q : Type*} {ind : P → ℤ} {indQ : Q → ℤ} {φ : C(B, B')}
  {hb : φ b = b'}

/-- The image $`g_N(\nu x)` of a generator under a continuation cocycle followed by the comparison
of {lean}`N` has the degree of the generator. -/
private theorem linearCombination_comparison_ν_mem (N : BrownModel B' b' H R Q indQ)
    {m : RowFiniteTwistingCocycle (R := R) (A := loopChainAlgebra B' b' R)
      (cubicalChainGrading (MooreLoopSpace B' b') R)
      (cubicalChainDifferential (MooreLoopSpace B' b') R) P ind}
    (ν : RowFiniteContinuationCocycle m N.cocycle) (x : P) :
    linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x) ∈
      cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x) :=
  linearCombination_mem_of_mem_rowFiniteTotalGrading N.comparison_mem
    (ν.ν_mem_rowFiniteTotalGrading x)

/-- *A continuation cocycle preserving augmentations lifts the based map.* Let {lean}`M` and
{lean}`N` be Brown models at {lean}`b` and {lean}`b'`, $`\varphi : B \to B'` a map with
{lean}`φ b = b'`, and {lean}`ν` a continuation cocycle from $`C_*(\Omega\varphi) \circ m_M` to
$`m_N`. Suppose that on every generator $`x` of index zero, the comparison $`g_M(x)` of {lean}`M`
and the image $`g_N(\nu x)` of $`x` under {lean}`ν` and the comparison of {lean}`N` have the same
augmentation. Then {lean}`ν` lifts the push-forward $`\varphi_* g_M` along $`g_N` up to homotopy:
there is a family $`k` of chains on the Moore paths from {lean}`b'`, of degree $`-1` and given on
the generators, with
$`\partial k_x + \sum_y (-1)^{|m_{x,y}|} \varphi_*(m_{x,y}) \cdot k_y = \varphi_* g_M(x) - g_N(\nu x)`.
These are the hypotheses of
{name}`TauCeti.BrownModel.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom` and of the
functoriality of direct maps. -/
theorem exists_homotopy_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x))) :
    ∃ k : P → cubicalChainModule (MoorePathFrom B' b') H R,
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
            ((M.cocycle.map (loopChainMap R φ hb)).m x) =
        cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
          linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x) := by
  -- The left action of the loop chains on `{}_ε R` respects degrees; the instance has to be
  -- supplied, since the grading of the loop chains is stated with the direct-sum module structure.
  have := DGAlgHom.bimoduleGradedSMulLeft (loopChainAugmentation B' b' R)
  -- The two maps out of `K_{C_*(Ωφ) ∘ m_M}` agree after the augmentation, on every generator.
  have hεg (x : P) : pathFromChainAugmentationHom B' b' H R
      (cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x)) =
      pathFromChainAugmentationHom B' b' H R
        (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) := by
    refine (Bimodule.of _).symm.injective ?_
    rw [bimoduleOf_symm_pathFromChainAugmentationHom, bimoduleOf_symm_pathFromChainAugmentationHom,
      cubicalChainModuleAugmentation_linearMap]
    by_cases hx : ind x = 0
    · exact hε x hx
    · have hx' : -ind x ≠ 0 := neg_ne_zero.2 hx
      rw [cubicalChainModuleAugmentation_eq_zero_of_mem hx'
          (linearCombination_comparison_ν_mem N ν x),
        ← cubicalChainModuleAugmentation_linearMap (G' := H) (MoorePathFrom.map φ hb),
        cubicalChainModuleAugmentation_eq_zero_of_mem hx'
          (cubicalChainModuleLinearMap_mem _ (M.comparison_mem x))]
  -- So they are homotopic, since the semi-free `K_{C_*(Ωφ) ∘ m_M}` lifts homotopies along the
  -- quasi-isomorphism `ε`, here through the zero homotopy.
  refine (M.cocycle.map (loopChainMap R φ hb)).exists_homotopy_of_homotopy_comp
    (Subrelation.wf (fun h ↦ M.cocycle.support_map_m_subset _ _ h) M.wellFounded)
    (pathFromChain_isDGLeftModule B' b' H R)
    (loopChainAugmentation B' b' R).isDGBimodule.toIsDGLeftModule
    (φ := pathFromChainAugmentationHom B' b' H R)
    (LinearMap.isHomogeneous_def.2 fun _ _ hc ↦ by
      simpa using pathFromChainAugmentationHom_mem hc)
    exists_differential_eq_and_pathFromChainAugmentationHom_add_eq
    (linearCombination_comparison_ν_mem N ν)
    (fun x ↦ cubicalChainModuleLinearMap_mem _ (M.comparison_mem x))
    (fun x ↦ ?_) (M.linearCombination_map_m φ hb) (k := 0) (fun _ ↦ zero_mem _) fun x ↦ ?_
  · -- `g_N ∘ ν` is a chain map, by the continuation equation of `ν`.
    rw [← linearCombination_linearCombination, ← ν.continuation x,
      N.linearCombination_differential]
  · simp [rowFiniteSignedMap_apply, hεg x]

/-- *A lift of a based map preserves augmentations.* Let {lean}`M` and {lean}`N` be Brown models at
{lean}`b` and {lean}`b'`, where no generator of {lean}`M` has index $`-1`, as when the indices are
nonnegative, for the cells of a CW complex or the critical points of a Morse function, and
$`\varphi : B \to B'` a map with {lean}`φ b = b'`. A continuation cocycle {lean}`ν` from
$`C_*(\Omega\varphi) \circ m_M` to $`m_N` lifts the push-forward $`\varphi_* g_M` along $`g_N` up to
a homotopy $`k`, of degree $`-1` and given on the generators, exactly when it preserves the
augmentations of the generators of index zero: $`\varepsilon(g_M(x)) = \varepsilon(g_N(\nu x))`
whenever $`x` has index zero. -/
theorem exists_homotopy_iff_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (hind : ∀ x, ind x ≠ -1)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle) :
    (∃ k : P → cubicalChainModule (MoorePathFrom B' b') H R,
      (∀ x, k x ∈ cubicalChainModuleGrading (MoorePathFrom B' b') H R (-ind x - 1)) ∧
      ∀ x, cubicalChainModuleDifferential (MoorePathFrom B' b') H R (k x) +
          rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
            (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k
            ((M.cocycle.map (loopChainMap R φ hb)).m x) =
        cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (M.comparison x) -
          linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) ↔
      ∀ x, ind x = 0 →
        cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
          cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
            (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)) := by
  refine ⟨fun ⟨k, hk_mem, hk⟩ x _ ↦ ?_, M.exists_homotopy_of_augmentation_eq N ν⟩
  -- Apply the augmentation to the homotopy equation at `x`: the boundary `∂ k_x` has augmentation
  -- zero, and so has every `k_y`, whose degree `-ind y - 1` is not zero.
  have hk0 (y : P) : cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (k y) = 0 :=
    cubicalChainModuleAugmentation_eq_zero_of_mem (by have := hind y; omega) (hk_mem y)
  have hsigned (f : P →₀ loopChainAlgebra B' b' R) :
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
        (rowFiniteSignedMap (R := R) (A := loopChainAlgebra B' b' R)
          (𝒜 := cubicalChainGrading (MooreLoopSpace B' b') R) k f) = 0 := by
    rw [rowFiniteSignedMap_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [cubicalChainModuleAugmentation_smul, hk0, mul_zero]
  have h := congrArg (cubicalChainModuleAugmentation (MoorePathFrom B' b') H R) (hk x)
  simp only [map_add, map_sub, cubicalChainModuleAugmentation_differential, hsigned, add_zero,
    cubicalChainModuleAugmentation_linearMap] at h
  exact sub_eq_zero.1 h.symm

end Lift

section Functoriality

variable {B B' B'' : Type u} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {b : B} {b' : B'} {b'' : B''} {H : Type*} {R : Type u} [CommRing R] {P Q S : Type u}
  {ind : P → ℤ} {indQ : Q → ℤ} {indS : S → ℤ}

/-- *Direct maps preserving augmentations agree in homology.* Let {lean}`M` and {lean}`N` be Brown
models at {lean}`b` and {lean}`b'`, and $`\varphi : B \to B'` a map with {lean}`φ b = b'`. Two
continuation cocycles {lean}`ν₀` and {lean}`ν₁` from $`C_*(\Omega\varphi) \circ m_M` to $`m_N` which
preserve the augmentations of the generators of index zero have the same direct map
$`\varphi_* : H(B; \varphi^* \mathcal{F}) \to H(B'; \mathcal{F})` in every degree, for every DG
local system {lean}`𝓕` on $`(B', b')`.
-/
theorem homologyMap_directMap_eq_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) {φ : C(B, B')} {hb : φ b = b'}
    (ν₀ ν₁ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (hε₀ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₀.ν x)))
    (hε₁ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν₁.ν x)))
    (𝓕 : DGLocalSystem.{uM} B' b' R) (n : ℤ) :
    homologyMap (ν₀.directMap 𝓕) n = homologyMap (ν₁.directMap 𝓕) n := by
  obtain ⟨k₀, hk₀_mem, hk₀⟩ := M.exists_homotopy_of_augmentation_eq N ν₀ hε₀
  obtain ⟨k₁, hk₁_mem, hk₁⟩ := M.exists_homotopy_of_augmentation_eq N ν₁ hε₁
  exact M.homologyMap_directMap_eq N ν₀ ν₁ hk₀_mem hk₀ hk₁_mem hk₁ 𝓕 n

/-- *A direct map of the identity preserving augmentations is the identity in homology.* For a Brown
model {lean}`M` at {lean}`b` and a continuation cocycle {lean}`ν` from the image of $`m_M` along the
identity to $`m_M` which preserves the augmentations of the generators of index zero, the direct map
along {lean}`ν`, read on {lean}`𝓕` through {name}`TauCeti.DGLocalSystem.pullbackId`, is the identity
in every degree. -/
theorem homologyMap_directMap_id_of_augmentation_eq (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B b) H R
          (linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x)))
    (𝓕 : DGLocalSystem.{uM} B b R) (n : ℤ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackId R).inv.app 𝓕)) n ≫ homologyMap (ν.directMap 𝓕) n = 𝟙 _ := by
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq M ν hε
  exact M.homologyMap_directMap_id ν hk_mem hk 𝓕 n

/-- *A lift of the identity preserving augmentations is joined to the identity cocycle.* For a Brown
model {lean}`M` at {lean}`b` and a continuation cocycle {lean}`ν` from the image of $`m_M` along the
identity to $`m_M` which preserves the augmentations of the generators of index zero, there is a
parametrized cocycle from {lean}`ν` to a continuation cocycle with the rows of the identity
continuation cocycle of $`m_M`. Unlike the equality of direct maps in homology, a parametrized
cocycle can be transposed, which gives the identity law of the dual constructions on cochains. -/
theorem exists_rowFiniteParametrizedCocycle_refl_of_augmentation_eq (M : BrownModel B b H R P ind)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B b) H R
          (linearCombination (loopChainAlgebra B b R) M.comparison (ν.ν x))) :
    ∃ ν' : RowFiniteContinuationCocycle
        (M.cocycle.map (loopChainMap R (.id B) (ContinuousMap.id_apply b))) M.cocycle,
      ν'.ν = (RowFiniteContinuationCocycle.refl M.cocycle (loopChain_isDGAlgebra B b R)).ν ∧
        Nonempty (RowFiniteParametrizedCocycle ν ν') := by
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq M ν hε
  -- The direct-map clause of the lift is not used; its universe of coefficients is fixed to `0`.
  obtain ⟨ν', k', hk'_mem, hk', hν', -⟩ :=
    exists_rowFiniteContinuationCocycle_map_homotopy_id.{_, 0} M
  exact ⟨ν', hν', M.nonempty_rowFiniteParametrizedCocycle_of_map_homotopy M ν ν' hk_mem hk hk'_mem
    hk'⟩

/-- *Direct maps preserving augmentations compose in homology.* For Brown models {lean}`M`,
{lean}`N`, {lean}`O` at {lean}`b`, {lean}`b'`, {lean}`b''`, maps $`\varphi : B \to B'` and
$`\psi : B' \to B''` with {lean}`φ b = b'` and {lean}`ψ b' = b''`, and continuation cocycles
{lean}`νφ`, {lean}`νψ` and {lean}`ν` along {lean}`φ`, {lean}`ψ` and $`\psi \circ \varphi` which
preserve the augmentations of the generators of index zero, the direct map $`(\psi \circ \varphi)_*`
along {lean}`ν`, read on $`\varphi^* \psi^* \mathcal{F}` through
{name}`TauCeti.DGLocalSystem.pullbackComp`, is $`\psi_* \circ \varphi_*` in every degree. -/
theorem homologyMap_directMap_comp_of_augmentation_eq (M : BrownModel B b H R P ind)
    (N : BrownModel B' b' H R Q indQ) (O : BrownModel B'' b'' H R S indS) {φ : C(B, B')}
    {hb : φ b = b'} {ψ : C(B', B'')} {hb' : ψ b' = b''}
    (νφ : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (νψ : RowFiniteContinuationCocycle (N.cocycle.map (loopChainMap R ψ hb')) O.cocycle)
    (ν : RowFiniteContinuationCocycle
      (M.cocycle.map (loopChainMap R (ψ.comp φ) (by rw [ContinuousMap.comp_apply, hb, hb'])))
      O.cocycle)
    (hεφ : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (νφ.ν x)))
    (hεψ : ∀ y, indQ y = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B' b') H R (N.comparison y) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (νψ.ν y)))
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B'' b'') H R
          (linearCombination (loopChainAlgebra B'' b'' R) O.comparison (ν.ν x)))
    (𝓕 : DGLocalSystem.{uM} B'' b'' R) (n : ℤ) :
    homologyMap (M.cocycle.coefficientCochainComplexMap _ _
        ((DGLocalSystem.pullbackComp R ψ φ hb' hb).inv.app 𝓕)) n ≫
          homologyMap (ν.directMap 𝓕) n =
      homologyMap (νφ.directMap ((DGLocalSystem.pullback R ψ hb').obj 𝓕)) n ≫
        homologyMap (νψ.directMap 𝓕) n := by
  obtain ⟨kφ, hkφ_mem, hkφ⟩ := M.exists_homotopy_of_augmentation_eq N νφ hεφ
  obtain ⟨kψ, hkψ_mem, hkψ⟩ := N.exists_homotopy_of_augmentation_eq O νψ hεψ
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq O ν hε
  exact M.homologyMap_directMap_comp N O νφ hkφ_mem hkφ νψ hkψ_mem hkψ ν hk_mem hk 𝓕 n

end Functoriality

section TotalSpace

variable {E E' B B' : Type} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]
  [TopologicalSpace B'] {b : B} {b' : B'} {H : Type*} {R : Type} [CommRing R] {P Q : Type}
  {ind : P → ℤ} {indQ : Q → ℤ} {φ : C(B, B')} {hb : φ b = b'} {p : C(E, B)} {p' : C(E', B')}

/-- *Direct maps preserving augmentations correspond to maps of total spaces.* Let {lean}`M` and
{lean}`N` be Brown models at {lean}`b` and {lean}`b'`, and $`p' \circ h = \varphi \circ p` a
commutative square with {lean}`φ b = b'` whose fibration comparisons to the chains on the total
spaces are quasi-isomorphisms, for instance over CW bases
({name}`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap`). For a continuation cocycle
{lean}`ν` from $`C_*(\Omega\varphi) \circ m_M` to $`m_N` preserving the augmentations of the
generators of index zero, the direct map of the square, from the homology of {lean}`B` with
coefficients in $`C_*(F'_p)` to the homology of {lean}`B'` with coefficients in $`C_*(F'_{p'})`, is
the map $`h_* : H_n(E) \to H_n(E')` under the isomorphisms of Brown's theorem
{name}`TauCeti.BrownModel.fibrationHomologyIso`. -/
@[reassoc]
theorem homologyMap_fibrationDirectMap_fibrationHomologyIso_hom_of_augmentation_eq
    (M : BrownModel B b H R P ind) (N : BrownModel B' b' H R Q indQ)
    (ν : RowFiniteContinuationCocycle (M.cocycle.map (loopChainMap R φ hb)) N.cocycle)
    (hε : ∀ x, ind x = 0 →
      cubicalChainModuleAugmentation (MoorePathFrom B b) H R (M.comparison x) =
        cubicalChainModuleAugmentation (MoorePathFrom B' b') H R
          (linearCombination (loopChainAlgebra B' b' R) N.comparison (ν.ν x)))
    (h : C(E, E')) (hsq : p'.comp h = φ.comp p)
    [QuasiIso (M.projFibrationComparisonCochainMap p)]
    [QuasiIso (N.projFibrationComparisonCochainMap p')] (n : ℕ) :
    homologyMap (ν.fibrationDirectMap h hsq) (-n) ≫ (N.fibrationHomologyIso p' n).hom =
      (M.fibrationHomologyIso p n).hom ≫
        homologyMap ((normalizedCubicalChainComplex R).map (TopCat.ofHom h)) n := by
  obtain ⟨k, hk_mem, hk⟩ := M.exists_homotopy_of_augmentation_eq N ν hε
  exact M.homologyMap_fibrationDirectMap_fibrationHomologyIso_hom N ν hk_mem hk h hsq n

end TotalSpace

end BrownModel

end TauCeti
