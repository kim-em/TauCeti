/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Iterate
public import TauCeti.LowDimTopology.Heegaard.ConnectedSum.Minus
public import TauCeti.LowDimTopology.Heegaard.Flavor.GradedLongExactSequence
public import TauCeti.LowDimTopology.Heegaard.Flavor.Summand
import TauCeti.InformationTheory.Coding.Binary.Subword
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded hat homology of $`\#^k (S^1 \times S^2)` is an exterior algebra

The $`k`-fold connected sum of the genus-one diagram of $`S^3` with the genus-one diagram of
$`S^1 \times S^2` ({name}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere` applied to the
lens space diagram
{forward_lean (ns := TauCeti.HeegaardRegionSystem.IsMaslovGrading)}`lensSpace 1 1 0`) is a diagram
of $`\#^k (S^1 \times S^2)`. Its generators are the choices of one of the two new intersection
points $`p = 0` or $`q = 1` on each of the $`k` new $`\alpha`-curves, so they are indexed by the
subsets $`s` of {forward_lean}`Fin k`, the curves on which $`q` is chosen
({forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereLensSpaceGenerator`,
{forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereLensSpaceGenerator_bijective`).
For every Maslov grading the generator of $`s` lies $`\#s` degrees below the top generator of
$`\emptyset`
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.apply_iterateSumCircleTimesSphereLensSpaceGenerator)}`IsMaslovGrading.apply_iterateSumCircleTimesSphereLensSpaceGenerator`).

* *The exterior algebra.* The hat differential of the diagram vanishes
  ({name}`TauCeti.HeegaardRegionSystem.hatDifferential_iterateSumCircleTimesSphere_lensSpace`), so
  $`\widehat{HF}(\#^k (S^1 \times S^2))` is the chain module on the generators, and sending the
  class of the generator of $`s = \{i_1 < \cdots < i_n\}` to $`e_{i_1} \land \cdots \land e_{i_n}`
  identifies it with the exterior algebra $`\Lambda^* \mathbb{F}_2^k`
  ({forward}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv`,
  {forward}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_mk`).
* *Its grading.* Under this identification, for every Maslov grading $`gr`, the classes of degree
  $`gr(\emptyset) - i` are exactly the elements of $`\Lambda^i \mathbb{F}_2^k`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff)}`IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff`),
  so that piece of $`\widehat{HF}` has dimension {forward_lean}`Nat.choose k i`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.finrank_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace)}`IsMaslovGrading.finrank_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace`).
  For gradings normalized so that the generator of $`S^3` has degree $`0` and the one-handle maps
  have degree $`1 / 2`, the top generator has degree $`k / 2`
  ({name (scope := "TauCeti.LowDimTopology.Heegaard.ConnectedSum.OneHandle")}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_lensSpace_grading_eq`
  at $`\varepsilon = 0`), so $`\Lambda^i \mathbb{F}_2^k` sits in degree $`k / 2 - i`. That this
  normalization is the absolute grading of Ozsváth and Szabó, and the identification of
  $`\mathbb{F}_2^k` with $`H^1(\#^k (S^1 \times S^2); \mathbb{F}_2)`, are not formalized here.
* *The bottom of the tower.* The minus differential vanishes as well, so the image of $`HF^\infty`
  in $`HF^+` is all of $`HF^+`, and its least degree is that of the class $`U^{-1} x` of the bottom
  generator $`x`, that of {name}`Finset.univ`: $`gr(\emptyset) - k + 2`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_iterateSumCircleTimesSphere_lensSpace)}`IsMaslovGrading.towerBottom_iterateSumCircleTimesSphere_lensSpace`).
  Under the one-handle normalization of
  {name (scope := "TauCeti.LowDimTopology.Heegaard.ConnectedSum.OneHandle")}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_lensSpace_grading_eq`,
  and in the conventions of Ozsváth and Szabó, which lower the degrees of $`HF^+` here by two (see
  {module}`TauCeti.LowDimTopology.Heegaard.Flavor.Tower`), this least degree is $`-k / 2`.

The identification is one of graded vector spaces. The exterior algebra structure of
$`\widehat{HF}(\#^k (S^1 \times S^2))` as a module over
$`\Lambda^* (H_1(\#^k (S^1 \times S^2)) / \operatorname{Tors})`, through the action of $`H_1`, is
not constructed here. As elsewhere in the Heegaard Floer modules of this library, the differentials
count domains rather than holomorphic disks.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphereLensSpaceGenerator`: the
  generator of the diagram of $`\#^k (S^1 \times S^2)` choosing $`q` on the curves of a subset of
  {forward_lean}`Fin k`.
* {forward}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv`: the
  identification $`\widehat{HF}(\#^k (S^1 \times S^2)) \simeq \Lambda^* \mathbb{F}_2^k`, read off on
  chains by
  {forward}`TauCeti.HeegaardRegionSystem.hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_apply`.

## Main results

* {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff)}`IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff`:
  the identification carries the classes of degree $`gr(\emptyset) - i` onto
  $`\Lambda^i \mathbb{F}_2^k`.
* {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.finrank_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace)}`IsMaslovGrading.finrank_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace`:
  the piece of degree $`gr(\emptyset) - i` of $`\widehat{HF}(\#^k (S^1 \times S^2))` has dimension
  {forward_lean}`Nat.choose k i`.
* {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_iterateSumCircleTimesSphere_lensSpace)}`IsMaslovGrading.towerBottom_iterateSumCircleTimesSphere_lensSpace`:
  the bottom of the tower of $`\#^k (S^1 \times S^2)` is $`gr(\emptyset) - k + 2`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed three-manifolds:
  properties and applications*, Ann. of Math. *159* (2004),
  [arXiv:math/0105202](https://arxiv.org/abs/math/0105202) (the Floer homology of $`S^1 \times S^2`
  and of connected sums).
* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §3 and §4 (the absolute grading of
  $`HF^+(\#^k (S^1 \times S^2))` and the tower in $`HF^+`).
-/

public section

open Module

namespace TauCeti

namespace HeegaardRegionSystem

/-! ### The generators of $`\#^k (S^1 \times S^2)` -/

section Generator

/-- The generator of the {lean}`k`-fold connected sum of the genus-one diagram of $`S^3` with
$`S^1 \times S^2`, a diagram of $`\#^k (S^1 \times S^2)`, choosing the new intersection point
$`q = 1` on the new $`\alpha`-curves indexed by {lean}`s` and $`p = 0` on the others. -/
noncomputable def iterateSumCircleTimesSphereLensSpaceGenerator (k : ℕ) (s : Finset (Fin k)) :
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator :=
  (lensSpace 1 1 0).iterateSumCircleTimesSphereGenerator 0 (lensSpaceGenerator 1 1 0 0) k
    fun i => if i ∈ s then 1 else 0

/-- The generator of {lean}`s` is the generator $`(x_0, \varepsilon)` of the connected sum, for the
generator $`x_0` of $`S^3` and the indicator function $`\varepsilon` of {lean}`s`. -/
theorem iterateSumCircleTimesSphereLensSpaceGenerator_def (k : ℕ) (s : Finset (Fin k)) :
    iterateSumCircleTimesSphereLensSpaceGenerator k s =
      (lensSpace 1 1 0).iterateSumCircleTimesSphereGenerator 0 (lensSpaceGenerator 1 1 0 0) k
        fun i => if i ∈ s then 1 else 0 :=
  (rfl)

/-- The generators of $`\#^k (S^1 \times S^2)`, indexed by the subsets of {lean}`Fin k`: a subset is
sent to its indicator function ({name}`TauCeti.binaryWordEquivFinset`), paired with the unique
generator of $`S^3`. -/
noncomputable def iterateSumCircleTimesSphereLensSpaceGeneratorEquiv (k : ℕ) :
    Finset (Fin k) ≃ ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator :=
  binaryWordEquivFinset.symm.trans <|
    (Equiv.uniqueProd (Fin k → ZMod 2) (ZMod 1)).symm.trans <|
      ((Equiv.ofBijective _ lensSpaceGenerator_bijective).prodCongr (Equiv.refl _)).trans <|
        (lensSpace 1 1 0).iterateSumCircleTimesSphereGeneratorEquiv 0 k

/-- The equivalence sends {lean}`s` to the generator of {lean}`s`. -/
@[simp]
theorem iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_apply (k : ℕ) (s : Finset (Fin k)) :
    iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k s =
      iterateSumCircleTimesSphereLensSpaceGenerator k s := by
  refine ((lensSpace 1 1 0).iterateSumCircleTimesSphereGeneratorEquiv_apply 0 k
    (lensSpaceGenerator 1 1 0 default, binaryWordEquivFinset.symm s)).trans ?_
  rw [iterateSumCircleTimesSphereLensSpaceGenerator_def, Subsingleton.elim default 0]
  congr
  funext i
  exact binaryWordEquivFinset_symm_apply s i

/-- The inverse equivalence reads off the subset of a generator. -/
@[simp]
theorem iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_symm_apply (k : ℕ)
    (s : Finset (Fin k)) :
    (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).symm
      (iterateSumCircleTimesSphereLensSpaceGenerator k s) = s := by
  rw [← iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_apply, Equiv.symm_apply_apply]

/-- *The generators of $`\#^k (S^1 \times S^2)` are indexed by the subsets of {lean}`Fin k`.* -/
theorem iterateSumCircleTimesSphereLensSpaceGenerator_bijective (k : ℕ) :
    Function.Bijective (iterateSumCircleTimesSphereLensSpaceGenerator k) :=
  funext (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_apply k) ▸
    (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).bijective

/-- *The Maslov gradings of $`\#^k (S^1 \times S^2)`.* For every Maslov grading, the generator of
{lean}`s` lies $`\#s` degrees below the top generator, that of $`\emptyset`. -/
theorem IsMaslovGrading.apply_iterateSumCircleTimesSphereLensSpaceGenerator {k : ℕ}
    {gr : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator → ℚ}
    (h : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 k) gr)
    (s : Finset (Fin k)) :
    gr (iterateSumCircleTimesSphereLensSpaceGenerator k s) =
      gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - s.card := by
  classical
  have hε := (isMaslovGrading_iterateSumCircleTimesSphere_lensSpace_iff k).mp h
    (lensSpaceGenerator 1 1 0 0) fun i => if i ∈ s then 1 else 0
  have h₀ : (fun i : Fin k => if i ∈ (∅ : Finset (Fin k)) then (1 : Fin 2) else 0) = 0 := by
    funext i
    simp
  rw [iterateSumCircleTimesSphereLensSpaceGenerator_def,
    iterateSumCircleTimesSphereLensSpaceGenerator_def, h₀, hε]
  congr 1
  simp [apply_ite]

end Generator

/-! ### The hat homology -/

section Hat

variable {k : ℕ}
  {hd : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
      (iterateSumCircleTimesSphereEuler 1 0 k) ∘ₗ
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
      (iterateSumCircleTimesSphereEuler 1 0 k) = 0}

variable (k hd) in
/-- *$`\widehat{HF}(\#^k (S^1 \times S^2))` as the exterior algebra $`\Lambda^* \mathbb{F}_2^k`*, as
a vector space. The hat differential of the diagram of $`\#^k (S^1 \times S^2)` vanishes, so its hat
homology is its chain module, and the class of the generator choosing $`q` on the curves of
$`s = \{i_1 < \cdots < i_n\}` corresponds to $`e_{i_1} \land \cdots \land e_{i_n}`. The degrees of
$`\widehat{HF}` correspond to the exterior degrees by
{forward}`IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff`.
-/
noncomputable def hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv :
    ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
        (iterateSumCircleTimesSphereEuler 1 0 k) hd ≃ₗ[ZMod 2]
      ExteriorAlgebra (ZMod 2) (Fin k → ZMod 2) :=
  (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
      (iterateSumCircleTimesSphereEuler 1 0 k)).homologyEquivOfEqZero hd
      (hatDifferential_iterateSumCircleTimesSphere_lensSpace k) ≪≫ₗ
    Finsupp.domLCongr (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).symm ≪≫ₗ
    (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr.symm

/-- The identification reads a class as the chain it is, since the hat differential vanishes,
and sends the generator of $`s` to the exterior basis vector $`e_s`. -/
theorem hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_apply
    (y : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
      (iterateSumCircleTimesSphereEuler 1 0 k) hd) :
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd y =
      (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr.symm
        (Finsupp.domLCongr (R := ZMod 2) (iterateSumCircleTimesSphereLensSpaceGeneratorEquiv k).symm
          ((((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
            (iterateSumCircleTimesSphereEuler 1 0 k)).homologyEquivOfEqZero hd
            (hatDifferential_iterateSumCircleTimesSphere_lensSpace k) y)) :=
  (rfl)

/-- The coordinate of the image of a class at {lean}`s`, in the exterior basis, is the coefficient
of the generator of {lean}`s` in the chain that the class is. -/
theorem repr_hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv
    (y : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
      (iterateSumCircleTimesSphereEuler 1 0 k) hd) (s : Finset (Fin k)) :
    (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr
        (hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd y) s =
      (((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatDifferential
        (iterateSumCircleTimesSphereEuler 1 0 k)).homologyEquivOfEqZero hd
        (hatDifferential_iterateSumCircleTimesSphere_lensSpace k) y
        (iterateSumCircleTimesSphereLensSpaceGenerator k s) := by
  simp only [hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    iterateSumCircleTimesSphereLensSpaceGeneratorEquiv_apply]

/-- The class of the generator choosing $`q` on the curves of $`s = \{i_1 < \cdots < i_n\}`
corresponds to the vector $`e_{i_1} \land \cdots \land e_{i_n}` of the exterior basis. -/
@[simp]
theorem hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv_mk (s : Finset (Fin k)) :
    hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd
        (Submodule.Quotient.mk
          ⟨Finsupp.single (iterateSumCircleTimesSphereLensSpaceGenerator k s) 1, by simp⟩) =
      (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra s := by
  refine (Pi.basisFun (ZMod 2) (Fin k)).ExteriorAlgebra.repr.injective (Finsupp.ext fun t => ?_)
  rw [repr_hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv,
    LinearMap.homologyEquivOfEqZero_mk, Basis.repr_self]
  simp [Finsupp.single_apply, (iterateSumCircleTimesSphereLensSpaceGenerator_bijective k).1.eq_iff]

variable {gr : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator → ℚ}

/-- *The grading of $`\widehat{HF}(\#^k (S^1 \times S^2))` is the exterior degree.* For every Maslov
grading {lean}`gr`, a class of $`\widehat{HF}(\#^k (S^1 \times S^2))` has degree
$`gr(\emptyset) - i`, {lean}`i` degrees below the top generator, exactly when its image in
$`\Lambda^* \mathbb{F}_2^k` lies in $`\Lambda^i \mathbb{F}_2^k`. -/
theorem IsMaslovGrading.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff
    (h : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 k) gr) (i : ℕ)
    {y : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).hatHomology
      (iterateSumCircleTimesSphereEuler 1 0 k) hd} :
    y ∈ (h.hatHomologyGrading hd).piece
        (gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - i) ↔
      hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd y ∈
        ⋀[ZMod 2]^i (Fin k → ZMod 2) := by
  rw [(Pi.basisFun (ZMod 2) (Fin k)).mem_exteriorPower_iff_exteriorAlgebra_repr,
    hatHomologyGrading_def, ← InternalGrading.homologyEquivOfEqZero_mem_piece_iff _ _ _
      (hatDifferential_iterateSumCircleTimesSphere_lensSpace k),
    InternalGrading.mem_finsupp_piece_iff,
    (iterateSumCircleTimesSphereLensSpaceGenerator_bijective k).2.forall]
  refine forall_congr' fun s => ?_
  rw [repr_hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv,
    h.apply_iterateSumCircleTimesSphereLensSpaceGenerator s, sub_right_inj, Nat.cast_inj]

/-- *The graded dimensions of $`\widehat{HF}(\#^k (S^1 \times S^2))`.* For every Maslov grading
{lean}`gr`, the classes of degree $`gr(\emptyset) - i`, {lean}`i` degrees below the top generator,
form a space of dimension {lean}`k.choose i`, that of $`\Lambda^i \mathbb{F}_2^k`. -/
theorem IsMaslovGrading.finrank_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace
    (h : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 k) gr) (i : ℕ) :
    finrank (ZMod 2) ((h.hatHomologyGrading hd).piece
      (gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - i)) = k.choose i := by
  have hmap : ((h.hatHomologyGrading hd).piece
      (gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - i)).map
        (hatHomologyIterateSumCircleTimesSphereLensSpaceEquiv k hd : _ →ₗ[ZMod 2] _) =
      ⋀[ZMod 2]^i (Fin k → ZMod 2) := by
    ext x
    rw [Submodule.mem_map_equiv,
      h.mem_hatHomologyGrading_piece_iterateSumCircleTimesSphere_lensSpace_iff,
      LinearEquiv.apply_symm_apply]
  rw [(LinearEquiv.ofSubmodules _ _ _ hmap).finrank_eq, exteriorPower.finrank_eq,
    Module.finrank_fin_fun]

end Hat

/-! ### The tower -/

/-- *The bottom of the tower of $`\#^k (S^1 \times S^2)`.* For every Maslov grading {lean}`gr`, the
least degree of the image of $`HF^\infty` in $`HF^+` is $`gr(\emptyset) - k + 2`: the minus
differential vanishes, and the bottom generator, that of {name}`Finset.univ`, lies {lean}`k` degrees
below the top one. With the top generator in degree $`k / 2`, as under the one-handle normalization
of
{name (scope := "TauCeti.LowDimTopology.Heegaard.ConnectedSum.OneHandle")}`TauCeti.HeegaardRegionSystem.iterateSumCircleTimesSphere_lensSpace_grading_eq`,
this is $`2 - k / 2`, which is $`-k / 2` in the conventions of Ozsváth and Szabó. -/
theorem IsMaslovGrading.towerBottom_iterateSumCircleTimesSphere_lensSpace {k : ℕ}
    {gr : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator → ℚ}
    (h : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).IsMaslovGrading
      (iterateSumCircleTimesSphereEuler 1 0 k) gr)
    {hd : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).minusDifferential
        (iterateSumCircleTimesSphereEuler 1 0 k) ∘ₗ
      ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).minusDifferential
        (iterateSumCircleTimesSphereEuler 1 0 k) = 0} :
    h.towerBottom hd = gr (iterateSumCircleTimesSphereLensSpaceGenerator k ∅) - k + 2 := by
  have hx₀ (x : ((lensSpace 1 1 0).iterateSumCircleTimesSphere 0 k).Generator) :
      gr (iterateSumCircleTimesSphereLensSpaceGenerator k Finset.univ) ≤ gr x := by
    obtain ⟨s, rfl⟩ := (iterateSumCircleTimesSphereLensSpaceGenerator_bijective k).2 x
    rw [h.apply_iterateSumCircleTimesSphereLensSpaceGenerator Finset.univ,
      h.apply_iterateSumCircleTimesSphereLensSpaceGenerator s, sub_le_sub_iff_left, Nat.cast_le]
    exact s.card_le_univ
  rw [h.towerBottom_eq_of_minusDifferential_eq_zero
      (minusDifferential_iterateSumCircleTimesSphere_lensSpace 1 1 0 0 k) hx₀,
    h.apply_iterateSumCircleTimesSphereLensSpaceGenerator Finset.univ, Finset.card_univ,
    Fintype.card_fin]

end HeegaardRegionSystem

end TauCeti
