/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Flavor.Homology
public import TauCeti.LowDimTopology.Heegaard.Grading

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.Module.GradedModule.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded flavor homologies and the bottom of the tower in $`HF^+`

Let $`H` be a Heegaard diagram, given by its region incidence data
{name}`TauCeti.HeegaardRegionSystem`, whose combinatorial minus differential squares to zero, and
let $`\operatorname{gr}` be a Maslov grading of its generators
({name}`TauCeti.HeegaardRegionSystem.IsMaslovGrading`). The chain groups of $`CF^-`, $`CF^\infty`
and $`CF^+` are graded by $`\operatorname{gr}`, with $`U^k x` in degree
$`\operatorname{gr}(x) - 2k`, and their differentials have degree $`-1`
({module}`TauCeti.LowDimTopology.Heegaard.Grading`). This file grades their homologies and locates
the bottom of the image of $`HF^\infty` in $`HF^+`.

* *Graded homologies.* $`HF^-`, $`HF^\infty` and $`HF^+` are graded by $`\mathbb{Q}`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.minusHomologyGrading)}`IsMaslovGrading.minusHomologyGrading`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.infinityHomologyGrading)}`IsMaslovGrading.infinityHomologyGrading`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.plusHomologyGrading)}`IsMaslovGrading.plusHomologyGrading`):
  a class has degree $`q` when it is the class of a cycle of degree $`q`. In each of them $`U`
  lowers the degree by two, and the maps $`HF^- \to HF^\infty \to HF^+` have degree $`0`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_minusToInfinity)}`IsMaslovGrading.isHomogeneous_minusToInfinity`,
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_infinityToPlus)}`IsMaslovGrading.isHomogeneous_infinityToPlus`).
* *$`HF^+` is bounded below.* A nonzero chain of $`CF^+ = CF^\infty / CF^-` involves some $`U^k x`
  with $`k < 0`, of degree $`gr(x) - 2 k \ge gr(x) + 2`. So the degree of a nonzero homogeneous
  class of $`HF^+` is $`\operatorname{gr}(x) + 2(k + 1)` for some generator $`x` and some
  $`k : \mathbb{N}`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece)}`IsMaslovGrading.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece`).
  Dually, $`HF^-` is bounded above: a nonzero homogeneous class of $`HF^-` has degree
  $`\operatorname{gr}(x) - 2k`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_eq_sub_two_mul_of_mem_minusHomologyGrading_piece)}`IsMaslovGrading.exists_eq_sub_two_mul_of_mem_minusHomologyGrading_piece`).
* *The bottom of the tower.* The degrees of the nonzero homogeneous classes in the image of
  $`HF^\infty \to HF^+` form the set
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees)}`IsMaslovGrading.towerDegrees`.
  It is nonempty exactly when the image is nonzero
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees_nonempty_iff)}`IsMaslovGrading.towerDegrees_nonempty_iff`),
  that is when $`HF^-` has positive rank over $`(\mathbb{Z}/2\mathbb{Z})[U]`
  ({name}`TauCeti.HeegaardRegionSystem.range_infinityToPlus_eq_bot_iff`). Since these degrees lie in
  finitely many progressions $`gr(x) + 2 \mathbb{N}` bounded below, a nonempty set of them has a
  least element
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_isLeast_towerDegrees)}`IsMaslovGrading.exists_isLeast_towerDegrees`);
  this least degree is
  {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom)}`IsMaslovGrading.towerBottom`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isLeast_towerBottom)}`IsMaslovGrading.isLeast_towerBottom`).
  As the image is $`U`-divisible, the degrees continue upwards in steps of two from there
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.add_two_mem_towerDegrees)}`IsMaslovGrading.add_two_mem_towerDegrees`):
  if $`U \cdot w = y` with $`y` of degree $`q`, then $`U` times the component of $`w` of degree
  $`q + 2` is $`y`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.X_smul_decompose_add_two)}`IsMaslovGrading.X_smul_decompose_add_two`).
* *Dependence on the grading.* A Maslov grading is determined only up to a constant on each class of
  generators joined by domains. Shifting it by $`c` shifts the grading of $`HF^+`, and with it the
  bottom of the tower, by $`c`
  ({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_add_const)}`IsMaslovGrading.towerBottom_add_const`).
  Fixing the bottom is therefore the normalization of an absolute grading, not a consequence of the
  relative one.
* *Zero differential.* When the minus differential vanishes, $`HF^+` is all of $`CF^+` and lies in
  the image of $`HF^\infty`, so the bottom is $`gr(x_0) + 2` for a generator $`x_0` of least
  grading. This is derived from the bottom of the tower of each $`\varepsilon`-class, in
  {module -checked}`TauCeti.LowDimTopology.Heegaard.Flavor.Summand`, and applies to the genus-one
  diagrams of the lens spaces $`L(p, q)`, and in particular to the diagram of $`S^3 = L(1, 1)` with
  its single generator, in {module -checked}`TauCeti.LowDimTopology.Heegaard.LensSpace.Tower`.

## Conventions

Our $`CF^-` is spanned by the chains $`U^k x` with $`k \ge 0`, so $`CF^+` is spanned by the classes
of the $`U^k x` with $`k < 0`, the lowest for each $`x` being $`U^{-1} x`, of degree
$`\operatorname{gr}(x) + 2`. Ozsváth and Szabó take the quotient of $`CF^\infty` by the chains with
$`k > 0` instead, in which $`x` itself has degree $`\operatorname{gr}(x)`. Multiplication by $`U` is
a chain isomorphism of $`CF^\infty` carrying our $`CF^-` onto theirs, so it identifies our $`HF^+`
with theirs, lowering every degree by two. Hence the least degree of the tower in their convention
is
{forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom)}`IsMaslovGrading.towerBottom`
minus $`2`; this identification is
{module -checked}`TauCeti.LowDimTopology.Heegaard.Flavor.PlusConvention`. For the diagram of $`S^3`
with its generator in degree $`0`, the normalization of $`\widehat{HF}(S^3)`, this least degree is
$`0`.

The correction term $`d(Y, s)` of a rational homology sphere is the least degree of the image of
$`HF^\infty(Y, s)` in $`HF^+(Y, s)` for the absolute grading. Here the image of $`HF^\infty` in
$`HF^+` is taken over all the generators at once, so for a diagram with several
$`\varepsilon`-classes
({name (scope := "TauCeti.LowDimTopology.Heegaard.Summand")}`TauCeti.HeegaardRegionSystem.EpsilonClass`)
{forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom)}`IsMaslovGrading.towerBottom`
is the least of the bottoms over these classes; the tower of one class and its bottom are in
{module -checked}`TauCeti.LowDimTopology.Heegaard.Flavor.Summand`. The grading $`\operatorname{gr}`
is an arbitrary Maslov grading, so the normalization of the absolute grading is not part of this
file. As in {module}`TauCeti.LowDimTopology.Heegaard.Flavor.Homology`, the complexes count domains,
and $`\partial^- \circ \partial^- = 0` is a hypothesis.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.minusHomologyGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.infinityHomologyGrading`,
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.plusHomologyGrading`: the gradings of
  $`HF^-`, $`HF^\infty` and $`HF^+`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees`: the degrees of the nonzero
  homogeneous classes in the image of $`HF^\infty` in $`HF^+`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom`: the least of these degrees.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_minusToInfinity` and
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_infinityToPlus`: the maps
  $`HF^- \to HF^\infty \to HF^+` have degree $`0`.
* {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece)}`IsMaslovGrading.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece`:
  the degrees of the nonzero homogeneous classes of $`HF^+`.
* {forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.exists_eq_sub_two_mul_of_mem_minusHomologyGrading_piece)}`IsMaslovGrading.exists_eq_sub_two_mul_of_mem_minusHomologyGrading_piece`:
  the degrees of the nonzero homogeneous classes of $`HF^-`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerDegrees_nonempty_iff`: the tower
  degrees are nonempty exactly when the image of $`HF^\infty` in $`HF^+` is nonzero.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isLeast_towerBottom`: the bottom of the
  tower is the least tower degree.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_eq_of_towerDegrees_eq`: the
  bottom of the tower depends only on the tower degrees.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.add_two_mem_towerDegrees`: the tower
  degrees go up in steps of two.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom_add_const`: shifting the
  grading by $`c` shifts the bottom of the tower by $`c`.

## References

* P. Ozsváth and Z. Szabó, *Absolutely graded Floer homologies and intersection forms for
  four-manifolds with boundary*, Adv. Math. *173* (2003),
  [arXiv:math/0110170](https://arxiv.org/abs/math/0110170), §4, Definition 4.1 (the correction
  term as the least grading of the image of $`HF^\infty` in $`HF^+`).
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complexes $`CF^\infty`,
  $`CF^-`, $`CF^+` and the notation $`[x, i]`).
-/

public section

open Polynomial LaurentPolynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}
  {gr : H.Generator → ℚ} {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

namespace IsMaslovGrading

section HomologyGrading

/-- The minus differential has degree $`-1` for the grading
{name}`TauCeti.HeegaardRegionSystem.minusGrading` of $`CF^-`. -/
theorem isHomogeneous_minusDifferential_minusGrading (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.minusDifferential χ) (H.minusGrading (ZMod 2) gr).piece
      (H.minusGrading (ZMod 2) gr).piece (-1) := by
  rw [minusGrading_piece]
  exact h.isHomogeneous_minusDifferential

/-- The infinity differential, as a map over {lean}`(ZMod 2)[X]`, has degree $`-1` for the grading
{name}`TauCeti.HeegaardRegionSystem.infinityGrading` of $`CF^\infty`. -/
theorem isHomogeneous_infinityDifferential_infinityGrading (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X])
      (H.infinityGrading (ZMod 2) gr).piece (H.infinityGrading (ZMod 2) gr).piece (-1) := by
  rw [infinityGrading_piece]
  exact h.isHomogeneous_infinityDifferential.restrictScalars _

variable (hd) in
/-- The *grading of $`HF^-`* by a Maslov grading {lean}`gr`: its piece of degree $`q` consists of
the classes of cycles of $`CF^-` of degree $`q`, in which $`U^k x` has degree
$`\operatorname{gr}(x) - 2k`. -/
noncomputable def minusHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading (ZMod 2) (H.minusHomology χ hd) ℚ :=
  (H.minusGrading (ZMod 2) gr).homology h.isHomogeneous_minusDifferential_minusGrading hd

variable (hd) in
/-- The *grading of $`HF^\infty`* by a Maslov grading {lean}`gr`: its piece of degree $`q` consists
of the classes of cycles of $`CF^\infty` of degree $`q`, in which $`U^k x` has degree
$`\operatorname{gr}(x) - 2k` for every integer $`k`. -/
noncomputable def infinityHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading (ZMod 2) (H.infinityHomology χ hd) ℚ :=
  (H.infinityGrading (ZMod 2) gr).homology h.isHomogeneous_infinityDifferential_infinityGrading
    (restrictScalars_infinityDifferential_comp_self_eq_zero hd)

variable (hd) in
/-- The *grading of $`HF^+`* by a Maslov grading {lean}`gr`: its piece of degree $`q` consists of
the classes of cycles of $`CF^+ = CF^\infty / CF^-` of degree $`q`, in which the class of $`U^k x`,
$`k < 0`, has degree $`\operatorname{gr}(x) - 2k`. -/
noncomputable def plusHomologyGrading (h : H.IsMaslovGrading χ gr) :
    InternalGrading (ZMod 2) (H.plusHomology χ hd) ℚ :=
  (H.plusGrading (ZMod 2) gr).homology h.isHomogeneous_plusDifferential
    (plusDifferential_comp_self_eq_zero hd)

/-- The grading of $`HF^-` is the grading of the homology of $`CF^-` with its grading by {lean}`gr`.
-/
theorem minusHomologyGrading_def (h : H.IsMaslovGrading χ gr) :
    h.minusHomologyGrading hd =
      (H.minusGrading (ZMod 2) gr).homology h.isHomogeneous_minusDifferential_minusGrading hd :=
  (rfl)

/-- The grading of $`HF^\infty` is the grading of the homology of $`CF^\infty` with its grading by
{lean}`gr`.
-/
theorem infinityHomologyGrading_def (h : H.IsMaslovGrading χ gr) :
    h.infinityHomologyGrading hd =
      (H.infinityGrading (ZMod 2) gr).homology h.isHomogeneous_infinityDifferential_infinityGrading
        (restrictScalars_infinityDifferential_comp_self_eq_zero hd) :=
  (rfl)

/-- The grading of $`HF^+` is the grading of the homology of $`CF^+` with its grading by {lean}`gr`.
-/
theorem plusHomologyGrading_def (h : H.IsMaslovGrading χ gr) :
    h.plusHomologyGrading hd =
      (H.plusGrading (ZMod 2) gr).homology h.isHomogeneous_plusDifferential
        (plusDifferential_comp_self_eq_zero hd) :=
  (rfl)

/-- A class of $`HF^-` has degree {lean}`q` exactly when it is the class of a cycle of degree
{lean}`q`. -/
theorem mem_minusHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.minusHomology χ hd} :
    y ∈ (h.minusHomologyGrading hd).piece q ↔
      ∃ c : LinearMap.ker (H.minusDifferential χ),
        (c : H.Generator →₀ (ZMod 2)[X]) ∈ H.minusGradedPiece (ZMod 2) gr q ∧
          (H.minusDifferential χ).homologyπ hd c = y := by
  rw [minusHomologyGrading, InternalGrading.mem_homology_piece_iff, minusGrading_piece]

/-- A class of $`HF^\infty` has degree {lean}`q` exactly when it is the class of a cycle of degree
{lean}`q`. -/
theorem mem_infinityHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.infinityHomology χ hd} :
    y ∈ (h.infinityHomologyGrading hd).piece q ↔
      ∃ c : LinearMap.ker ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X]),
        (c : H.Generator →₀ (ZMod 2)[T;T⁻¹]) ∈ H.infinityGradedPiece (ZMod 2) gr q ∧
          ((H.infinityDifferential χ).restrictScalars (ZMod 2)[X]).homologyπ
            (restrictScalars_infinityDifferential_comp_self_eq_zero hd) c = y := by
  rw [infinityHomologyGrading, InternalGrading.mem_homology_piece_iff, infinityGrading_piece]

/-- A class of $`HF^+` has degree {lean}`q` exactly when it is the class of a cycle of degree
{lean}`q`. -/
theorem mem_plusHomologyGrading_piece_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.plusHomology χ hd} :
    y ∈ (h.plusHomologyGrading hd).piece q ↔
      ∃ c : LinearMap.ker (H.plusDifferential χ),
        (c : (H.Generator →₀ (ZMod 2)[T;T⁻¹]) ⧸ H.minusLattice (ZMod 2)) ∈
            (H.plusGrading (ZMod 2) gr).piece q ∧
          (H.plusDifferential χ).homologyπ (plusDifferential_comp_self_eq_zero hd) c = y := by
  rw [plusHomologyGrading, InternalGrading.mem_homology_piece_iff]

/-- *$`U` lowers the degree of $`HF^-` by two.* -/
theorem X_smul_mem_minusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.minusHomology χ hd} (hy : y ∈ (h.minusHomologyGrading hd).piece q) :
    (X : (ZMod 2)[X]) • y ∈ (h.minusHomologyGrading hd).piece (q - 2) :=
  X_smul_mem_minusGrading_homology_piece _ _ hy

/-- *$`U` lowers the degree of $`HF^\infty` by two.* -/
theorem X_smul_mem_infinityHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.infinityHomology χ hd} (hy : y ∈ (h.infinityHomologyGrading hd).piece q) :
    (X : (ZMod 2)[X]) • y ∈ (h.infinityHomologyGrading hd).piece (q - 2) :=
  X_smul_mem_infinityGrading_homology_piece _ _ hy

/-- *$`U` lowers the degree of $`HF^+` by two.* -/
theorem X_smul_mem_plusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.plusHomology χ hd} (hy : y ∈ (h.plusHomologyGrading hd).piece q) :
    (X : (ZMod 2)[X]) • y ∈ (h.plusHomologyGrading hd).piece (q - 2) :=
  X_smul_mem_plusGrading_homology_piece _ _ hy

/-- *$`U^k` lowers the degree of $`HF^-` by $`2k`.* -/
theorem X_pow_smul_mem_minusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.minusHomology χ hd} (hy : y ∈ (h.minusHomologyGrading hd).piece q) (k : ℕ) :
    (X : (ZMod 2)[X]) ^ k • y ∈ (h.minusHomologyGrading hd).piece (q - 2 * k) := by
  simpa only [nsmul_eq_mul, mul_comm] using
    InternalGrading.X_pow_smul_mem_piece (fun _ _ => h.X_smul_mem_minusHomologyGrading_piece) k hy

/-- *$`U^k` lowers the degree of $`HF^+` by $`2k`.* -/
theorem X_pow_smul_mem_plusHomologyGrading_piece (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {y : H.plusHomology χ hd} (hy : y ∈ (h.plusHomologyGrading hd).piece q) (k : ℕ) :
    (X : (ZMod 2)[X]) ^ k • y ∈ (h.plusHomologyGrading hd).piece (q - 2 * k) := by
  simpa only [nsmul_eq_mul, mul_comm] using
    InternalGrading.X_pow_smul_mem_piece (fun _ _ => h.X_smul_mem_plusHomologyGrading_piece) k hy

/-- The grading of $`HF^-` is the grading {name}`TauCeti.InternalGrading.homology` of the homology
of the minus differential, in the form consumed by the generic degree computations outside this
module.
-/
theorem minusHomologyGrading_eq_homology (h : H.IsMaslovGrading χ gr) :
    h.minusHomologyGrading hd =
      (H.minusGrading (ZMod 2) gr).homology h.isHomogeneous_minusDifferential_minusGrading hd :=
  (rfl)

/-- The grading of $`HF^+` is the grading {name}`TauCeti.InternalGrading.homology` of the homology
of the plus differential, in the form consumed by the generic degree computations outside this
module.
-/
theorem plusHomologyGrading_eq_homology (h : H.IsMaslovGrading χ gr) :
    h.plusHomologyGrading hd = (H.plusGrading (ZMod 2) gr).homology
      h.isHomogeneous_plusDifferential (plusDifferential_comp_self_eq_zero hd) :=
  (rfl)

/-- *The map $`HF^- \to HF^\infty` has degree $`0`*: the inclusion $`CF^- \to CF^\infty` preserves
degrees. -/
theorem isHomogeneous_minusToInfinity (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.minusToInfinity hd) (h.minusHomologyGrading hd).piece
      (h.infinityHomologyGrading hd).piece 0 := by
  rw [← homologyMap_mapRange_eq_minusToInfinity]
  exact InternalGrading.isHomogeneous_homologyMap _ _ _ _ _ _ _
    isHomogeneous_mapRange_toLaurent_minusGrading

/-- *The map $`HF^\infty \to HF^+` has degree $`0`*: the quotient map $`CF^\infty \to CF^+`
preserves degrees. -/
theorem isHomogeneous_infinityToPlus (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.infinityToPlus hd) (h.infinityHomologyGrading hd).piece
      (h.plusHomologyGrading hd).piece 0 := by
  rw [← homologyMap_mkQ_eq_infinityToPlus]
  exact InternalGrading.isHomogeneous_homologyMap _ _ _ _ _ _ _
    isHomogeneous_mkQ_plusGrading

/-- *Shifting the grading by {lean}`c` shifts the grading of $`HF^+` by {lean}`c`*: the grading of
$`HF^+` for $`\operatorname{gr} + c` is the shift by $`-c` of the one for {lean}`gr`, whose
degree-$`q` piece is the degree-$`(q - c)` piece. -/
theorem plusHomologyGrading_add_const (h : H.IsMaslovGrading χ gr) (c : ℚ) :
    (h.add_const c).plusHomologyGrading hd = (h.plusHomologyGrading hd).shift (-c) := by
  refine InternalGrading.ext fun q => Submodule.ext fun y => ?_
  rw [InternalGrading.shift_piece, ← sub_eq_add_neg]
  simp only [mem_plusHomologyGrading_piece_iff, mem_plusGrading_piece_iff,
    infinityGradedPiece_add_const]

end HomologyGrading

section Tower

/-- *The degrees of $`HF^+` are bounded below.* A nonzero class of $`HF^+` of degree {lean}`q` has
$`q = \operatorname{gr}(x) + 2(k + 1)` for a generator $`x` and some $`k : \mathbb{N}`: it is the
class of a chain of $`CF^\infty` of degree {lean}`q` outside $`CF^-`, which therefore has a nonzero
term $`U^j x` with $`j < 0`, of degree $`\operatorname{gr}(x) - 2j`. -/
theorem exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece (h : H.IsMaslovGrading χ gr)
    {q : ℚ} {y : H.plusHomology χ hd} (hy : y ∈ (h.plusHomologyGrading hd).piece q)
    (hy0 : y ≠ 0) : ∃ (x : H.Generator) (k : ℕ), q = gr x + 2 * (k + 1) := by
  obtain ⟨c, hc, rfl⟩ := h.mem_plusHomologyGrading_piece_iff.mp hy
  obtain ⟨c', hc', hcc'⟩ := mem_plusGrading_piece_iff.mp hc
  -- The chain `c'` does not lie in `CF⁻`, since its class `c` is not zero.
  have hc'0 : c' ∉ H.minusLattice (ZMod 2) := fun hm => hy0 <| by
    rw [show c = 0 from Subtype.ext (hcc' ▸ (Submodule.Quotient.mk_eq_zero _).mpr hm), map_zero]
  obtain ⟨x, -, k, hk⟩ := exists_eq_add_two_mul_of_notMem_minusLattice hc' hc'0
  exact ⟨x, k, hk⟩

/-- *The degrees of $`HF^-` are bounded above.* A nonzero class of $`HF^-` of degree {lean}`q` has
$`q = \operatorname{gr}(x) - 2k` for a generator $`x` and some $`k : \mathbb{N}`: it is the class of
a nonzero cycle of $`CF^-` of degree {lean}`q`, which has a nonzero term $`U^k x`, of degree
$`\operatorname{gr}(x) - 2k`. -/
theorem exists_eq_sub_two_mul_of_mem_minusHomologyGrading_piece (h : H.IsMaslovGrading χ gr)
    {q : ℚ} {a : H.minusHomology χ hd} (ha : a ∈ (h.minusHomologyGrading hd).piece q)
    (ha0 : a ≠ 0) : ∃ (x : H.Generator) (k : ℕ), q = gr x - 2 * k := by
  obtain ⟨z, hz, rfl⟩ := h.mem_minusHomologyGrading_piece_iff.mp ha
  have hz0 : (z : H.Generator →₀ (ZMod 2)[X]) ≠ 0 := fun h0 => ha0 <| by
    rw [show z = 0 from Subtype.ext h0, map_zero]
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hz0
  obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.1 (mt Polynomial.support_eq_empty.1 hx)
  exact ⟨x, k, (mem_minusGradedPiece_iff.mp hz x k (Polynomial.mem_support_iff.1 hk)).symm⟩

variable (hd) in
/-- The *degrees of the tower* in $`HF^+`: the degrees $`q` of the nonzero homogeneous classes of
$`HF^+` which lie in the image of $`HF^\infty \to HF^+`. -/
def towerDegrees (h : H.IsMaslovGrading χ gr) : Set ℚ :=
  {q | ∃ y ∈ (h.plusHomologyGrading hd).piece q,
    y ∈ LinearMap.range (H.infinityToPlus hd) ∧ y ≠ 0}

/-- A degree {lean}`q` is a tower degree exactly when some nonzero class of $`HF^+` of degree
{lean}`q` lies in the image of $`HF^\infty`. -/
theorem mem_towerDegrees_iff (h : H.IsMaslovGrading χ gr) {q : ℚ} :
    q ∈ h.towerDegrees hd ↔ ∃ y ∈ (h.plusHomologyGrading hd).piece q,
      y ∈ LinearMap.range (H.infinityToPlus hd) ∧ y ≠ 0 :=
  Iff.rfl

/-- The tower degrees are nonempty exactly when the image of $`HF^\infty` in $`HF^+` is nonzero: the
image is a homogeneous submodule, so a nonzero element of it has a nonzero homogeneous component in
it.
-/
theorem towerDegrees_nonempty_iff (h : H.IsMaslovGrading χ gr) :
    (h.towerDegrees hd).Nonempty ↔ LinearMap.range (H.infinityToPlus hd) ≠ ⊥ := by
  refine ⟨fun ⟨_, _, _, hy, hy0⟩ hbot => hy0 ((Submodule.mem_bot _).mp (hbot ▸ hy)), fun hne => ?_⟩
  have hsub : ¬((LinearMap.range (H.infinityToPlus hd) : Set (H.plusHomology χ hd)) ⊆
      (⊥ : Submodule (ZMod 2)[X] (H.plusHomology χ hd))) :=
    fun hs => hne (eq_bot_iff.mpr hs)
  obtain ⟨q, y, hyq, hy, hy0⟩ :=
    h.isHomogeneous_infinityToPlus.isHomogeneous_range.exists_mem_notMem_of_not_subset hsub
  exact ⟨q, y, hyq, hy, by simpa using hy0⟩

/-- The tower degrees lie in finitely many progressions $`gr(x) + 2 \mathbb{N}` bounded below, so
only finitely many of them lie below any given bound. -/
theorem finite_towerDegrees_inter_Iic (h : H.IsMaslovGrading χ gr) (b : ℚ) :
    (h.towerDegrees hd ∩ Set.Iic b).Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun x : H.Generator =>
    (Set.finite_Iic ⌈(b - gr x) / 2⌉₊).image fun k : ℕ => gr x + 2 * (k + 1)) ?_
  rintro q ⟨⟨y, hy, -, hy0⟩, hqb⟩
  obtain ⟨x, k, rfl⟩ := h.exists_eq_add_two_mul_of_mem_plusHomologyGrading_piece hy hy0
  have hqb : gr x + 2 * (k + 1) ≤ b := Set.mem_Iic.mp hqb
  have hk : (k : ℚ) ≤ ⌈(b - gr x) / 2⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
  exact Set.mem_iUnion.mpr ⟨x, k, Set.mem_Iic.mpr (by exact_mod_cast hk), rfl⟩

/-- *A nonempty set of tower degrees has a least element*, as only finitely many tower degrees
lie below any one of them. -/
theorem exists_isLeast_of_subset_towerDegrees (h : H.IsMaslovGrading χ gr) {s : Set ℚ}
    (hs : s ⊆ h.towerDegrees hd) (hne : s.Nonempty) : ∃ q, IsLeast s q := by
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨q, ⟨hq, hqq₀⟩, hmin⟩ := Set.exists_min_image _ id
    ((h.finite_towerDegrees_inter_Iic q₀).subset (Set.inter_subset_inter_left _ hs))
    ⟨q₀, hq₀, Set.mem_Iic.mpr le_rfl⟩
  refine ⟨q, hq, fun p hp => ?_⟩
  rcases le_total p q₀ with hpq₀ | hq₀p
  · exact hmin p ⟨hp, hpq₀⟩
  · exact (Set.mem_Iic.mp hqq₀).trans hq₀p

/-- The tower degrees have a least element when there are any. -/
theorem exists_isLeast_towerDegrees (h : H.IsMaslovGrading χ gr)
    (hne : (h.towerDegrees hd).Nonempty) : ∃ q, IsLeast (h.towerDegrees hd) q :=
  h.exists_isLeast_of_subset_towerDegrees subset_rfl hne

variable (hd) in
/-- The *bottom of the tower* in $`HF^+`: the least degree of a nonzero homogeneous class in the
image of $`HF^\infty \to HF^+` ({forward}`isLeast_towerBottom`). When this image is zero there is no
such class, and the value is $`0`.

In the conventions of Ozsváth and Szabó, whose $`CF^+` contains $`x` in degree
$`\operatorname{gr}(x)`, the least degree of the tower is
{name (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.towerBottom)}`towerBottom` minus $`2`.
Their correction term $`d(Y, s)` of a rational homology sphere is that least degree for the absolute
grading, on the generators of the spin^c structure $`s`. The restriction to $`s` is
{name (scope := "TauCeti.LowDimTopology.Heegaard.Flavor.Summand")}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.epsilonTowerBottom`;
the absolute normalization of {lean}`gr` is not part of either definition. -/
noncomputable def towerBottom (h : H.IsMaslovGrading χ gr) : ℚ :=
  open Classical in
  if hne : (h.towerDegrees hd).Nonempty then (h.exists_isLeast_towerDegrees hne).choose else 0

/-- *The bottom of the tower is the least tower degree*, when the image of $`HF^\infty` in $`HF^+`
is nonzero. -/
theorem isLeast_towerBottom (h : H.IsMaslovGrading χ gr) (hne : (h.towerDegrees hd).Nonempty) :
    IsLeast (h.towerDegrees hd) (h.towerBottom hd) := by
  rw [towerBottom, dite_eq_left hne]
  exact (h.exists_isLeast_towerDegrees hne).choose_spec

/-- The bottom of the tower is at most every tower degree. -/
theorem towerBottom_le (h : H.IsMaslovGrading χ gr) {q : ℚ} (hq : q ∈ h.towerDegrees hd) :
    h.towerBottom hd ≤ q :=
  (h.isLeast_towerBottom ⟨q, hq⟩).2 hq

/-- The bottom of the tower is the least tower degree, whenever there is one. -/
theorem towerBottom_eq_of_isLeast (h : H.IsMaslovGrading χ gr) {q : ℚ}
    (hq : IsLeast (h.towerDegrees hd) q) : h.towerBottom hd = q :=
  (h.isLeast_towerBottom ⟨q, hq.1⟩).unique hq

/-- If the image of $`HF^\infty` in $`HF^+` is zero, the bottom of the tower is $`0` by convention.
-/
theorem towerBottom_eq_zero_of_range_eq_bot (h : H.IsMaslovGrading χ gr)
    (h0 : LinearMap.range (H.infinityToPlus hd) = ⊥) : h.towerBottom hd = 0 := by
  rw [towerBottom, dite_eq_right (by rw [h.towerDegrees_nonempty_iff, not_not]; exact h0)]

/-- *The bottom of the tower depends only on the tower degrees*: two Maslov gradings, possibly
of different diagrams, with the same tower degrees have the same bottom of the tower. -/
theorem towerBottom_eq_of_towerDegrees_eq {n' : ℕ} {Point' Region' Basepoint' : Type*}
    {H' : HeegaardRegionSystem n' Point' Region' Basepoint'} [Fintype Point'] [DecidableEq Region']
    [Fintype Region'] [Fintype Basepoint'] {χ' : Region' → ℤ} {gr' : H'.Generator → ℚ}
    {hd' : H'.minusDifferential χ' ∘ₗ H'.minusDifferential χ' = 0} (h : H.IsMaslovGrading χ gr)
    (h' : H'.IsMaslovGrading χ' gr') (e : h.towerDegrees hd = h'.towerDegrees hd') :
    h.towerBottom hd = h'.towerBottom hd' := by
  by_cases hne : (h.towerDegrees hd).Nonempty
  · exact (h'.towerBottom_eq_of_isLeast (e ▸ h.isLeast_towerBottom hne)).symm
  · rw [towerBottom, towerBottom, dite_eq_right hne, dite_eq_right (e ▸ hne)]

/-- *Dividing a homogeneous class by $`U` in a fixed degree.* If $`U \cdot w = y` for a class
{lean}`y` of $`HF^+` of degree {lean}`q`, then $`U` times the component of {lean}`w` of degree
$`q + 2` is already {lean}`y`. -/
theorem X_smul_decompose_add_two (h : H.IsMaslovGrading χ gr) {q : ℚ} {y w : H.plusHomology χ hd}
    (hy : y ∈ (h.plusHomologyGrading hd).piece q) (hw : (X : (ZMod 2)[X]) • w = y) :
    (X : (ZMod 2)[X]) •
      (DirectSum.decompose (h.plusHomologyGrading hd).piece w (q + 2) : H.plusHomology χ hd) =
      y := by
  -- Multiplication by `U` is homogeneous of degree `-2` as a `ZMod 2`-linear map.
  let U : H.plusHomology χ hd →ₗ[ZMod 2] H.plusHomology χ hd :=
    DistribSMul.toLinearMap (ZMod 2) _ (X : (ZMod 2)[X])
  have hU : LinearMap.IsHomogeneous U (h.plusHomologyGrading hd).piece
      (h.plusHomologyGrading hd).piece (-2) :=
    LinearMap.isHomogeneous_def.2 fun _ _ hy => by
      simpa [U, sub_eq_add_neg] using h.X_smul_mem_plusHomologyGrading_piece hy
  have := hU.map_decompose (q + 2) w
  simp only [U, DistribSMul.toLinearMap_apply, hw] at this
  rw [this, add_neg_cancel_right, DirectSum.decompose_of_mem_same _ hy]

/-- *The tower degrees go up in steps of two.* A nonzero class $`y` of degree {lean}`q` in the image
of $`HF^\infty` is $`U` times a class $`y'` of the image; the component of $`y'` of degree $`q + 2`
lies in the image too, and $`U` times it is the component of $`y` of degree {lean}`q`, which is
$`y`. -/
theorem add_two_mem_towerDegrees (h : H.IsMaslovGrading χ gr) {q : ℚ}
    (hq : q ∈ h.towerDegrees hd) : q + 2 ∈ h.towerDegrees hd := by
  obtain ⟨y, hyq, ⟨b, rfl⟩, hy0⟩ := hq
  obtain ⟨b', hb'⟩ := exists_X_smul_infinityToPlus_eq hd b
  refine ⟨_, SetLike.coe_mem _,
    h.isHomogeneous_infinityToPlus.isHomogeneous_range (q + 2) ⟨b', rfl⟩, fun h0 => hy0 ?_⟩
  rw [← h.X_smul_decompose_add_two hyq hb', h0, smul_zero]

/-- The tower contains every degree {lean}`h.towerBottom hd + 2 * k`. -/
theorem towerBottom_add_two_mul_mem_towerDegrees (h : H.IsMaslovGrading χ gr)
    (hne : (h.towerDegrees hd).Nonempty) (k : ℕ) :
    h.towerBottom hd + 2 * k ∈ h.towerDegrees hd := by
  simpa [add_right_iterate, mul_comm] using
    Set.MapsTo.iterate (fun _ => h.add_two_mem_towerDegrees) k (h.isLeast_towerBottom hne).1

/-- *Shifting the grading by {lean}`c` shifts the tower degrees by {lean}`c`.* -/
theorem mem_towerDegrees_add_const_iff (h : H.IsMaslovGrading χ gr) (c : ℚ) {q : ℚ} :
    q ∈ (h.add_const c).towerDegrees hd ↔ q - c ∈ h.towerDegrees hd := by
  rw [mem_towerDegrees_iff, mem_towerDegrees_iff, plusHomologyGrading_add_const,
    InternalGrading.shift_piece, ← sub_eq_add_neg]

/-- *Shifting the grading by {lean}`c` shifts the bottom of the tower by {lean}`c`*, when the image
of $`HF^\infty` in $`HF^+` is nonzero. -/
theorem towerBottom_add_const (h : H.IsMaslovGrading χ gr) (c : ℚ)
    (hne : (h.towerDegrees hd).Nonempty) :
    (h.add_const c).towerBottom hd = h.towerBottom hd + c := by
  have hl := h.isLeast_towerBottom hne
  refine (h.add_const c).towerBottom_eq_of_isLeast ⟨?_, fun q hq => ?_⟩
  · rw [mem_towerDegrees_add_const_iff, add_sub_cancel_right]
    exact hl.1
  · have := hl.2 ((h.mem_towerDegrees_add_const_iff c).mp hq)
    linarith

end Tower

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
