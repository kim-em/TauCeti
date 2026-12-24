/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Geometry.Lie.Subgroup.Symplectic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
import TauCeti.LinearAlgebra.Complex.RealForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The compact symplectic group and its complexified Lie algebra

The *compact symplectic group* $`\operatorname{Sp}(n)` is the group of unitary matrices in the
complex symplectic group $`\operatorname{Sp}(2n, \mathbb{C})`. Inside the general linear Lie group
$`\operatorname{GL}(l \oplus l, \mathbb{C}) = \operatorname{Matrix}(l \oplus l, l \oplus l, \mathbb{C})^\times`
it is the intersection
{forward_lean (ns := TauCeti.Lie)}`fun (l : Type) [Fintype l] [DecidableEq l] => TauCeti.GLSymplectic l ℂ ⊓ unitarySubgroup (GL (l ⊕ l) ℂ)`
of two closed subgroups, so a closed subgroup of the compact unitary group. This file computes its
Lie algebra $`\mathfrak{sp}(n)` and identifies the complexification of $`\mathfrak{sp}(n)` with the
complex symplectic Lie algebra:

$`\mathfrak{sp}(n) \otimes_{\mathbb{R}} \mathbb{C} \cong \mathfrak{sp}(2n, \mathbb{C})`,

as complex Lie algebras, by $`c \otimes X \mapsto c \cdot X`. This is the Lie algebra half of the
identification of $`\operatorname{Sp}(2n, \mathbb{C})` as the complexification of
$`\operatorname{Sp}(n)`, alongside the unitary and special unitary cases
$`\mathfrak{u}(n) \otimes_{\mathbb{R}} \mathbb{C} \cong \mathfrak{gl}(n, \mathbb{C})` and
$`\mathfrak{su}(n) \otimes_{\mathbb{R}} \mathbb{C} \cong \mathfrak{sl}(n, \mathbb{C})` of
{module -checked}`TauCeti.Geometry.Lie.Subgroup.Complexification`.

The Lie algebra of an intersection of closed subgroups is the intersection of their Lie algebras
({name}`TauCeti.Lie.lieSubalgebraOfSubgroup_inf`). Read in the canonical matrix coordinates of the
general linear Lie algebra, the symplectic factor contributes membership in Mathlib's symplectic Lie
algebra
{lean}`fun (l 𝕜 : Type) [Fintype l] [DecidableEq l] [CommRing 𝕜] => LieAlgebra.Symplectic.sp l 𝕜`,
and the unitary factor contributes $`A^{\mathsf{H}} = -A`. This computation is made over any
{name}`RCLike` field $`\mathbb{k}`; over $`\mathbb{R}` the same intersection is the group of
orthogonal symplectic matrices, the realified unitary group $`U(n)`.

Over $`\mathbb{C}` the symplectic Lie algebra is closed under the conjugate transpose
({name}`LieAlgebra.Symplectic.conjTranspose_mem_sp`), so its skew-Hermitian elements are a real form
of it ({name}`LinearMap.isBaseChange_complex_codRestrict_of_star_eq_neg`): every element of
$`\mathfrak{sp}(2n, \mathbb{C})` is uniquely $`X + iY` with $`X` and $`Y` in $`\mathfrak{sp}(n)`.

## Main results

* {forward}`TauCeti.Lie.lieSubalgebraOfSubgroup_GLSymplectic_inf_unitarySubgroup`: the Lie algebra
  of the compact symplectic group is the intersection of the Lie algebras of the symplectic and
  unitary groups.
* {forward}`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSymplectic_inf_unitarySubgroup_lieSubalgebra_iff`:
  *the Lie algebra of the compact symplectic group is the skew-Hermitian matrices in
  {name (full := LieAlgebra.Symplectic.sp)}`sp`.*
* {forward}`TauCeti.Lie.isEmbeddedLieSubgroup_GLSymplectic_inf_unitarySubgroup`: the compact
  symplectic group is an embedded Lie subgroup of the general linear group, hence a Lie group.
* {forward}`TauCeti.Lie.compactSymplecticEmbeddedData`,
  {forward}`TauCeti.Lie.compactSymplecticChartedSpace`,
  {forward}`TauCeti.Lie.compactSymplecticLieGroup`: its closed-subgroup data, charts and Lie group
  structure.
* {forward}`TauCeti.Lie.isBaseChange_complex_GLSymplectic_inf_unitarySubgroup`: the matrix
  coordinates exhibit $`\mathfrak{sp}(2n, \mathbb{C})` as the complexification of the Lie algebra of
  $`\operatorname{Sp}(n)`.
* {forward}`TauCeti.Lie.compactSymplecticComplexificationLieEquiv`: *the complex Lie algebra
  isomorphism
  $`\mathfrak{sp}(n) \otimes_{\mathbb{R}} \mathbb{C} \simeq \mathfrak{sp}(2n, \mathbb{C})`*, with
  {forward}`TauCeti.Lie.coe_compactSymplecticComplexificationLieEquiv_tmul` and
  {forward}`TauCeti.Lie.compactSymplecticComplexificationLieEquiv_symm_apply`.

## References

* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts in
  Mathematics 222, Springer, 2015, Section 1.2 (the compact symplectic group as
  $`\operatorname{Sp}(n; \mathbb{C}) \cap U(2n)`) and Section 3.6 (complexifications of real Lie
  algebras).
* A. W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Birkhäuser, 2002,
  Section I.8 (the real form $`\mathfrak{sp}(n)` of $`\mathfrak{sp}(n, \mathbb{C})`).
-/

public section

open Manifold TensorProduct
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

noncomputable section

namespace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing

-- Select the matrix topology underlying the operator norm used for the general linear Lie group,
-- together with continuity of the conjugate transpose for it.
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

section RCLike

variable {l 𝕜 : Type*} [Fintype l] [DecidableEq l] [RCLike 𝕜]

/-- *The Lie algebra of the compact symplectic group splits.*  It is the intersection of the Lie
algebras of the symplectic and unitary groups, because both subgroups are closed. -/
theorem lieSubalgebraOfSubgroup_GLSymplectic_inf_unitarySubgroup :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) 𝕜))
        (GLSymplectic l 𝕜 ⊓ unitarySubgroup (GL (l ⊕ l) 𝕜) :
          Subgroup (Matrix (l ⊕ l) (l ⊕ l) 𝕜)ˣ) =
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) 𝕜))
          (GLSymplectic l 𝕜 : Subgroup (Matrix (l ⊕ l) (l ⊕ l) 𝕜)ˣ) ⊓
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) 𝕜))
          (unitarySubgroup (Matrix (l ⊕ l) (l ⊕ l) 𝕜)ˣ) :=
  lieSubalgebraOfSubgroup_inf (isClosed_GLSymplectic l 𝕜)
    (isClosed_unitarySubgroup_units (Matrix (l ⊕ l) (l ⊕ l) 𝕜))

/-- *The Lie algebra of the compact symplectic group is $`\mathfrak{sp}(n)`*, the skew-Hermitian
matrices in the symplectic Lie algebra: a matrix has both properties exactly when its inverse image
under the canonical units Lie equivalence belongs to the Lie subalgebra of the unitary symplectic
matrices. -/
-- Normalize membership before the Lie equivalence simplifies to its linear equivalence.
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_GLSymplectic_inf_unitarySubgroup_lieSubalgebra_iff
    (A : Matrix (l ⊕ l) (l ⊕ l) 𝕜) :
    (unitsLieAlgebraLieEquiv (R := Matrix (l ⊕ l) (l ⊕ l) 𝕜)).symm A ∈
        lieSubalgebraOfSubgroup (GLSymplectic l 𝕜 ⊓ unitarySubgroup (GL (l ⊕ l) 𝕜) :
          Subgroup (Matrix (l ⊕ l) (l ⊕ l) 𝕜)ˣ) ↔
      A ∈ LieAlgebra.Symplectic.sp l 𝕜 ∧ Aᴴ = -A := by
  rw [lieSubalgebraOfSubgroup_GLSymplectic_inf_unitarySubgroup, LieSubalgebra.mem_inf,
    unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sp,
    unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg]

/-- *The compact symplectic group is an embedded Lie subgroup of the general linear group.*
Being a closed subgroup of the Lie group of units, the closed-subgroup theorem makes it a Lie
group for its subspace topology, with smooth inclusion of everywhere split differential. -/
theorem isEmbeddedLieSubgroup_GLSymplectic_inf_unitarySubgroup :
    IsEmbeddedLieSubgroup (I := 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) 𝕜))
      (GLSymplectic l 𝕜 ⊓ unitarySubgroup (GL (l ⊕ l) 𝕜) :
        Subgroup (Matrix (l ⊕ l) (l ⊕ l) 𝕜)ˣ) :=
  isEmbeddedLieSubgroup_of_isClosed ((isClosed_GLSymplectic l 𝕜).inter
    (isClosed_unitarySubgroup_units (Matrix (l ⊕ l) (l ⊕ l) 𝕜)))

variable (l 𝕜)

/-- The model of the compact symplectic group: its Lie algebra as a closed subgroup of the general
linear group. -/
abbrev CompactSymplecticModel :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) 𝕜))
    (GLSymplectic l 𝕜 ⊓ unitarySubgroup (GL (l ⊕ l) 𝕜) :
      Subgroup (Matrix (l ⊕ l) (l ⊕ l) 𝕜)ˣ)).toSubmodule

/-- The closed-subgroup data of the compact symplectic group inside the general linear group. -/
def compactSymplecticEmbeddedData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) 𝕜)
      (GLSymplectic l 𝕜 ⊓ unitarySubgroup (GL (l ⊕ l) 𝕜)) (CompactSymplecticModel l 𝕜) :=
  EmbeddedLieSubgroupData.ofIsClosed ((isClosed_GLSymplectic l 𝕜).inter
    (isClosed_unitarySubgroup_units (Matrix (l ⊕ l) (l ⊕ l) 𝕜)))

/-- The closed-subgroup charts of the compact symplectic group. -/
instance compactSymplecticChartedSpace :
    ChartedSpace (CompactSymplecticModel l 𝕜)
      ↥(GLSymplectic l 𝕜 ⊓ unitarySubgroup (GL (l ⊕ l) 𝕜)) :=
  (compactSymplecticEmbeddedData l 𝕜).chartedSpace

/-- The real Lie group structure of the compact symplectic group in its closed-subgroup charts. -/
instance compactSymplecticLieGroup :
    LieGroup 𝓘(ℝ, CompactSymplecticModel l 𝕜) ∞
      ↥(GLSymplectic l 𝕜 ⊓ unitarySubgroup (GL (l ⊕ l) 𝕜)) :=
  (compactSymplecticEmbeddedData l 𝕜).lieGroup

end RCLike

/-! ### The complexification -/

variable (l : Type*) [Fintype l] [DecidableEq l]

/-- *$`\mathfrak{sp}(2n, \mathbb{C})` is the complexification of the Lie algebra of
$`\operatorname{Sp}(n)`.* The matrix coordinates of the Lie algebra of the compact symplectic group,
with values in the symplectic Lie algebra, exhibit $`\mathfrak{sp}(2n, \mathbb{C})` as its base
change from $`\mathbb{R}` to $`\mathbb{C}`: the symplectic Lie algebra is closed under the conjugate
transpose, and its skew-Hermitian elements are the Lie algebra of $`\operatorname{Sp}(n)`. -/
theorem isBaseChange_complex_GLSymplectic_inf_unitarySubgroup :
    IsBaseChange ℂ (LinearMap.codRestrict
      ((LieAlgebra.Symplectic.sp l ℂ).toSubmodule.restrictScalars ℝ)
      (((unitsLieAlgebraLieEquiv (R := Matrix (l ⊕ l) (l ⊕ l) ℂ) :
          LeftInvariantDerivation 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) ℂ) (Matrix (l ⊕ l) (l ⊕ l) ℂ)ˣ
            →ₗ⁅ℝ⁆ Matrix (l ⊕ l) (l ⊕ l) ℂ).comp
          (lieSubalgebraOfSubgroup (GLSymplectic l ℂ ⊓ unitarySubgroup (GL (l ⊕ l) ℂ) :
            Subgroup (Matrix (l ⊕ l) (l ⊕ l) ℂ)ˣ)).incl) :
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) ℂ))
          (GLSymplectic l ℂ ⊓ unitarySubgroup (GL (l ⊕ l) ℂ) :
            Subgroup (Matrix (l ⊕ l) (l ⊕ l) ℂ)ˣ) →ₗ[ℝ] Matrix (l ⊕ l) (l ⊕ l) ℂ)
      fun X ↦ unitsLieAlgebraLieEquiv_mem_sp_of_mem_lieSubalgebraOfSubgroup
        (lieSubalgebraOfSubgroup_mono inf_le_left X.property)) := by
  let e := unitsLieAlgebraLieEquiv (R := Matrix (l ⊕ l) (l ⊕ l) ℂ)
  refine LinearMap.isBaseChange_complex_codRestrict_of_star_eq_neg _
    (fun A hA ↦ Matrix.star_eq_conjTranspose A ▸ LieAlgebra.Symplectic.conjTranspose_mem_sp hA) _
    (fun X Y h ↦ Subtype.ext (e.injective h)) (fun X ↦ ?_) fun A hA hskew ↦ ?_
  · have hX := X.property
    rw [← e.symm_apply_apply X.val,
      unitsLieAlgebraLieEquiv_symm_mem_GLSymplectic_inf_unitarySubgroup_lieSubalgebra_iff] at hX
    rw [Matrix.star_eq_conjTranspose]
    exact hX.2
  · rw [Matrix.star_eq_conjTranspose] at hskew
    refine ⟨⟨e.symm A, ?_⟩, by simp [e]⟩
    exact (unitsLieAlgebraLieEquiv_symm_mem_GLSymplectic_inf_unitarySubgroup_lieSubalgebra_iff
      A).2 ⟨hA, hskew⟩

/-- *The complexification of the Lie algebra of $`\operatorname{Sp}(n)` is
$`\mathfrak{sp}(2n, \mathbb{C})`*: the isomorphism of complex Lie algebras from the Lie algebra of
the compact symplectic group with scalars extended to $`\mathbb{C}` onto the complex symplectic Lie
algebra, sending $`c \otimes X` to $`c` times the matrix coordinates of $`X`. -/
def compactSymplecticComplexificationLieEquiv :
    ℂ ⊗[ℝ] lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) ℂ))
        (GLSymplectic l ℂ ⊓ unitarySubgroup (GL (l ⊕ l) ℂ) :
          Subgroup (Matrix (l ⊕ l) (l ⊕ l) ℂ)ˣ) ≃ₗ⁅ℂ⁆
      LieAlgebra.Symplectic.sp l ℂ :=
  (isBaseChange_complex_GLSymplectic_inf_unitarySubgroup l).lieEquivOfCodRestrict

@[simp]
theorem coe_compactSymplecticComplexificationLieEquiv_tmul (c : ℂ)
    (X : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) ℂ))
      (GLSymplectic l ℂ ⊓ unitarySubgroup (GL (l ⊕ l) ℂ) :
        Subgroup (Matrix (l ⊕ l) (l ⊕ l) ℂ)ˣ)) :
    (compactSymplecticComplexificationLieEquiv l (c ⊗ₜ[ℝ] X) : Matrix (l ⊕ l) (l ⊕ l) ℂ) =
      c • unitsLieAlgebraLieEquiv (R := Matrix (l ⊕ l) (l ⊕ l) ℂ)
        (X : LeftInvariantDerivation _ _) :=
  (isBaseChange_complex_GLSymplectic_inf_unitarySubgroup l).coe_lieEquivOfCodRestrict_tmul c X

/-- The inverse isomorphism sends the matrix coordinates of {lean}`X` back to $`1 \otimes X`. -/
theorem compactSymplecticComplexificationLieEquiv_symm_apply
    (X : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (l ⊕ l) (l ⊕ l) ℂ))
      (GLSymplectic l ℂ ⊓ unitarySubgroup (GL (l ⊕ l) ℂ) :
        Subgroup (Matrix (l ⊕ l) (l ⊕ l) ℂ)ˣ)) :
    (compactSymplecticComplexificationLieEquiv l).symm
        ⟨unitsLieAlgebraLieEquiv (R := Matrix (l ⊕ l) (l ⊕ l) ℂ) (X : LeftInvariantDerivation _ _),
          unitsLieAlgebraLieEquiv_mem_sp_of_mem_lieSubalgebraOfSubgroup
            (lieSubalgebraOfSubgroup_mono inf_le_left X.property)⟩ =
      1 ⊗ₜ[ℝ] X :=
  (isBaseChange_complex_GLSymplectic_inf_unitarySubgroup l).lieEquivOfCodRestrict_symm_apply X

end TauCeti.Lie
