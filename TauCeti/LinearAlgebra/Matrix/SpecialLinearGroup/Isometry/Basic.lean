/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Action
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The special isometry group of a sesquilinear Gram matrix

Let $`\sigma` be an endomorphism of a commutative ring $`K` and $`Q` a square matrix over $`K`.
Together they define the $`\sigma`-sesquilinear form

```
h(x, y) = (σ ∘ x) ⬝ᵥ (Q *ᵥ y) = ∑ i j, σ (x i) * Q i j * y j
```

on $`n \to K`, and a matrix $`g` preserves it, $`h(g x, g y) = h(x, y)`, exactly when
$`(g^{\sigma})^T \cdot Q \cdot g = Q`, where $`g^{\sigma}` applies $`\sigma` to every entry. The
matrices of determinant one with this property form the subgroup
{forward_lean}`Matrix.specialIsometryGroup Q σ` of the special linear group. For $`\sigma` an
involution and $`Q` Hermitian or skew-Hermitian ($`(Q^{\sigma})^T = \varepsilon \cdot Q` with
$`\varepsilon = \pm1`) this is a special unitary group
$`\operatorname{SU}(Q)`; for $`\sigma = id` the defining equation is that of the bilinear isometry
monoid {forward}`Matrix.isometryMatrices` of $`Q`, and the group is the special orthogonal group of
a symmetric $`Q` or the symplectic group of an alternating one. The finite special unitary groups
$`\operatorname{SU}_{r+1}(q)` arise in this form as the Steinberg fixed points of the twisted groups
$`{}^2A_r(q)`.

Over a field the group acts on the projective space $`\mathbb{P} K (n \to K)` through the special
linear group. A point is _isotropic_ when a representative $`v` satisfies $`h(v, v) = 0`; this does
not depend on the representative, and the isometries permute the isotropic points. They form the
sub-{name}`MulAction` {forward_lean}`Matrix.isotropicPoints Q σ`, the natural permutation domain
of a unitary group.

## Main definitions

* {forward_lean}`Matrix.specialIsometryGroup Q σ`: the matrices of determinant one preserving the
  $`\sigma`-sesquilinear form of Gram matrix $`Q`.
* {forward_lean}`Matrix.isotropicPoints Q σ`: the isotropic points of projective space, as a
  sub-{name}`MulAction` of the special isometry group.

## Main results

* {forward}`Matrix.mem_specialIsometryGroup_iff`: the defining matrix equation.
* {forward}`Matrix.specialIsometryGroup_ext`, {forward}`Matrix.coe_mul_specialIsometryGroup`,
  {forward}`Matrix.coe_mul_specialIsometryGroup_mulVec`,
  {forward}`Matrix.coe_commutatorElement_specialIsometryGroup`,
  {forward}`Matrix.coe_inv_specialIsometryGroup_mulVec_of_mulVec_eq`, and
  {forward}`Matrix.coe_inv_specialIsometryGroup_eq_of_mul_eq_one`: matrix extensionality, product
  and commutator matrices, product action, inverse action, and right-inverse characterization in
  {forward_lean}`Matrix.specialIsometryGroup Q σ`.
* {forward}`Matrix.mem_isotropicPoints_iff`: a point is isotropic when its chosen representative is.
* {forward}`Matrix.mk_mem_isotropicPoints_iff`: the point of a nonzero vector is isotropic exactly
  when the vector is.

## References

* D. E. Taylor, _The Geometry of the Classical Groups_ (1992), Chapters 7 and 10.
-/

public section

open scoped LinearAlgebra.Projectivization commutatorElement

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n]

section CommRing

variable [CommRing K]

variable (Q : Matrix n n K) (σ : K →+* K)

/-- *The special isometry group of a sesquilinear Gram matrix*: the matrices $`g` of determinant one
with $`(g^{\sigma})^T \cdot Q \cdot g = Q`, that is, the special linear transformations preserving
the {lean}`σ`-sesquilinear form $`h(x, y) = (\sigma \circ x) \cdot (Q y)`. For an involution
{lean}`σ` and a Hermitian or skew-Hermitian {lean}`Q` it is the special unitary group of {lean}`Q`.
-/
def specialIsometryGroup : Subgroup (SpecialLinearGroup n K) where
  carrier := {g | ((g : Matrix n n K).map σ)ᵀ * Q * g = Q}
  one_mem' := by
    simp [Matrix.map_one σ σ.map_zero σ.map_one]
  mul_mem' {g g'} hg hg' := by
    simp only [Set.mem_ofPred_eq, SpecialLinearGroup.coe_mul] at hg hg' ⊢
    rw [transpose_map_mul_mul_mul, hg, hg']
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have h := transpose_map_mul_mul_mul σ Q (g : Matrix n n K)
      ((g⁻¹ : SpecialLinearGroup n K) : Matrix n n K)
    rw [hg, ← SpecialLinearGroup.coe_mul, mul_inv_cancel, SpecialLinearGroup.coe_one,
      Matrix.map_one σ σ.map_zero σ.map_one, transpose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact h.symm

variable {Q σ}

/-- An element of the special linear group is an isometry exactly when
$`(g^{\sigma})^T \cdot Q \cdot g = Q`. -/
@[simp]
theorem mem_specialIsometryGroup_iff {g : SpecialLinearGroup n K} :
    g ∈ Q.specialIsometryGroup σ ↔ ((g : Matrix n n K).map σ)ᵀ * Q * g = Q :=
  Iff.rfl

/-- Two elements of {lean}`Q.specialIsometryGroup σ` are equal when their underlying matrices are
equal. -/
theorem specialIsometryGroup_ext {g₁ g₂ : Q.specialIsometryGroup σ}
    (h : ((g₁ : SpecialLinearGroup n K) : Matrix n n K) =
      ((g₂ : SpecialLinearGroup n K) : Matrix n n K)) :
    g₁ = g₂ :=
  Subtype.ext (Subtype.ext h)

/-- The matrix of a product in {lean}`Q.specialIsometryGroup σ` is the product of the two matrices.
-/
theorem coe_mul_specialIsometryGroup (g₁ g₂ : Q.specialIsometryGroup σ) :
    (((g₁ * g₂ : Q.specialIsometryGroup σ) : SpecialLinearGroup n K) : Matrix n n K) =
      ((g₁ : SpecialLinearGroup n K) : Matrix n n K) *
        ((g₂ : SpecialLinearGroup n K) : Matrix n n K) := by
  rw [Subgroup.coe_mul, SpecialLinearGroup.coe_mul]

/-- Matrix-vector multiplication by a product in {lean}`Q.specialIsometryGroup σ` composes the two
matrix actions. -/
theorem coe_mul_specialIsometryGroup_mulVec (g₁ g₂ : Q.specialIsometryGroup σ) (x : n → K) :
    (((g₁ * g₂ : Q.specialIsometryGroup σ) : SpecialLinearGroup n K) : Matrix n n K) *ᵥ x =
      ((g₁ : SpecialLinearGroup n K) : Matrix n n K) *ᵥ
        (((g₂ : SpecialLinearGroup n K) : Matrix n n K) *ᵥ x) := by
  rw [coe_mul_specialIsometryGroup, mulVec_mulVec]

/-- The matrix of a commutator in {lean}`Q.specialIsometryGroup σ` is the commutator product of the
matrices of its factors and their inverses. -/
theorem coe_commutatorElement_specialIsometryGroup (g₁ g₂ : Q.specialIsometryGroup σ) :
    (((⁅g₁, g₂⁆ : Q.specialIsometryGroup σ) : SpecialLinearGroup n K) : Matrix n n K) =
      ((g₁ : SpecialLinearGroup n K) : Matrix n n K) *
        ((g₂ : SpecialLinearGroup n K) : Matrix n n K) *
        (((g₁⁻¹ : Q.specialIsometryGroup σ) : SpecialLinearGroup n K) : Matrix n n K) *
        (((g₂⁻¹ : Q.specialIsometryGroup σ) : SpecialLinearGroup n K) : Matrix n n K) := by
  simp only [commutatorElement_def, coe_mul_specialIsometryGroup]

/-- If {lean}`g : Q.specialIsometryGroup σ` sends {lean}`x` to {lean}`y`, then $`g^{-1}` sends
{lean}`y` to {lean}`x`. -/
theorem coe_inv_specialIsometryGroup_mulVec_of_mulVec_eq {g : Q.specialIsometryGroup σ}
    {x y : n → K} (h : ((g : SpecialLinearGroup n K) : Matrix n n K) *ᵥ x = y) :
    (((g⁻¹ : Q.specialIsometryGroup σ) : SpecialLinearGroup n K) : Matrix n n K) *ᵥ y = x := by
  rw [← h, ← coe_mul_specialIsometryGroup_mulVec, inv_mul_cancel, Subgroup.coe_one,
    SpecialLinearGroup.coe_one, one_mulVec]

/-- If the matrix of {lean}`g : Q.specialIsometryGroup σ` has right inverse {lean}`B`, then
{lean}`B` is the matrix of $`g^{-1}`. -/
theorem coe_inv_specialIsometryGroup_eq_of_mul_eq_one {g : Q.specialIsometryGroup σ}
    {B : Matrix n n K} (h : ((g : SpecialLinearGroup n K) : Matrix n n K) * B = 1) :
    (((g⁻¹ : Q.specialIsometryGroup σ) : SpecialLinearGroup n K) : Matrix n n K) = B := by
  have h₂ : ((g : SpecialLinearGroup n K) : Matrix n n K) *
      (((g⁻¹ : Q.specialIsometryGroup σ) : SpecialLinearGroup n K) : Matrix n n K) = 1 := by
    rw [← coe_mul_specialIsometryGroup, mul_inv_cancel, Subgroup.coe_one,
      SpecialLinearGroup.coe_one]
  exact (inv_eq_right_inv h₂).symm.trans (inv_eq_right_inv h)

end CommRing

section Field

variable [Field K] {Q : Matrix n n K} {σ : K →+* K}

omit [DecidableEq n] in
/-- Isotropy of a projective point does not depend on the representative. -/
private theorem comp_rep_mk_dotProduct_mulVec_rep_mk_eq_zero_iff {v : n → K} (hv : v ≠ 0) :
    (σ ∘ (Projectivization.mk K v hv).rep) ⬝ᵥ (Q *ᵥ (Projectivization.mk K v hv).rep) = 0 ↔
      (σ ∘ v) ⬝ᵥ (Q *ᵥ v) = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← ha, Units.smul_def, comp_smul_dotProduct_mulVec_smul]
  have hσa : σ (a : K) ≠ 0 := (map_ne_zero σ).mpr a.ne_zero
  simp [hσa, a.ne_zero]

variable (Q σ) in
/-- *The isotropic points of projective space*: the points $`[v]` with $`h(v, v) = 0`, as a
sub-{name}`MulAction` of the special isometry group. Whether $`[v]` is isotropic does not depend on
the representative $`v` ({forward}`Matrix.mk_mem_isotropicPoints_iff`). -/
def isotropicPoints : SubMulAction (Q.specialIsometryGroup σ) (ℙ K (n → K)) where
  carrier := {p | (σ ∘ p.rep) ⬝ᵥ (Q *ᵥ p.rep) = 0}
  smul_mem' g p hp := by
    induction p using Projectivization.ind with | h v hv => ?_
    simp only [Set.mem_ofPred_eq, comp_rep_mk_dotProduct_mulVec_rep_mk_eq_zero_iff] at hp ⊢
    rw [Subgroup.smul_def, Projectivization.smul_mk,
      comp_rep_mk_dotProduct_mulVec_rep_mk_eq_zero_iff, SpecialLinearGroup.smul_def, smul_eq_mulVec,
      comp_mulVec_dotProduct_mulVec_mulVec (mem_specialIsometryGroup_iff.mp g.property), hp]

/-- A point lies in {name}`isotropicPoints` exactly when its chosen representative is isotropic. -/
theorem mem_isotropicPoints_iff {p : ℙ K (n → K)} :
    p ∈ Q.isotropicPoints σ ↔ (σ ∘ p.rep) ⬝ᵥ (Q *ᵥ p.rep) = 0 :=
  Iff.rfl

/-- *Isotropy of a point is isotropy of any representative*: $`[v]` is isotropic exactly when
$`h(v, v) = 0`. -/
@[simp]
theorem mk_mem_isotropicPoints_iff {v : n → K} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ Q.isotropicPoints σ ↔ (σ ∘ v) ⬝ᵥ (Q *ᵥ v) = 0 := by
  rw [mem_isotropicPoints_iff, comp_rep_mk_dotProduct_mulVec_rep_mk_eq_zero_iff]

/-- The representative of an isotropic point is an isotropic vector. -/
theorem comp_rep_dotProduct_mulVec_rep (p : Q.isotropicPoints σ) :
    (σ ∘ (p : ℙ K (n → K)).rep) ⬝ᵥ (Q *ᵥ (p : ℙ K (n → K)).rep) = 0 :=
  mem_isotropicPoints_iff.mp p.property

end Field

end Matrix
