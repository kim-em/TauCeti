/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie bracket of a matrix group is the commutator

Let $`G` be a Lie group over a nontrivially normed field $`\mathbb{k}` and $`R` a complete normed
$`\mathbb{k}`-algebra, for instance a matrix algebra, and let $`\varphi` (a monoid homomorphism from
$`G` to $`R`) be a $`C^2` map (of smoothness $`\operatorname{minSmoothness}(\mathbb{k}, 2)`) with
$`\varphi(g \cdot h) = \varphi(g) \cdot \varphi(h)` and $`\varphi 1 = 1`, such as the inclusion of a
matrix Lie group into the matrices. This file proves that the differential of $`\varphi` at the
identity carries the Lie bracket of the Lie algebra {name}`GroupLieAlgebra` of $`I` and $`G` to the
commutator of $`R`:

$`d\varphi_1 [\xi, \eta] = d\varphi_1(\xi) \cdot d\varphi_1(\eta) - d\varphi_1(\eta) \cdot d\varphi_1(\xi)`

({forward}`MonoidHom.mvfderiv_lie`). So every identification of the Lie algebra of a matrix group
with a Lie algebra of matrices by the differential of the inclusion preserves brackets.

The proof uses the naturality of the Lie bracket of vector fields under related vector fields
({name}`TauCeti.mfderiv_mlieBracket_of_eventually_related`). Differentiating
$`\varphi(g \cdot h) = \varphi(g) \cdot \varphi(h)` in $`h` at $`h = 1` shows that $`\varphi`
relates the left-invariant vector field of $`\xi` on $`G` to the linear vector field
$`M \mapsto M \cdot A` on $`R`, with $`A = d\varphi_1(\xi)`. The bracket of the linear vector fields
$`M \mapsto M \cdot A` and $`M \mapsto M \cdot B` is $`M \mapsto M \cdot (A \cdot B - B \cdot A)`,
which is $`A \cdot B - B \cdot A` at $`M = 1`.

## Main results

* {forward}`MonoidHom.mfderiv_mulInvariantVectorField`: $`\varphi` relates the left-invariant vector
  field of $`\xi` to the linear vector field $`M \mapsto M \cdot d\varphi_1(\xi)`.
* {forward}`MonoidHom.mvfderiv_lie`: the differential of $`\varphi` at the identity carries the Lie
  bracket to the commutator.

## References

* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, 2nd ed., Springer GTM 222 (2015),
  Theorem 3.20 (the Lie algebra of a matrix Lie group is closed under the commutator, which is
  its bracket).
-/

public section

noncomputable section

open Manifold VectorField
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness 𝕜 3) G]
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]

namespace MonoidHom

/-- A differentiable multiplicative map {lean}`φ : G →* R` into a normed algebra relates the
left-invariant vector field of {lean}`ξ` to the linear vector field
$`M \mapsto M \cdot d\varphi_1(\xi)`: its differential at {lean}`g` sends $`\xi^L g` to
$`\varphi(g) \cdot d\varphi_1(\xi)`. -/
theorem mfderiv_mulInvariantVectorField (φ : G →* R) (hφ : MDifferentiable I 𝓘(𝕜, R) φ)
    (ξ : GroupLieAlgebra I G) (g : G) :
    mfderiv I 𝓘(𝕜, R) φ g (mulInvariantVectorField ξ g) = φ g * mvfderiv I φ 1 ξ := by
  have hφd : ∀ x : G, MDifferentiableAt I 𝓘(𝕜, R) φ x := hφ
  -- Left translation by `g` on `G` becomes left multiplication by `φ g` on `R`.
  have hfun : (φ : G → R) ∘ (fun h : G ↦ g * h) =
      (ContinuousLinearMap.mul 𝕜 R (φ g) : R → R) ∘ φ := by
    funext h
    simp
  have hleft := mfderiv_comp (I := I) (I' := I) (I'' := 𝓘(𝕜, R)) (x := (1 : G))
    (g := (φ : G → R)) (f := fun h : G ↦ g * h) (by simpa using hφd g)
    ((contMDiffAt_mul_left (n := minSmoothness 𝕜 3) (a := g)).mdifferentiableAt
      (ne_of_gt (lt_of_lt_of_le (by norm_num) le_minSmoothness)))
  have hright := mfderiv_comp (I := I) (I' := 𝓘(𝕜, R)) (I'' := 𝓘(𝕜, R)) (x := (1 : G))
    (g := (ContinuousLinearMap.mul 𝕜 R (φ g) : R → R)) (f := (φ : G → R))
    (ContinuousLinearMap.mul 𝕜 R (φ g)).mdifferentiableAt (hφd 1)
  have hcomp : mfderiv I 𝓘(𝕜, R) ((φ : G → R) ∘ (fun h : G ↦ g * h)) 1 =
      mfderiv I 𝓘(𝕜, R) ((ContinuousLinearMap.mul 𝕜 R (φ g) : R → R) ∘ φ) 1 := by
    rw [hfun]
  have h := hleft.symm.trans (hcomp.trans hright)
  rw [mul_one, ContinuousLinearMap.mfderiv_eq] at h
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mulInvariantVectorField]
  exact DFunLike.congr_fun h ξ

/-- *The bracket of a matrix Lie group is the commutator.* Let {lean}`φ : G →* R` be a $`C^2`
multiplicative map (of smoothness {lean}`minSmoothness 𝕜 2`) from a Lie group over {lean}`𝕜` into a
complete normed {lean}`𝕜`-algebra, such as the inclusion of a matrix Lie group into the matrices.
Its differential at the identity carries the Lie bracket of the Lie algebra of {lean}`G` to the
commutator of {lean}`R`: $`d\varphi_1 [\xi, \eta] = [d\varphi_1(\xi), d\varphi_1(\eta)]`, where
$`[A, B] = A \cdot B - B \cdot A` ({name}`Ring.lie_def`). -/
theorem mvfderiv_lie [CompleteSpace E] [CompleteSpace R] (φ : G →* R)
    (hφ : ContMDiff I 𝓘(𝕜, R) (minSmoothness 𝕜 2) φ) (ξ η : GroupLieAlgebra I G) :
    mvfderiv I φ 1 ⁅ξ, η⁆ = ⁅mvfderiv I φ 1 ξ, mvfderiv I φ 1 η⁆ := by
  have hφd : MDifferentiable I 𝓘(𝕜, R) φ :=
    hφ.mdifferentiable (ne_of_gt (lt_of_lt_of_le (by norm_num) le_minSmoothness))
  set A := mvfderiv I φ 1 ξ
  set B := mvfderiv I φ 1 η
  -- The linear vector fields `M ↦ M * A` and `M ↦ M * B` on `R`.
  let LA : R →L[𝕜] R := (ContinuousLinearMap.mul 𝕜 R).flip A
  let LB : R →L[𝕜] R := (ContinuousLinearMap.mul 𝕜 R).flip B
  let VA : Π M : R, TangentSpace 𝓘(𝕜, R) M := fun M ↦ LA M
  let VB : Π M : R, TangentSpace 𝓘(𝕜, R) M := fun M ↦ LB M
  have h := TauCeti.mfderiv_mlieBracket_of_eventually_related (y := (1 : G))
    (V' := VA) (W' := VB) hφ.contMDiffAt le_rfl
    (mdifferentiableAt_mulInvariantVectorField ξ) (mdifferentiableAt_mulInvariantVectorField η)
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 LA.differentiableAt)
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 LB.differentiableAt)
    (Filter.Eventually.of_forall fun g ↦ mfderiv_mulInvariantVectorField φ hφd ξ g)
    (Filter.Eventually.of_forall fun g ↦ mfderiv_mulInvariantVectorField φ hφd η g)
  -- On the vector space `R` the manifold bracket of the linear fields is the commutator.
  have hbr : mlieBracket 𝓘(𝕜, R) VA VB (φ 1) = A * B - B * A := by
    rw [mlieBracket_continuousLinearMap_model_space LA LB (φ 1)]
    simp only [LA, LB, map_one, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      one_mul]
    -- The left side is a difference in the tangent space `TangentSpace 𝓘(𝕜, R) 1`, which is `R`.
    rfl
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, GroupLieAlgebra.bracket_def, h, hbr,
    Ring.lie_def]
  exact NormedSpace.fromTangentSpace_apply _ _

end MonoidHom
