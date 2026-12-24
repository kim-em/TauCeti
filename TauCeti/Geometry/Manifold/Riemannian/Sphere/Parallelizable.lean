/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.VectorField
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.OrthonormalTrivialization
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Module.Euclidean
import scripts.DocRoles

set_option doc.verso true

/-!
# Clifford tangent frames and parallelizability of $`S^0`, $`S^1`, $`S^3`, and $`S^7`

Any skew-symmetric continuous linear operator $`L`, a continuous $`\mathbb{R}`-linear map from $`E`
to $`E`, on an $`(n + 1)`-dimensional real inner product space $`E` sends each
$`x \in S^n = \operatorname{sphere}(0 : E, 1)` into $`(\mathbb{R} \cdot x)^\perp`, giving an
analytic tangent vector field {forward}`ContinuousLinearMap.sphereSkewField` applied to $`L` and its
skewness hypothesis $`hL` via {name}`TauCeti.sphereTangentField`. When a family $`A`, indexed by
{name}`Fin` $`n`, of continuous $`\mathbb{R}`-linear maps from $`E` to $`E`, consists of pairwise
anticommuting skew-symmetric operators squaring to $`-1`, these fields form an analytic global
orthonormal frame of $`TS^n` in the round metric ({forward}`TauCeti.orthonormal_sphereSkewField`),
hence an explicit $`C^m` fiberwise-isometric diffeomorphism from the tangent bundle
$`\operatorname{TangentBundle}(\mathcal{R}^n, S^n)` to
$`S^n \times \operatorname{EuclideanSpace}(\mathbb{R}, \operatorname{Fin}(n))`
({forward}`TauCeti.sphereSkewTangentDiffeomorph`).

Combining this construction with the Clifford-algebra operator families on $`(n + 1)`-dimensional
real inner product spaces for $`n \in \{0, 1, 3, 7\}`
({name}`TauCeti.exists_skew_sq_neg_id_anticommute_clm`) yields global analytic orthonormal and
linearly independent tangent frames on $`S^0`, $`S^1`, $`S^3`, and $`S^7`
({forward}`TauCeti.exists_orthonormal_contMDiff_sphere_tangentFrame`,
{forward}`TauCeti.exists_linearIndependent_contMDiff_sphere_tangentFrame`), global isometric
tangent-bundle trivializations in the $`C^m` maximal atlas
({forward}`TauCeti.exists_sphere_tangentBundle_trivialization_mem_maximalAtlas`), and $`C^m`
total-space diffeomorphisms ({forward}`TauCeti.nonempty_sphere_tangentBundle_diffeomorph`).

## Main definitions

* {forward}`ContinuousLinearMap.sphereSkewField`: analytic tangent vector field on
  $`\operatorname{sphere}(0 : E, 1)` induced by a skew-symmetric continuous linear operator
  $`L`, a continuous $`\mathbb{R}`-linear map from $`E` to $`E`,.
* {forward}`TauCeti.sphereSkewOrthonormalBasis`: global orthonormal tangent basis of
  $`\operatorname{sphere}(0 : E, 1)` induced by $`n` anticommuting skew-symmetric operators squaring
  to $`-1`.
* {forward}`TauCeti.sphereSkewTangentDiffeomorph`: explicit $`C^m` fiberwise-isometric
  diffeomorphism from the tangent bundle
  $`\operatorname{TangentBundle}(\mathcal{R}^n, \operatorname{sphere}(0 : E, 1))` to
  $`\operatorname{sphere}(0 : E, 1) \times \operatorname{EuclideanSpace}(\mathbb{R}, \operatorname{Fin}(n))`.
* {forward}`TauCeti.sphereZeroTangentDiffeomorph`: canonical $`C^m` diffeomorphism trivializing
  $`TS^0`.

## Main results

* {forward}`TauCeti.exists_orthonormal_contMDiff_sphere_tangentFrame`: for $`n \in \{0, 1, 3, 7\}`,
  the unit sphere $`\operatorname{sphere}(0 : E, 1)` admits a $`C^m` global orthonormal tangent
  frame.
* {forward}`TauCeti.nonempty_sphere_tangentBundle_diffeomorph`,
  {forward}`TauCeti.nonempty_euclideanSphere_tangentBundle_diffeomorph`: for
  $`n \in \{0, 1, 3, 7\}`, $`TS^n` is $`C^m` diffeomorphic to $`S^n \times \mathbb{R}^n`.
* {forward}`TauCeti.exists_sphere_tangentBundle_trivialization_mem_maximalAtlas`: for
  $`n \in \{0, 1, 3, 7\}`, $`TS^n` admits a global linear norm-preserving trivialization in its
  $`C^m` maximal atlas.
* {forward}`TauCeti.exists_linearIndependent_contMDiff_sphere_tangentFrame`,
  {forward}`TauCeti.exists_linearIndependent_contMDiff_euclideanSphere_tangentFrame`: for
  $`n \in \{0, 1, 3, 7\}`, the unit sphere admits $`n` $`C^m` linearly independent tangent vector
  fields.
* {forward}`TauCeti.exists_contMDiff_sphere_ne_zero`: for odd $`n`, the unit sphere admits a $`C^m`
  tangent vector field that vanishes nowhere, $`x \mapsto J x` for an orthogonal complex structure
  $`J`.

## References

* A. Hatcher, _Vector Bundles and K-Theory_, §1.1, p. 5.
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton Mathematical Series 38,
  Princeton University Press, 1989, Chapter I, §4–§5.
-/

public section

noncomputable section

open Bundle Metric Module Set TauCeti
open scoped Bundle ContDiff InnerProductSpace Manifold

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- A skew-symmetric continuous linear operator {lean}`L : E →L[ℝ] E` restricts to an analytic
tangent vector field $`x \mapsto L x` on the unit sphere {lean}`sphere (0 : E) 1`. -/
def sphereSkewField (L : E →L[ℝ] E) (hL : ∀ x y, ⟪L x, y⟫_ℝ = -⟪x, L y⟫_ℝ)
    (x : sphere (0 : E) 1) : TangentSpace (𝓡 n) x :=
  sphereTangentField (fun x ↦ L (x : E))
    (fun x ↦ mem_orthogonal_span_singleton_of_skew hL (x : E)) x

/-- {name}`ContinuousLinearMap.sphereSkewField` unfolds to {name}`TauCeti.sphereTangentField`
applied to $`x \mapsto L x`. -/
theorem sphereSkewField_def (L : E →L[ℝ] E) (hL : ∀ x y, ⟪L x, y⟫_ℝ = -⟪x, L y⟫_ℝ)
    (x : sphere (0 : E) 1) :
    L.sphereSkewField (n := n) hL x =
      sphereTangentField (fun x ↦ L (x : E))
        (fun x ↦ mem_orthogonal_span_singleton_of_skew hL (x : E)) x :=
  (rfl)

@[simp]
theorem sphereTangentEquiv_sphereSkewField (L : E →L[ℝ] E)
    (hL : ∀ x y, ⟪L x, y⟫_ℝ = -⟪x, L y⟫_ℝ) (x : sphere (0 : E) 1) :
    sphereTangentEquiv (n := n) x (L.sphereSkewField (n := n) hL x) =
      ⟨L (x : E), mem_orthogonal_span_singleton_of_skew hL (x : E)⟩ :=
  sphereTangentEquiv_sphereTangentField _ _ x

@[simp]
theorem mfderiv_coe_sphereSkewField (L : E →L[ℝ] E) (hL : ∀ x y, ⟪L x, y⟫_ℝ = -⟪x, L y⟫_ℝ)
    (x : sphere (0 : E) 1) :
    mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) x (L.sphereSkewField (n := n) hL x) =
      L (x : E) :=
  mfderiv_coe_sphereTangentField _ _ x

/-- Pushing {lean}`ContinuousLinearMap.sphereSkewField (n := n) L hL x` forward by {name}`mvfderiv`
along {lean}`((↑) : sphere (0 : E) 1 → E)` yields {lean}`L x`. -/
theorem mvfderiv_coe_sphereSkewField (L : E →L[ℝ] E) (hL : ∀ x y, ⟪L x, y⟫_ℝ = -⟪x, L y⟫_ℝ)
    (x : sphere (0 : E) 1) :
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x (L.sphereSkewField (n := n) hL x) = L (x : E) :=
  mvfderiv_coe_sphereTangentField _ _ x

/-- The round inner product of two skew-symmetric tangent fields at {lean}`x` equals
{lean}`⟪L₁ x, L₂ x⟫_ℝ`. -/
theorem inner_sphereSkewField (L₁ L₂ : E →L[ℝ] E)
    (hL₁ : ∀ x y, ⟪L₁ x, y⟫_ℝ = -⟪x, L₁ y⟫_ℝ)
    (hL₂ : ∀ x y, ⟪L₂ x, y⟫_ℝ = -⟪x, L₂ y⟫_ℝ) (x : sphere (0 : E) 1) :
    ⟪L₁.sphereSkewField (n := n) hL₁ x, L₂.sphereSkewField (n := n) hL₂ x⟫_ℝ =
      ⟪L₁ (x : E), L₂ (x : E)⟫_ℝ :=
  inner_sphereTangentField _ _ _ _ x

/-- Pairing {lean}`ContinuousLinearMap.sphereSkewField (n := n) L hL x` with a tangent vector
{lean}`w` in the round metric equals pairing {lean}`L x` with
{lean}`mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x w` in {lean}`E`. -/
theorem inner_sphereSkewField_left (L : E →L[ℝ] E) (hL : ∀ x y, ⟪L x, y⟫_ℝ = -⟪x, L y⟫_ℝ)
    (x : sphere (0 : E) 1) (w : TangentSpace (𝓡 n) x) :
    ⟪L.sphereSkewField (n := n) hL x, w⟫_ℝ =
      ⟪L (x : E), mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x w⟫_ℝ :=
  inner_sphereTangentField_left _ _ x w

/-- The round norm of {lean}`ContinuousLinearMap.sphereSkewField (n := n) L hL x` equals
{lean}`‖L x‖`. -/
theorem norm_sphereSkewField (L : E →L[ℝ] E) (hL : ∀ x y, ⟪L x, y⟫_ℝ = -⟪x, L y⟫_ℝ)
    (x : sphere (0 : E) 1) :
    ‖L.sphereSkewField (n := n) hL x‖ = ‖L (x : E)‖ :=
  norm_sphereTangentField _ _ x

/-- The tangent vector field induced by a skew-symmetric continuous linear operator
{lean}`L : E →L[ℝ] E` is $`C^m` on {lean}`sphere (0 : E) 1` for every regularity {lean}`m : ℕ∞ω` (in
particular smooth and real analytic). -/
theorem contMDiff_sphereSkewField {m : ℕ∞ω} (L : E →L[ℝ] E)
    (hL : ∀ x y, ⟪L x, y⟫_ℝ = -⟪x, L y⟫_ℝ) :
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) m
      (fun x ↦ (⟨x, L.sphereSkewField hL x⟩ : TangentBundle (𝓡 n) (sphere (0 : E) 1))) :=
  (contMDiff_sphereTangentField_iff _).mpr (L.contDiff.comp_contMDiff contMDiff_coe_sphere)

end ContinuousLinearMap

namespace TauCeti

section SkewFrames

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- A family of pairwise anticommuting skew-symmetric continuous linear operators squaring to $`-1`
induces a pointwise orthonormal family of tangent vectors in the round metric at every point of
{lean}`sphere (0 : E) 1`. -/
theorem orthonormal_sphereSkewField {ι : Type*} {A : ι → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0)
    (x : sphere (0 : E) 1) :
    Orthonormal ℝ (fun i ↦ (A i).sphereSkewField (n := n) (hskew i) x) :=
  (orthonormal_sphereTangentField_iff _ x).mpr
    (orthonormal_apply_of_skew_anticommute hskew hsq hanti (norm_eq_of_mem_sphere x))

/-- Given {lean}`n` pairwise anticommuting skew-symmetric continuous linear operators on {lean}`E`
squaring to $`-1`, their induced tangent fields form an {name}`OrthonormalBasis` of
{lean}`TangentSpace (𝓡 n) x` at every {lean}`x : sphere (0 : E) 1`. -/
def sphereSkewOrthonormalBasis {A : Fin n → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0)
    (x : sphere (0 : E) 1) :
    OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
  orthonormalBasisOfOrthonormalSections (F₀ := EuclideanSpace ℝ (Fin n))
    (orthonormal_sphereSkewField hskew hsq hanti) (by simp) x

@[simp]
theorem sphereSkewOrthonormalBasis_apply {A : Fin n → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0)
    (x : sphere (0 : E) 1) (i : Fin n) :
    sphereSkewOrthonormalBasis hskew hsq hanti x i = (A i).sphereSkewField (hskew i) x := by
  simp [sphereSkewOrthonormalBasis]

/-- A family of {lean}`n` pairwise anticommuting skew-symmetric continuous linear operators on
{lean}`E` squaring to $`-1` induces an explicit $`C^m` fiberwise-isometric diffeomorphism from the
tangent bundle $`\operatorname{TangentBundle}(\mathcal{R}^n, \operatorname{sphere}(0 : E, 1))` to
$`\operatorname{sphere}(0 : E, 1) \times \operatorname{EuclideanSpace}(\mathbb{R}, \operatorname{Fin}(n))`.
-/
def sphereSkewTangentDiffeomorph {m : ℕ∞ω} {A : Fin n → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0) :
    TangentBundle (𝓡 n) (sphere (0 : E) 1)
      ≃ₘ^m⟮(𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        (𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      sphere (0 : E) 1 × EuclideanSpace ℝ (Fin n) :=
  orthonormalFrameDiffeomorph (F := EuclideanSpace ℝ (Fin n)) (E := TangentSpace (𝓡 n))
    (orthonormal_sphereSkewField hskew hsq hanti) (by simp)
    fun i ↦ (A i).contMDiff_sphereSkewField (hskew i)

/-- {name}`TauCeti.sphereSkewTangentDiffeomorph` unfolds to
{name}`TauCeti.orthonormalFrameDiffeomorph` on the skew-symmetric tangent frame
{lean}`fun i ↦ (A i).sphereSkewField (n := n) (hskew i)`. -/
theorem sphereSkewTangentDiffeomorph_def {m : ℕ∞ω} {A : Fin n → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0) :
    sphereSkewTangentDiffeomorph (m := m) hskew hsq hanti =
      orthonormalFrameDiffeomorph (F := EuclideanSpace ℝ (Fin n)) (E := TangentSpace (𝓡 n))
        (orthonormal_sphereSkewField hskew hsq hanti) (by simp)
        (fun i ↦ (A i).contMDiff_sphereSkewField (hskew i)) :=
  (rfl)

@[simp]
theorem sphereSkewTangentDiffeomorph_fst {m : ℕ∞ω} {A : Fin n → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0)
    (p : TangentBundle (𝓡 n) (sphere (0 : E) 1)) :
    (sphereSkewTangentDiffeomorph (m := m) hskew hsq hanti p).1 = p.proj :=
  orthonormalFrameDiffeomorph_fst _ _ _ p

@[simp]
theorem sphereSkewTangentDiffeomorph_snd_apply {m : ℕ∞ω} {A : Fin n → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0)
    (x : sphere (0 : E) 1) (w : TangentSpace (𝓡 n) x) (i : Fin n) :
    (sphereSkewTangentDiffeomorph (m := m) hskew hsq hanti ⟨x, w⟩).2 i =
      ⟪A i (x : E), mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) x w⟫_ℝ := by
  rw [sphereSkewTangentDiffeomorph_def, orthonormalFrameDiffeomorph_snd_apply,
    (A i).inner_sphereSkewField_left (hskew i)]

/-- The inverse of {name}`TauCeti.sphereSkewTangentDiffeomorph` expands coordinates in
$`\mathbb{R}^n` along the skew-symmetric tangent frame {name}`ContinuousLinearMap.sphereSkewField`
of $`A(i)`. -/
@[simp]
theorem sphereSkewTangentDiffeomorph_symm_eq_sum {m : ℕ∞ω} {A : Fin n → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0)
    (x : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin n)) :
    (sphereSkewTangentDiffeomorph (m := m) hskew hsq hanti).symm (x, y) =
      ⟨x, ∑ i, y i • (A i).sphereSkewField (hskew i) x⟩ :=
  orthonormalFrameDiffeomorph_symm_eq_sum _ _ _ x y

@[simp]
theorem norm_sphereSkewTangentDiffeomorph_snd {m : ℕ∞ω} {A : Fin n → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0)
    (p : TangentBundle (𝓡 n) (sphere (0 : E) 1)) :
    ‖(sphereSkewTangentDiffeomorph (m := m) hskew hsq hanti p).2‖ = ‖p.snd‖ :=
  norm_orthonormalFrameDiffeomorph_snd _ _ _ p

/-- {name}`TauCeti.sphereSkewTangentDiffeomorph` preserves the round inner product on every tangent
space. -/
theorem inner_sphereSkewTangentDiffeomorph_snd {m : ℕ∞ω} {A : Fin n → E →L[ℝ] E}
    (hskew : ∀ i x y, ⟪A i x, y⟫_ℝ = -⟪x, A i y⟫_ℝ)
    (hsq : ∀ i x, A i (A i x) = -x)
    (hanti : ∀ i j, i ≠ j → ∀ x, A i (A j x) + A j (A i x) = 0)
    (x : sphere (0 : E) 1) (w₁ w₂ : TangentSpace (𝓡 n) x) :
    ⟪(sphereSkewTangentDiffeomorph (m := m) hskew hsq hanti ⟨x, w₁⟩).2,
      (sphereSkewTangentDiffeomorph (m := m) hskew hsq hanti ⟨x, w₂⟩).2⟫_ℝ = ⟪w₁, w₂⟫_ℝ :=
  inner_orthonormalFrameDiffeomorph_snd _ _ _ x w₁ w₂

end SkewFrames

section Parallelizable

/-- The canonical $`C^m` diffeomorphism trivializing the rank-zero tangent bundle $`TS^0` of the
unit sphere in a $`1`-dimensional real inner product space {lean}`E`. -/
def sphereZeroTangentDiffeomorph {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 0 + 1)] (m : ℕ∞ω) :
    TangentBundle (𝓡 0) (sphere (0 : E) 1)
      ≃ₘ^m⟮(𝓡 0).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)),
        (𝓡 0).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))⟯
      sphere (0 : E) 1 × EuclideanSpace ℝ (Fin 0) :=
  sphereSkewTangentDiffeomorph (A := Fin.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)

/-- {name}`TauCeti.sphereZeroTangentDiffeomorph` unfolds to
{name}`TauCeti.sphereSkewTangentDiffeomorph` on the empty operator family {name}`Fin.elim0`. -/
theorem sphereZeroTangentDiffeomorph_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = 0 + 1)] (m : ℕ∞ω) :
    sphereZeroTangentDiffeomorph (E := E) m =
      sphereSkewTangentDiffeomorph (A := Fin.elim0)
        (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) :=
  (rfl)

@[simp]
theorem sphereZeroTangentDiffeomorph_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 0 + 1)] (m : ℕ∞ω)
    (p : TangentBundle (𝓡 0) (sphere (0 : E) 1)) :
    sphereZeroTangentDiffeomorph m p = (p.proj, 0) :=
  Prod.ext (by simp [sphereZeroTangentDiffeomorph_def]) (Subsingleton.elim _ _)

@[simp]
theorem sphereZeroTangentDiffeomorph_symm_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 0 + 1)] (m : ℕ∞ω)
    (x : sphere (0 : E) 1) (y : EuclideanSpace ℝ (Fin 0)) :
    (sphereZeroTangentDiffeomorph m).symm (x, y) = ⟨x, 0⟩ := by
  simp [sphereZeroTangentDiffeomorph_def]

/-- *Clifford–Hurwitz tangent frames on $`S^0`, $`S^1`, $`S^3`, and $`S^7`.* For
$`n \in \{0, 1, 3, 7\}` and any regularity {lean}`m : ℕ∞ω` (in particular $`\infty` and $`\omega`),
the unit sphere {lean}`sphere (0 : E) 1` of any $`(n + 1)`-dimensional real inner product space
{lean}`E` admits {lean}`n` global $`C^m` tangent vector fields that are orthonormal in the round
metric at every point. -/
theorem exists_orthonormal_contMDiff_sphere_tangentFrame
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] (m : ℕ∞ω) (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    ∃ v : Fin n → (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x,
      (∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) m
        (fun x ↦ (⟨x, v i x⟩ : TangentBundle (𝓡 n) (sphere (0 : E) 1)))) ∧
      ∀ x, Orthonormal ℝ (fun i ↦ v i x) := by
  obtain ⟨A, hskew, hsq, hanti⟩ := exists_skew_sq_neg_id_anticommute_clm
    hn (Fact.out (p := finrank ℝ E = n + 1))
  exact ⟨fun i ↦ (A i).sphereSkewField (hskew i),
    fun i ↦ (A i).contMDiff_sphereSkewField (hskew i),
    orthonormal_sphereSkewField hskew hsq hanti⟩

/-- For $`n \in \{0, 1, 3, 7\}` and any regularity {lean}`m : ℕ∞ω`, the tangent bundle of
{lean}`sphere (0 : E) 1` is $`C^m` diffeomorphic to
{lean}`sphere (0 : E) 1 × EuclideanSpace ℝ (Fin n)`. -/
theorem nonempty_sphere_tangentBundle_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] (m : ℕ∞ω) (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    Nonempty (TangentBundle (𝓡 n) (sphere (0 : E) 1)
      ≃ₘ^m⟮(𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        (𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      sphere (0 : E) 1 × EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨A, hskew, hsq, hanti⟩ := exists_skew_sq_neg_id_anticommute_clm
    hn (Fact.out (p := finrank ℝ E = n + 1))
  exact ⟨sphereSkewTangentDiffeomorph hskew hsq hanti⟩

/-- For $`n \in \{0, 1, 3, 7\}` and any regularity {lean}`m : ℕ∞ω`, the tangent bundle of
{lean}`sphere (0 : E) 1` admits a global linear norm-preserving {name}`Bundle.Trivialization` in its
$`C^m` maximal atlas. -/
theorem exists_sphere_tangentBundle_trivialization_mem_maximalAtlas
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] (m : ℕ∞ω) (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    ∃ (e : Trivialization (EuclideanSpace ℝ (Fin n))
        (π (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : sphere (0 : E) 1 → Type _))),
      e.IsLinear ℝ ∧ e.baseSet = univ ∧
      (∀ (x : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) x), ‖(e ⟨x, v⟩).2‖ = ‖v‖) ∧
      e.toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear (sphere (0 : E) 1) (EuclideanSpace ℝ (Fin n))
          (𝓡 n) m).maximalAtlas (TangentBundle (𝓡 n) (sphere (0 : E) 1)) := by
  obtain ⟨A, hskew, hsq, hanti⟩ := exists_skew_sq_neg_id_anticommute_clm
    hn (Fact.out (p := finrank ℝ E = n + 1))
  let c := EuclideanSpace.basisFun (Fin n) ℝ
  let d : ∀ x : sphere (0 : E) 1, OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x) :=
    sphereSkewOrthonormalBasis hskew hsq hanti
  have hd : ∀ i : Fin n, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) m
      (fun x : sphere (0 : E) 1 ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x (d x i)) :=
    fun i ↦ by simpa only [d, sphereSkewOrthonormalBasis_apply] using
      (A i).contMDiff_sphereSkewField (m := m) (hskew i)
  have hcont : ∀ i : Fin n, Continuous fun b : (univ : Set (sphere (0 : E) 1)) ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (b : sphere (0 : E) 1) (d b.val i) :=
    fun i ↦ (hd i).continuous.comp continuous_subtypeVal
  refine ⟨c.bundleTrivialization (E := TangentSpace (𝓡 n)) isOpen_univ (fun b ↦ d b.val) hcont,
    inferInstance, c.bundleTrivialization_baseSet (E := TangentSpace (𝓡 n)) isOpen_univ _ hcont,
    fun x v ↦ ?_,
    c.bundleTrivialization_univ_mem_maximalAtlas (E := TangentSpace (𝓡 n)) d hd⟩
  rw [c.bundleTrivialization_univ_apply (n := m) (E := TangentSpace (𝓡 n)) d hd ⟨x, v⟩,
    c.norm_totalSpaceDiffeomorph_snd (n := m) (E := TangentSpace (𝓡 n)) d hd ⟨x, v⟩]

/-- For $`n \in \{0, 1, 3, 7\}` and any regularity {lean}`m : ℕ∞ω`, the tangent bundle of the
standard sphere {lean}`sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` is $`C^m` diffeomorphic to
{lean}`sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × EuclideanSpace ℝ (Fin n)`. -/
theorem nonempty_euclideanSphere_tangentBundle_diffeomorph {n : ℕ} (m : ℕ∞ω)
    (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    Nonempty (TangentBundle (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      ≃ₘ^m⟮(𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)),
        (𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × EuclideanSpace ℝ (Fin n)) := by
  have := finrank_euclideanSpace_fin_succ_fact n
  exact nonempty_sphere_tangentBundle_diffeomorph m hn

/-- *Parallelizability of $`S^0`, $`S^1`, $`S^3`, and $`S^7`.* For $`n \in \{0, 1, 3, 7\}` and any
regularity {lean}`m : ℕ∞ω` (in particular $`\infty` and $`\omega`), the unit sphere
{lean}`sphere (0 : E) 1` of any $`(n + 1)`-dimensional real inner product space {lean}`E` admits
{lean}`n` global $`C^m` tangent vector fields that are linearly independent at every point. -/
theorem exists_linearIndependent_contMDiff_sphere_tangentFrame
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [Fact (finrank ℝ E = n + 1)] (m : ℕ∞ω) (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    ∃ v : Fin n → (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x,
      (∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) m
        (fun x ↦ (⟨x, v i x⟩ : TangentBundle (𝓡 n) (sphere (0 : E) 1)))) ∧
      ∀ x, LinearIndependent ℝ (fun i ↦ v i x) := by
  obtain ⟨v, hv, horth⟩ := exists_orthonormal_contMDiff_sphere_tangentFrame (E := E) m hn
  exact ⟨v, hv, fun x ↦ (horth x).linearIndependent⟩

/-- *Parallelizability of the standard spheres $`S^0`, $`S^1`, $`S^3`, and $`S^7`.* For
$`n \in \{0, 1, 3, 7\}` and any regularity {lean}`m : ℕ∞ω` (in particular $`\infty` and $`\omega`),
the standard sphere {lean}`sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` admits {lean}`n` global
$`C^m` tangent vector fields that are linearly independent at every point. -/
theorem exists_linearIndependent_contMDiff_euclideanSphere_tangentFrame {n : ℕ} (m : ℕ∞ω)
    (hn : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7) :
    ∃ v : Fin n → (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) → TangentSpace (𝓡 n) x,
      (∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) m
        (fun x ↦ (⟨x, v i x⟩ :
          TangentBundle (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))) ∧
      ∀ x, LinearIndependent ℝ (fun i ↦ v i x) := by
  have := finrank_euclideanSpace_fin_succ_fact n
  exact exists_linearIndependent_contMDiff_sphere_tangentFrame m hn

end Parallelizable

section OddSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- *The odd-dimensional spheres carry vector fields that vanish nowhere.* For odd {lean}`n` and any
regularity {lean}`m : ℕ∞ω`, on the unit sphere $`S^n` of an $`(n + 1)`-dimensional real inner
product space the field $`x \mapsto J x`, for an orthogonal complex structure $`J` of the ambient
space, is a $`C^m` tangent field with no zero. -/
theorem exists_contMDiff_sphere_ne_zero (m : ℕ∞ω) (hn : Odd n) :
    ∃ v : (x : sphere (0 : E) 1) → TangentSpace (𝓡 n) x,
      ContMDiff (𝓡 n) (𝓡 n).tangent m
        (fun x ↦ (⟨x, v x⟩ : TangentBundle (𝓡 n) (sphere (0 : E) 1))) ∧ ∀ x, v x ≠ 0 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hE : Even (finrank ℝ E) := by
    rw [(Fact.out : finrank ℝ E = n + 1)]
    exact hn.add_one
  obtain ⟨J, hJ⟩ := AlmostComplexStructure.exists_forall_norm_apply_eq hE
  -- A norm-preserving `J` preserves inner products, hence is skew-symmetric since `J² = -1`.
  have hJi (v w : E) : ⟪J v, J w⟫_ℝ = ⟪v, w⟫_ℝ :=
    (LinearIsometry.mk J.toLinearMap hJ).inner_map_map v w
  let L : E →L[ℝ] E := LinearMap.toContinuousLinearMap J.toLinearMap
  have hLJ (v : E) : L v = J v := by
    rw [LinearMap.coe_toContinuousLinearMap']
  have hL (v w : E) : ⟪L v, w⟫_ℝ = -⟪v, L w⟫_ℝ := by
    rw [hLJ, hLJ, AlmostComplexStructure.inner_apply_left_eq_neg_swap hJi, real_inner_comm]
  -- The field `x ↦ J x` has the length `‖J x‖ = ‖x‖ = 1` of the ambient vector.
  refine ⟨_, L.contMDiff_sphereSkewField hL, fun x hx ↦ ?_⟩
  have h := L.norm_sphereSkewField (n := n) hL x
  rw [hx, norm_zero, hLJ, hJ, norm_eq_of_mem_sphere] at h
  exact zero_ne_one h

end OddSphere

end TauCeti

end
