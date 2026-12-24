/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.Diagonal
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary
public import TauCeti.Topology.Grassmannian.StarProjection.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Grassmannians as coadjoint orbits of $`U(n)`

Identify $`\mathfrak{u}(n)^*` with the Hermitian matrices by the trace pairing
$`\langle H, X\rangle = -i tr(H X)` ({name}`TauCeti.unitaryTracePairing`). Record a $`k`-plane $`V`
of $`\mathbb{C}^n = \operatorname{EuclideanSpace}(\mathbb{C}, \iota)` by its orthogonal projector
$`\Pi_V`, a point of the Grassmannian $`G(\mathbb{C}^n, k)` in projection form
({name}`Euclidean.grassmannian` applied to $`\mathbb{C}`, $`\mathbb{C}^n` and $`k`). The matrix of
$`\Pi_V` in the standard basis is Hermitian, so it gives the covector

$`\mu(V) = \langle\Pi_V, \cdot\rangle : X \mapsto -i tr(\Pi_V X)`

on $`\mathfrak{u}(n)` ({forward}`Euclidean.grassmannian.unitaryCovector`). This is the inclusion
moment map of the coadjoint orbit of rank-$`k` projectors. This file shows that $`\mu` identifies
$`G(\mathbb{C}^n, k)` with that orbit. For lines, the corresponding statement on the projective
space $`\mathbb{CP}^{n-1}` is in
{module -checked}`TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace`.

* *Injectivity and equivariance.* A plane is determined by its projector, so $`\mu` is injective
  ({forward}`Euclidean.grassmannian.unitaryCovector_injective`). A unitary matrix $`A` moves
  $`\Pi_V` to $`A \Pi_V A^H = \Pi_{A V}`, so $`\mu(A \cdot V) = \operatorname{Ad}^*_A \mu(V)`
  ({forward}`Euclidean.grassmannian.unitaryCovector_smul`), where $`U(n)` acts on
  $`G(\mathbb{C}^n, k)` through the unitary operators of $`\mathbb{C}^n`
  ({name}`TauCeti.matrixUnitaryContinuousMulEquivEuclidean`).
* *The orbit.* The coordinate plane spanned by the $`e_i` with $`i \in s` has the diagonal projector
  $`\operatorname{diag}(1_s)`
  ({forward}`Euclidean.grassmannian.unitaryCovector_eq_unitaryTorusDualInclusion`). Since the
  unitary group acts transitively on $`G(\mathbb{C}^n, k)`
  ({name}`Euclidean.grassmannian.exists_unitary_smul_eq`), the image of $`\mu` on
  $`G(\mathbb{C}^n, |s|)` is the coadjoint orbit of $`\langle\operatorname{diag}(1_s), \cdot\rangle`
  ({forward}`Euclidean.grassmannian.range_unitaryCovector`). The coadjoint stabilizer of $`\mu(V)`
  is the stabilizer of $`V`
  ({forward}`Euclidean.grassmannian.mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff`),
  and the tangent model $`\mathfrak{u}(n)/\mathfrak{u}(n)_{\mu}` of the orbit has real dimension
  $`2 k (n - k)`
  ({name}`TauCeti.finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_indicator`), the
  dimension of the Grassmannian of $`k`-planes in $`\mathbb{C}^n`.
* *Complements.* Passing to the orthogonal complement $`\Pi_{V^\perp} = 1 - \Pi_V` subtracts the
  covector from the invariant covector $`\langle1, \cdot\rangle`
  ({forward}`Euclidean.grassmannian.unitaryCovector_grassmannianOrthogonalHomeomorph`). So the
  affine map $`\nu \mapsto \langle1, \cdot\rangle - \nu` intertwines the covectors of $`k`-planes
  and of their complementary $`(n - k)`-planes; for $`\mathbb{C}^3` it relates the planes to the
  lines.
* *The torus moment map.* Restricted to the Lie algebra of the diagonal torus, $`\mu(V)` is the
  diagonal of $`\Pi_V`, the projector diagonal {name}`Submodule.projectorDiagonal`
  ({forward}`Euclidean.grassmannian.unitaryTorusRestriction_unitaryCovector`). By Kostant's theorem
  for $`U(n)`, the image of the Grassmannian $`G(\mathbb{C}^n, |s|)` under the projector diagonal is
  the convex hull of the rearrangements of the indicator of $`s`
  ({forward}`Euclidean.grassmannian.range_projectorDiagonal_range_eq_convexHull`): the hypersimplex
  spanned by the indicators of the $`|s|`-element subsets of the index set.

A smooth structure on $`G(\mathbb{C}^n, k)` and the comparison of the Kirillov–Kostant–Souriau form
with a Fubini–Study form are not treated here.

## Main definitions

* {forward}`Euclidean.grassmannian.unitaryCovector`: the covector $`\langle\Pi_V, \cdot\rangle` on
  $`\mathfrak{u}(n)` of a point of $`G(\mathbb{C}^n, k)`.

## Main results

* {forward}`Euclidean.grassmannian.unitaryCovector_injective`: $`\mu` is injective.
* {forward}`Euclidean.grassmannian.unitaryCovector_smul`: $`\mu` is coadjoint equivariant.
* {forward}`Euclidean.grassmannian.range_unitaryCovector`: the image of $`\mu` is the coadjoint
  orbit of $`\langle\operatorname{diag}(1_s), \cdot\rangle`.
* {forward}`Euclidean.grassmannian.mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff`:
  the coadjoint stabilizer of $`\mu(V)` is the stabilizer of $`V`.
* {forward}`Euclidean.grassmannian.range_projectorDiagonal_range_eq_convexHull`: the torus moment
  image of $`G(\mathbb{C}^n, |s|)` is the hypersimplex.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits of $`U(n)`).
* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping_, Invent. Math. 67
  (1982), 491–513 (the projector as the moment map on coadjoint orbits of $`U(n)`).
* I. M. Gelfand, R. M. Goresky, R. D. MacPherson and V. V. Serganova, *Combinatorial geometries,
  convex polyhedra, and Schubert cells*, Adv. Math. 63 (1987), 301–316 (the hypersimplex as the
  moment image of a Grassmannian).
-/

public section

noncomputable section

open Matrix Module Set Submodule TauCeti

namespace Euclidean

namespace grassmannian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The covector $`\mu(V) = \langle\Pi_V, \cdot\rangle`, $`X \mapsto -i tr(\Pi_V X)`, on
$`\mathfrak{u}(n)` of a point $`\Pi_V` of the Grassmannian $`G(\mathbb{C}^n, k)`, where $`\Pi_V` is
read as a Hermitian matrix in the standard basis. It is the inclusion moment map of the coadjoint
orbit of rank-{lean}`k` projectors, onto which it maps $`G(\mathbb{C}^n, k)` bijectively
({forward}`Euclidean.grassmannian.unitaryCovector_injective`,
{forward}`Euclidean.grassmannian.range_unitaryCovector`). -/
def unitaryCovector (P : grassmannian ℂ (EuclideanSpace ℂ ι) k) :
    Module.Dual ℝ (unitaryLieAlgebra ι) :=
  unitaryTracePairing ι ⟨(toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm P,
    (grassmannian.isStarProjection P.property).isSelfAdjoint.map
      (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm⟩

theorem unitaryCovector_def (P : grassmannian ℂ (EuclideanSpace ℂ ι) k) :
    unitaryCovector P = unitaryTracePairing ι ⟨(toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm P,
      (grassmannian.isStarProjection P.property).isSelfAdjoint.map
        (toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm⟩ :=
  (rfl)

/-- The value of $`\mu(V)` on $`X \in \mathfrak{u}(n)` is $`-i tr(\Pi_V X)`, a real number. -/
theorem ofReal_unitaryCovector_apply (P : grassmannian ℂ (EuclideanSpace ℂ ι) k)
    (X : unitaryLieAlgebra ι) :
    (unitaryCovector P X : ℂ) =
      -Complex.I * ((toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm P * (X : Matrix ι ι ℂ)).trace := by
  rw [unitaryCovector_def, ofReal_unitaryTracePairing_apply]

/-! ### Injectivity and equivariance -/

/-- *$`\mu` is injective*: a plane is determined by its orthogonal projector, and the trace pairing
identifies Hermitian matrices with covectors on $`\mathfrak{u}(n)`. -/
theorem unitaryCovector_injective :
    Function.Injective (unitaryCovector (ι := ι) (k := k)) := fun P Q h ↦ by
  rw [unitaryCovector_def, unitaryCovector_def] at h
  have h' := congrArg Subtype.val (unitaryTracePairing_injective h)
  exact Subtype.ext ((toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.injective h')

/-- Two planes have the same covector exactly when they are equal. -/
@[simp]
theorem unitaryCovector_inj {P Q : grassmannian ℂ (EuclideanSpace ℂ ι) k} :
    unitaryCovector P = unitaryCovector Q ↔ P = Q :=
  unitaryCovector_injective.eq_iff

/-- *$`\mu` is coadjoint equivariant*: for a unitary matrix {lean}`A`, acting on
$`G(\mathbb{C}^n, k)` through its unitary operator of $`\mathbb{C}^n`,
$`\mu(A \cdot V) = \operatorname{Ad}^*_A \mu(V)`. The projector onto $`A V` is $`A \Pi_V A^H`. -/
@[simp]
theorem unitaryCovector_smul (A : unitaryGroup ι ℂ) (P : grassmannian ℂ (EuclideanSpace ℂ ι) k) :
    unitaryCovector (matrixUnitaryContinuousMulEquivEuclidean ι ℂ A • P) =
      unitaryCoadjointRepresentation ι A (unitaryCovector P) := by
  rw [unitaryCovector_def, unitaryCovector_def, unitaryCoadjointRepresentation_unitaryTracePairing]
  congr 2
  simp [coe_matrixUnitaryContinuousMulEquivEuclidean, ContinuousLinearMap.star_eq_adjoint,
    adjoint_toEuclideanCLM, star_eq_conjTranspose]

/-- *The coadjoint stabilizer of $`\mu(V)` is the stabilizer of $`V`*: since $`\mu` is injective and
equivariant, a unitary matrix fixes the covector $`\mu(V)` exactly when its unitary operator fixes
the plane $`V`. -/
theorem mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff
    {P : grassmannian ℂ (EuclideanSpace ℂ ι) k} {A : unitaryGroup ι ℂ} :
    A ∈ (unitaryCoadjointRepresentation ι).stabilizer (unitaryCovector P) ↔
      matrixUnitaryContinuousMulEquivEuclidean ι ℂ A • P = P := by
  rw [Representation.mem_stabilizer, ← unitaryCovector_smul, unitaryCovector_inj]

/-! ### The orbit -/

/-- *The coordinate planes have diagonal covectors*: if $`V` is the plane spanned by the standard
basis vectors $`e_i` with $`i \in s`, then $`\Pi_V = \operatorname{diag}(1_s)` and
$`\mu(V) = \langle\operatorname{diag}(1_s), \cdot\rangle`. -/
theorem unitaryCovector_eq_unitaryTorusDualInclusion {s : Set ι}
    {P : grassmannian ℂ (EuclideanSpace ℂ ι) k}
    (hP : (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).range =
      span ℂ ((fun i ↦ EuclideanSpace.single i (1 : ℂ)) '' s)) :
    unitaryCovector P = unitaryTorusDualInclusion ι (s.indicator 1) := by
  set V := span ℂ ((fun i ↦ EuclideanSpace.single i (1 : ℂ)) '' s)
  -- `P` is the orthogonal projection onto `V`.
  have hV : V.starProjection ∈ grassmannian ℂ (EuclideanSpace ℂ ι) k := by
    rw [starProjection_mem_grassmannian_iff, ← hP, grassmannian.finrank_range P.property]
  have hPV : P = ⟨V.starProjection, hV⟩ := ext_range (by rw [hP, range_starProjection])
  subst hPV
  rw [unitaryCovector_def, unitaryTorusDualInclusion_apply]
  congr 1
  refine Subtype.ext ?_
  dsimp only
  ext i j
  rw [ContinuousLinearMap.toEuclideanCLM_symm_apply_single]
  -- `Π_V eⱼ = eⱼ` if `j ∈ s`, since then `eⱼ ∈ V`. Otherwise `eⱼ` is orthogonal to the `eᵢ` with
  -- `i ∈ s`, hence to `V`, and `Π_V eⱼ = 0`.
  have hPj : V.starProjection (EuclideanSpace.single j (1 : ℂ)) =
      s.indicator (EuclideanSpace.single · 1) j := by
    by_cases hj : j ∈ s
    · rw [indicator_of_mem hj, starProjection_eq_self_iff]
      exact subset_span (mem_image_of_mem _ hj)
    · rw [indicator_of_notMem hj, starProjection_apply_eq_zero_iff]
      refine (isOrtho_span.2 ?_ : span ℂ {EuclideanSpace.single j (1 : ℂ)} ⟂ V).le
        (mem_span_singleton_self _)
      rintro _ rfl _ ⟨i, hi, rfl⟩
      simp [EuclideanSpace.inner_single_left, ne_of_mem_of_not_mem hi hj]
  rw [hPj]
  by_cases hj : j ∈ s <;> simp +contextual [Matrix.diagonal_apply, hj]

/-- *$`G(\mathbb{C}^n, |s|)` is the coadjoint orbit of
$`\langle\operatorname{diag}(1_s), \cdot\rangle`*: the image of
$`\mu(V) = \langle\Pi_V, \cdot\rangle` on the Grassmannian of $`|s|`-planes is the orbit of
$`\langle\operatorname{diag}(1_s), \cdot\rangle` under the coadjoint representation of $`U(n)`,
since $`\mu` is equivariant, sends the coordinate plane of {lean}`s` to
$`\langle\operatorname{diag}(1_s), \cdot\rangle`, and $`U(n)` acts transitively on
$`G(\mathbb{C}^n, |s|)`. With {name}`Euclidean.grassmannian.unitaryCovector_injective`, $`\mu` is a
bijection of $`G(\mathbb{C}^n, |s|)` onto this orbit, whose tangent model
$`\mathfrak{u}(n)/\mathfrak{u}(n)_{\mu}` has real dimension $`2 |s| (n - |s|)`
({name}`TauCeti.finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_indicator`). -/
theorem range_unitaryCovector (s : Finset ι) :
    range (unitaryCovector (ι := ι) (k := s.card)) =
      range fun A : unitaryGroup ι ℂ ↦
        unitaryCoadjointRepresentation ι A
          (unitaryTorusDualInclusion ι ((s : Set ι).indicator 1)) := by
  set V := span ℂ ((fun i ↦ EuclideanSpace.single i (1 : ℂ)) '' (s : Set ι))
  -- The coordinate plane of `s` is a base point of the orbit.
  let P₀ : grassmannian ℂ (EuclideanSpace ℂ ι) s.card :=
    ⟨V.starProjection, starProjection_mem_grassmannian_iff.2 (finrank_span_image_single s)⟩
  have hP₀ : unitaryCovector P₀ = unitaryTorusDualInclusion ι ((s : Set ι).indicator 1) :=
    unitaryCovector_eq_unitaryTorusDualInclusion (range_starProjection V)
  ext ν
  constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨u, rfl⟩ := exists_unitary_smul_eq P₀ P
    refine ⟨(matrixUnitaryContinuousMulEquivEuclidean ι ℂ).symm u, ?_⟩
    rw [← hP₀]
    dsimp only
    rw [← unitaryCovector_smul, ContinuousMulEquiv.apply_symm_apply]
  · rintro ⟨A, rfl⟩
    exact ⟨_, by rw [unitaryCovector_smul, hP₀]⟩

/-! ### Orthogonal complements -/

/-- *The covector of the orthogonal complement*: $`\Pi_{V^\perp} = 1 - \Pi_V`, so
$`\mu(V^\perp) = \langle 1, \cdot\rangle - \mu(V)`, where
$`\langle1, \cdot\rangle = \langle\operatorname{diag}(1, \ldots, 1), \cdot\rangle` is fixed by the
coadjoint action. For $`\mathbb{C}^3` this relates the orbit of rank-two projectors, the planes, to
that of rank-one projectors, the lines. -/
@[simp]
theorem unitaryCovector_grassmannianOrthogonalHomeomorph {l : ℕ}
    (hkl : k + l = finrank ℂ (EuclideanSpace ℂ ι)) (P : grassmannian ℂ (EuclideanSpace ℂ ι) k) :
    unitaryCovector (grassmannianOrthogonalHomeomorph hkl P) =
      unitaryTorusDualInclusion ι 1 - unitaryCovector P := by
  rw [unitaryCovector_def, unitaryCovector_def, unitaryTorusDualInclusion_apply, ← map_sub]
  congr 1
  refine Subtype.ext ?_
  simp

/-! ### The torus moment map and the hypersimplex -/

/-- *The torus moment map of a plane is its projector diagonal*: the restriction of
$`\mu(V) = \langle\Pi_V, \cdot\rangle` to the Lie algebra of the diagonal torus is the diagonal
$`(\langle\langle e_i, \Pi_V e_i\rangle\rangle)_i` of $`\Pi_V`, the projector diagonal of $`V`. -/
@[simp]
theorem unitaryTorusRestriction_unitaryCovector (P : grassmannian ℂ (EuclideanSpace ℂ ι) k) :
    unitaryTorusRestriction ι (unitaryCovector P) =
      (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).range.projectorDiagonal := by
  obtain ⟨_, hP⟩ := eq_starProjection_range P.property
  ext i
  rw [unitaryCovector_def, unitaryTorusRestriction_unitaryTracePairing, projectorDiagonal_def,
    ← hP, RCLike.re_to_complex]
  exact congrArg Complex.re (ContinuousLinearMap.toEuclideanCLM_symm_apply_single _ i i)

/-- *The torus moment image of a Grassmannian is a hypersimplex*: the projector diagonals of the
$`|s|`-planes of $`\mathbb{C}^n` form the convex hull of the rearrangements of the indicator of
{lean}`s`, that is, of the indicators of the $`|s|`-element subsets. This is Kostant's convexity
theorem for $`U(n)` on the coadjoint orbit of $`\langle\operatorname{diag}(1_s), \cdot\rangle`, read
through {name}`Euclidean.grassmannian.range_unitaryCovector`. -/
theorem range_projectorDiagonal_range_eq_convexHull (s : Finset ι) :
    range (fun P : grassmannian ℂ (EuclideanSpace ℂ ι) s.card ↦
        (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).range.projectorDiagonal) =
      convexHull ℝ (range fun σ : Equiv.Perm ι ↦ (s : Set ι).indicator 1 ∘ σ) := by
  have h := congrArg (image (unitaryTorusRestriction ι)) (range_unitaryCovector s)
  simp only [← range_comp, Function.comp_def] at h
  rw [← range_unitaryTorusRestriction_unitaryCoadjointRepresentation_unitaryTorusDualInclusion,
    ← h]
  simp_rw [unitaryTorusRestriction_unitaryCovector]

end grassmannian

end Euclidean
