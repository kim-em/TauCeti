/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Grassmannian
public import TauCeti.Topology.Grassmannian.StarProjection.OrthogonalLines
import scripts.DocRoles

set_option doc.verso true

/-!
# The full flag manifold as a regular coadjoint orbit of $`U(n)`

Identify $`\mathfrak{u}(n)^*` with the Hermitian matrices by the trace pairing
$`\langle H, X\rangle = -i tr(H X)` ({name}`TauCeti.unitaryTracePairing`). Record the full flag
manifold of $`\mathbb{C}^n`, that is {forward_lean}`EuclideanSpace ℂ ι` by its unitary model: the
orthogonal decompositions $`\mathbb{C}^n = \bigoplus_i L_i` into lines indexed by $`\iota`
({forward_lean}`Euclidean.grassmannian.orthogonalLines ℂ (EuclideanSpace ℂ ι) ι`), each line
$`L_i` given by its orthogonal projector $`\Pi_i`. For {forward_lean}`ι = Fin n` these are the
complete flags $`V_1 \subset \cdots \subset V_n = \mathbb{C}^n`, with
$`V_k = L_0 \oplus \cdots \oplus L_{k-1}`.

For real weights $`s : \iota \to \mathbb{R}`, the Hermitian matrix $`\sum_i s_i \Pi_i` has
eigenvalue $`s_i` on $`L_i`, and gives the covector

$`\mu_s(L) = \sum_i s_i \langle \Pi_i, \cdot\rangle = \langle \sum_i s_i \Pi_i, \cdot\rangle`

on $`\mathfrak{u}(n)` ({forward}`Euclidean.grassmannian.orthogonalLines.unitaryCovector` applied to
$`s`), the sum of the covectors {name}`Euclidean.grassmannian.unitaryCovector` of the lines weighted
by $`s`; it is defined on all families of lines, and studied on the orthogonal decompositions. This
file shows that $`\mu_s` maps the flag manifold onto the coadjoint orbit of
$`\langle\operatorname{diag}(s), \cdot\rangle`, bijectively when the weights are pairwise distinct,
that is, when the orbit is regular.

* *Equivariance.* A unitary matrix $`A` moves $`\Pi_i` to $`A \Pi_i A^H`, so
  $`\mu_s(A \cdot L) = \operatorname{Ad}^*_A \mu_s(L)`
  ({forward}`Euclidean.grassmannian.orthogonalLines.unitaryCovector_smul`).
* *The orbit.* The decomposition into the coordinate lines $`\mathbb{C} e_i` has the covector
  $`\langle\operatorname{diag}(s), \cdot\rangle`
  ({forward}`Euclidean.grassmannian.orthogonalLines.unitaryCovector_spanLine_single`). Since the
  unitary group acts transitively on orthogonal decompositions into lines
  ({name}`Euclidean.grassmannian.exists_unitary_smul_eq_of_mem_orthogonalLines`), the image of
  $`\mu_s` is the coadjoint orbit of $`\langle\operatorname{diag}(s), \cdot\rangle`
  ({forward}`Euclidean.grassmannian.orthogonalLines.image_unitaryCovector`), for all weights $`s`.
* *Injectivity.* For pairwise distinct weights, $`L_j` is the $`s_j`-eigenspace of
  $`\sum_i s_i \Pi_i`, so $`\mu_s` is injective on the flag manifold
  ({forward}`Euclidean.grassmannian.orthogonalLines.injOn_unitaryCovector`), and the coadjoint
  stabilizer of $`\mu_s(L)` is the stabilizer of the decomposition $`L`
  ({forward (full := Euclidean.grassmannian.orthogonalLines.mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff)}`orthogonalLines.mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff`,
  in the namespace {name}`Euclidean.grassmannian`).

So for pairwise distinct weights, $`\mu_s` is a bijection of the full flag manifold onto the regular
coadjoint orbit of $`\langle\operatorname{diag}(s), \cdot\rangle`
({forward}`Euclidean.grassmannian.orthogonalLines.bijOn_unitaryCovector`), whose tangent model
$`\mathfrak{u}(n)/\mathfrak{u}(n)_{\mu}` has real dimension $`n(n - 1)`, twice the number of
positive roots
({name}`TauCeti.finrank_quotient_lieAnnihilator_unitaryTorusDualInclusion_of_injective`). For
$`U(3)` and $`s = (1, 0, -1)` this is the six-dimensional orbit of
$`\langle\operatorname{diag}(1, 0, -1), \cdot\rangle`. The singular orbits of
$`\langle\operatorname{diag}(1_s), \cdot\rangle` for a subset $`s` are the Grassmannians of
{module}`TauCeti.Geometry.Symplectic.Coadjoint.Grassmannian`.

* *The torus moment map.* Restricted to the Lie algebra of the diagonal torus, $`\mu_s(L)` is the
  weighted sum $`\sum_i s_i \operatorname{diag}(\Pi_i)` of the projector diagonals of the lines
  ({forward}`Euclidean.grassmannian.orthogonalLines.unitaryTorusRestriction_unitaryCovector`), and
  by Kostant's theorem for $`U(n)` the image of the flag manifold is the permutohedron, the convex
  hull of the rearrangements of $`s`
  ({forward}`Euclidean.grassmannian.orthogonalLines.image_unitaryTorusRestriction_unitaryCovector`).

A smooth structure on the flag manifold and the Kirillov–Kostant–Souriau form on it are not
treated here.

## Main definitions

* {forward}`Euclidean.grassmannian.orthogonalLines.unitaryCovector` applied to $`s`: the covector
  $`\langle \sum_i s_i \Pi_i, \cdot\rangle` on $`\mathfrak{u}(n)` of a family of lines of
  $`\mathbb{C}^n`.

## Main results

* {forward}`Euclidean.grassmannian.orthogonalLines.unitaryCovector_smul`: $`\mu_s` is coadjoint
  equivariant.
* {forward}`Euclidean.grassmannian.orthogonalLines.image_unitaryCovector`: the image of the flag
  manifold under $`\mu_s` is the coadjoint orbit of $`\langle\operatorname{diag}(s), \cdot\rangle`.
* {forward}`Euclidean.grassmannian.orthogonalLines.injOn_unitaryCovector`,
  {forward}`Euclidean.grassmannian.orthogonalLines.bijOn_unitaryCovector`: for pairwise distinct
  weights, $`\mu_s` is a bijection of the flag manifold onto the coadjoint orbit of
  $`\langle\operatorname{diag}(s), \cdot\rangle`.
* {forward (full := Euclidean.grassmannian.orthogonalLines.mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff)}`orthogonalLines.mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff`,
  in the namespace {name}`Euclidean.grassmannian`: the coadjoint stabilizer of $`\mu_s(L)` is the
  stabilizer of $`L`.
* {forward}`Euclidean.grassmannian.orthogonalLines.image_unitaryTorusRestriction_unitaryCovector`:
  the torus moment image of the flag manifold is the permutohedron.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits of $`U(n)`).
* V. Guillemin and S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26 (flag manifolds as coadjoint orbits of $`U(n)`).
-/

public section

noncomputable section

open Matrix Module Set Submodule TauCeti

namespace Euclidean

namespace grassmannian

namespace orthogonalLines

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covector
$`\mu_s(L) = \sum_i s_i \langle \Pi_i, \cdot\rangle = \langle \sum_i s_i \Pi_i, \cdot\rangle` on
$`\mathfrak{u}(n)` of a family {lean}`L` of lines of $`\mathbb{C}^n`, with projectors $`\Pi_i`, for
real weights {lean}`s`. On the orthogonal decompositions of $`\mathbb{C}^n` into lines, it maps the
full flag manifold onto the coadjoint orbit of $`\langle\operatorname{diag}(s), \cdot\rangle`
({forward}`Euclidean.grassmannian.orthogonalLines.image_unitaryCovector`), injectively for pairwise
distinct weights ({forward}`Euclidean.grassmannian.orthogonalLines.injOn_unitaryCovector`). -/
def unitaryCovector (s : ι → ℝ) (L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1) :
    Module.Dual ℝ (unitaryLieAlgebra ι) :=
  ∑ i, s i • grassmannian.unitaryCovector (L i)

theorem unitaryCovector_def (s : ι → ℝ) (L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1) :
    unitaryCovector s L = ∑ i, s i • grassmannian.unitaryCovector (L i) :=
  (rfl)

/-! ### Equivariance -/

/-- *$`\mu_s` is coadjoint equivariant*: for a unitary matrix {lean}`A`, acting on families of lines
through its unitary operator of $`\mathbb{C}^n`,
$`\mu_s(A \cdot L) = \operatorname{Ad}^*_A \mu_s(L)`. -/
@[simp]
theorem unitaryCovector_smul (s : ι → ℝ) (A : unitaryGroup ι ℂ)
    (L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1) :
    unitaryCovector s (matrixUnitaryContinuousMulEquivEuclidean ι ℂ A • L) =
      unitaryCoadjointRepresentation ι A (unitaryCovector s L) := by
  simp [unitaryCovector_def]

/-! ### The orbit -/

/-- *The coordinate lines have the diagonal covector*: for the decomposition of $`\mathbb{C}^n` into
the coordinate lines $`\mathbb{C} e_i`, $`\sum_i s_i \Pi_i = \operatorname{diag}(s)`, so its
covector $`\mu_s` is $`\langle\operatorname{diag}(s), \cdot\rangle`. -/
theorem unitaryCovector_spanLine_single (s : ι → ℝ) :
    unitaryCovector s (fun i ↦ spanLine ℂ (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.orthonormal_single.ne_zero i)) =
      unitaryTorusDualInclusion ι s := by
  rw [unitaryCovector_def]
  -- The coordinate line of `i` has the covector `⟨diag(1_{i}), ·⟩`.
  have h (i : ι) : grassmannian.unitaryCovector
      (spanLine ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.orthonormal_single.ne_zero i)) =
        unitaryTorusDualInclusion ι (Pi.single i 1) := by
    rw [unitaryCovector_eq_unitaryTorusDualInclusion (s := {i}) (by simp)]
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj]
  simp only [h, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- *The flag manifold maps onto the coadjoint orbit of
$`\langle\operatorname{diag}(s), \cdot\rangle`*: the image of
$`\mu_s(L) = \langle \sum_i s_i \Pi_i, \cdot\rangle` on the orthogonal decompositions of
$`\mathbb{C}^n` into lines is the orbit of $`\langle\operatorname{diag}(s), \cdot\rangle` under the
coadjoint representation of $`U(n)`, since $`\mu_s` is equivariant, sends the coordinate lines to
$`\langle\operatorname{diag}(s), \cdot\rangle`, and $`U(n)` acts transitively on the decompositions.
With {forward}`Euclidean.grassmannian.orthogonalLines.injOn_unitaryCovector`, $`\mu_s` is a
bijection onto this orbit for pairwise distinct weights. -/
theorem image_unitaryCovector (s : ι → ℝ) :
    unitaryCovector s '' (orthogonalLines ℂ (EuclideanSpace ℂ ι) ι) =
      range fun A : unitaryGroup ι ℂ ↦
        unitaryCoadjointRepresentation ι A (unitaryTorusDualInclusion ι s) := by
  set L₀ : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1 := fun i ↦
    spanLine ℂ (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.orthonormal_single.ne_zero i)
  have hL₀ : L₀ ∈ orthogonalLines ℂ (EuclideanSpace ℂ ι) ι :=
    spanLine_mem_orthogonalLines EuclideanSpace.orthonormal_single
  have hμ₀ : unitaryCovector s L₀ = unitaryTorusDualInclusion ι s :=
    unitaryCovector_spanLine_single s
  ext ν
  constructor
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨u, rfl⟩ := exists_unitary_smul_eq_of_mem_orthogonalLines (by simp) hL₀ hL
    refine ⟨(matrixUnitaryContinuousMulEquivEuclidean ι ℂ).symm u, ?_⟩
    rw [← hμ₀]
    dsimp only
    rw [← unitaryCovector_smul, ContinuousMulEquiv.apply_symm_apply]
  · rintro ⟨A, rfl⟩
    exact ⟨_, SubMulAction.smul_mem _ _ hL₀, by rw [unitaryCovector_smul, hμ₀]⟩

/-! ### Injectivity -/

/-- Two families of lines with the same covector $`\mu_s` have the same operator
$`\sum_i s_i \Pi_i`. -/
private theorem sum_smul_eq_of_unitaryCovector_eq {s : ι → ℝ}
    {L L' : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1}
    (h : unitaryCovector s L = unitaryCovector s L') :
    ∑ i, (s i : ℂ) • (L i : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) =
      ∑ i, (s i : ℂ) • (L' i : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := by
  -- `μ_s(L)` is the trace pairing with the Hermitian matrix of `∑ᵢ sᵢ Πᵢ`, and the trace pairing
  -- is injective.
  simp only [unitaryCovector_def, grassmannian.unitaryCovector_def, ← map_smul, ← map_sum] at h
  have h' := congrArg Subtype.val (unitaryTracePairing_injective h)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
  have h'' := congrArg (toEuclideanCLM (n := ι) (𝕜 := ℂ)) h'
  simp only [map_sum, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
    StarAlgEquiv.apply_symm_apply] at h''
  exact h''

/-- *$`\mu_s` is injective on the flag manifold for pairwise distinct weights*: the line $`L_j` of
an orthogonal decomposition is the $`s_j`-eigenspace of $`\sum_i s_i \Pi_i`, which the trace pairing
recovers from $`\mu_s(L)`. -/
theorem injOn_unitaryCovector {s : ι → ℝ} (hs : Function.Injective s) :
    InjOn (unitaryCovector s) (orthogonalLines ℂ (EuclideanSpace ℂ ι) ι) := fun _ hL _ hL' h ↦
  eq_of_sum_smul_eq_sum_smul (by simp) hL hL' (Complex.ofReal_injective.comp hs)
    (sum_smul_eq_of_unitaryCovector_eq h)

/-- *The full flag manifold is the regular coadjoint orbit of
$`\langle\operatorname{diag}(s), \cdot\rangle`*: for pairwise distinct weights, $`\mu_s` is a
bijection of the orthogonal decompositions of $`\mathbb{C}^n` into lines onto the coadjoint orbit of
$`\langle\operatorname{diag}(s), \cdot\rangle`. -/
theorem bijOn_unitaryCovector {s : ι → ℝ} (hs : Function.Injective s) :
    BijOn (unitaryCovector s) (orthogonalLines ℂ (EuclideanSpace ℂ ι) ι)
      (range fun A : unitaryGroup ι ℂ ↦
        unitaryCoadjointRepresentation ι A (unitaryTorusDualInclusion ι s)) :=
  image_unitaryCovector s ▸ (injOn_unitaryCovector hs).bijOn_image

/-- *The coadjoint stabilizer of $`\mu_s(L)` is the stabilizer of {lean}`L`* for an orthogonal
decomposition {lean}`L` of $`\mathbb{C}^n` into lines and pairwise distinct weights: since $`\mu_s`
is injective and equivariant, a unitary matrix fixes the covector $`\mu_s(L)` exactly when its
unitary operator fixes each line of {lean}`L`. -/
theorem mem_stabilizer_unitaryCoadjointRepresentation_unitaryCovector_iff {s : ι → ℝ}
    (hs : Function.Injective s) {L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1}
    (hL : L ∈ orthogonalLines ℂ (EuclideanSpace ℂ ι) ι) {A : unitaryGroup ι ℂ} :
    A ∈ (unitaryCoadjointRepresentation ι).stabilizer (unitaryCovector s L) ↔
      matrixUnitaryContinuousMulEquivEuclidean ι ℂ A • L = L := by
  rw [Representation.mem_stabilizer, ← unitaryCovector_smul]
  exact (injOn_unitaryCovector hs).eq_iff (SubMulAction.smul_mem _ _ hL) hL

/-! ### The torus moment map and the permutohedron -/

/-- *The torus moment map of a family of lines*: the restriction of
$`\mu_s(L) = \langle \sum_i s_i \Pi_i, \cdot\rangle` to the Lie algebra of the diagonal torus is
$`\sum_i s_i \operatorname{diag}(\Pi_i)`, the weighted sum of the projector diagonals of the lines.
-/
@[simp]
theorem unitaryTorusRestriction_unitaryCovector (s : ι → ℝ)
    (L : ι → grassmannian ℂ (EuclideanSpace ℂ ι) 1) :
    unitaryTorusRestriction ι (unitaryCovector s L) =
      ∑ i, s i • (L i : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι).range.projectorDiagonal := by
  simp [unitaryCovector_def]

/-- *The torus moment image of the flag manifold is the permutohedron*: the restrictions of the
covectors $`\mu_s(L)` of the orthogonal decompositions of $`\mathbb{C}^n` into lines to the Lie
algebra of the diagonal torus form the convex hull of the rearrangements of {lean}`s`. This is
Kostant's convexity theorem for $`U(n)` on the coadjoint orbit of
$`\langle\operatorname{diag}(s), \cdot\rangle`, read through
{name}`Euclidean.grassmannian.orthogonalLines.image_unitaryCovector`. -/
theorem image_unitaryTorusRestriction_unitaryCovector (s : ι → ℝ) :
    (fun L ↦ unitaryTorusRestriction ι (unitaryCovector s L)) ''
        (orthogonalLines ℂ (EuclideanSpace ℂ ι) ι) =
      convexHull ℝ (range fun σ : Equiv.Perm ι ↦ s ∘ σ) := by
  rw [← range_unitaryTorusRestriction_unitaryCoadjointRepresentation_unitaryTorusDualInclusion,
    ← image_image (unitaryTorusRestriction ι), image_unitaryCovector, ← range_comp,
    Function.comp_def]

end orthogonalLines

end grassmannian

end Euclidean
