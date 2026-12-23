/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary
public import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn
public import TauCeti.Analysis.Matrix.UnitaryGroup.Weyl
import TauCeti.LinearAlgebra.Matrix.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Kostant's convexity theorem for the coadjoint orbits of $`U(n)`

Let $`T \subseteq U(n)` be the diagonal torus ({name}`TauCeti.unitaryTorus`). Its Lie algebra
$`\mathfrak{t} \subseteq \mathfrak{u}(n)` consists of the diagonal skew-Hermitian matrices
$`i \operatorname{diag}(\theta)`, $`\theta \in \mathbb{R}^n` ({forward}`TauCeti.unitaryTorusLieMap`,
{forward}`TauCeti.mem_range_unitaryTorusLieMap_iff`). We use these angular coordinates $`\theta`,
for which $`\theta \mapsto \operatorname{diag}(e^{i \theta_1}, \ldots, e^{i \theta_n})` parametrizes
$`T` with period $`2\pi` in each coordinate. Restriction of covectors from $`\mathfrak{u}(n)` to
$`\mathfrak{t}`, read in these coordinates, is the linear map
$`pr_{\mathfrak{t}}^* : \mathfrak{u}(n)^* \to \mathbb{R}^n`,
$`(pr_{\mathfrak{t}}^* \nu)_k = \nu (i E_{kk})` ({forward}`TauCeti.unitaryTorusRestriction`), so
that $`\nu(i \operatorname{diag}(\theta)) = \sum_k \theta_k (pr_{\mathfrak{t}}^* \nu)_k`
({forward}`TauCeti.apply_unitaryTorusLieMap`). Since the inclusion of a coadjoint orbit into
$`\mathfrak{u}(n)^*` is the moment map of the coadjoint action, its composite with
$`pr_{\mathfrak{t}}^*` is the moment map of the action of $`T` on the orbit.

Under the trace pairing $`\langle H, X\rangle = -i tr(H X)` of
{module}`TauCeti.Algebra.Lie.Unitary`, which identifies $`\mathfrak{u}(n)^*` with the Hermitian
matrices, the restriction to the torus is the *diagonal*:
$`pr_{\mathfrak{t}}^* \langle H, \cdot\rangle = (H_{11}, \ldots, H_{nn})`
({forward}`TauCeti.unitaryTorusRestriction_unitaryTracePairing`). Since the coadjoint action is
unitary conjugation, the image of the coadjoint orbit through $`\langle H, \cdot\rangle` under the
torus moment map is the set of diagonals of the matrices $`U H U^H`, which the Schur–Horn theorem
({name}`Matrix.IsHermitian.range_re_diag_unitary_mul_mul_star`) identifies with the permutohedron of
the eigenvalues of $`H`
({forward}`TauCeti.range_unitaryTorusRestriction_unitaryCoadjointRepresentation`).

This is *Kostant's convexity theorem* for $`K = U(n)`. The covectors on $`\mathfrak{u}(n)` fixed by
the torus are exactly the $`\langle\operatorname{diag}(s), \cdot\rangle` for real $`s`
({forward}`TauCeti.mem_range_unitaryTorusDualInclusion_iff`), and $`pr_{\mathfrak{t}}^*` is a left
inverse of $`s \mapsto \langle\operatorname{diag}(s), \cdot\rangle`
({forward}`TauCeti.unitaryTorusRestriction_unitaryTorusDualInclusion`): this is the embedding of
$`\mathfrak{t}^*` into $`\mathfrak{u}(n)^*` as the torus-fixed covectors
({forward}`TauCeti.unitaryTorusDualInclusion`). The Weyl group $`N(T) / T` is the symmetric group
({module}`TauCeti.Analysis.Matrix.UnitaryGroup.Weyl`), and for
$`\nu = \langle\operatorname{diag}(s), \cdot\rangle` the torus restrictions of its translates by the
normalizer $`N(T)` are exactly the rearrangements of $`s`
({forward}`TauCeti.unitaryTorusRestriction_image_normalizer_unitaryTorus`). So for
$`\nu \in \mathfrak{t}^*`

$`pr_{\mathfrak{t}}^*(K \cdot \nu) = \operatorname{conv}(W \cdot \nu)`

({forward}`TauCeti.range_unitaryTorusRestriction_unitaryCoadjointRepresentation_unitaryTorusDualInclusion`
and, with the normalizer itself,
{forward}`TauCeti.range_unitaryTorusRestriction_eq_convexHull_image_normalizer`). Repeated entries
of $`s` are allowed: they give smaller orbits with the same description. The statements about the
normalizer are made for the index type {forward_lean}`Fin n`, on which the Weyl group of $`U(n)` is
computed.

## Main definitions

* {forward_lean}`TauCeti.unitaryTorusLieMap ι`: the map
  $`\theta \mapsto i \operatorname{diag}(\theta)` onto the Lie algebra of the diagonal torus.
* {forward_lean}`TauCeti.unitaryTorusRestriction ι`: the restriction
  $`pr_{\mathfrak{t}}^* : \mathfrak{u}(n)^* \to \mathbb{R}^n` of covectors to the Lie algebra of the
  diagonal torus, in the coordinates $`\theta`.
* {forward_lean}`TauCeti.unitaryTorusDualInclusion ι`: the inclusion
  $`s \mapsto \langle\operatorname{diag}(s), \cdot\rangle` of $`\mathfrak{t}^*` into
  $`\mathfrak{u}(n)^*`.

## Main results

* {forward}`TauCeti.unitaryTorusRestriction_unitaryTracePairing`: the torus restriction of
  $`\langle H, \cdot\rangle` is the diagonal of $`H`.
* {forward}`TauCeti.range_unitaryTorusRestriction_unitaryCoadjointRepresentation`: the torus moment
  image of the coadjoint orbit through $`\langle H, \cdot\rangle` is the permutohedron of the
  eigenvalues of $`H`.
* {forward}`TauCeti.mem_range_unitaryTorusDualInclusion_iff`: the torus-fixed covectors are
  $`\mathfrak{t}^*`.
* {forward}`TauCeti.unitaryTorusRestriction_image_normalizer_unitaryTorus`: the Weyl orbit of
  $`s \in \mathfrak{t}^*` is the set of rearrangements of $`s`.
* {forward}`TauCeti.range_unitaryTorusRestriction_eq_convexHull_image_normalizer`: Kostant's theorem
  $`pr_{\mathfrak{t}}^*(K \cdot \nu) = \operatorname{conv}(pr_{\mathfrak{t}}^*(N(T) \cdot \nu))` for
  $`\nu \in \mathfrak{t}^*`.

## References

* B. Kostant, _On convexity, the Weyl group and the Iwasawa decomposition_, Ann. Sci. École Norm.
  Sup. (4) *6* (1973), 413–455, Theorem 8.2 (the linear convexity theorem).
* M. F. Atiyah, _Convexity and commuting Hamiltonians_, Bull. London Math. Soc. *14* (1982),
  1–15, §1 (the Schur–Horn theorem as the convexity theorem for $`U(n)`).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer (2001), §27.
-/

public section

noncomputable section

open Matrix Module Complex

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The Lie algebra of the diagonal torus -/

/-- $`i \operatorname{diag}(\theta)` is skew-Hermitian. -/
theorem diagonal_I_mul_mem_unitaryLieAlgebra (θ : ι → ℝ) :
    diagonal (fun k => I * θ k) ∈ unitaryLieAlgebra ι := by
  rw [mem_unitaryLieAlgebra_iff, diagonal_conjTranspose, diagonal_neg]
  congr 1
  ext k
  simp

variable (ι) in
/-- The map $`\theta \mapsto i \operatorname{diag}(\theta)` from $`\mathbb{R}^n` onto the Lie
algebra $`\mathfrak{t}` of the diagonal torus of $`U(n)`, the diagonal skew-Hermitian matrices
({forward}`TauCeti.mem_range_unitaryTorusLieMap_iff`). -/
def unitaryTorusLieMap : (ι → ℝ) →ₗ[ℝ] unitaryLieAlgebra ι where
  toFun θ := ⟨diagonal (fun k => I * θ k), diagonal_I_mul_mem_unitaryLieAlgebra θ⟩
  map_add' θ θ' := Subtype.ext (by simp [mul_add])
  map_smul' c θ := Subtype.ext (by
    ext i j
    by_cases h : i = j <;> simp [h, Complex.real_smul, mul_left_comm])

@[simp]
theorem coe_unitaryTorusLieMap_apply (θ : ι → ℝ) :
    (unitaryTorusLieMap ι θ : Matrix ι ι ℂ) = diagonal fun k => I * θ k :=
  (rfl)

/-- The constant $`i \operatorname{diag}(s, \ldots, s)` is the scalar matrix $`i s \cdot 1`. -/
theorem coe_unitaryTorusLieMap_const (s : ℝ) :
    (unitaryTorusLieMap ι (fun _ => s) : Matrix ι ι ℂ) = ((s : ℂ) * I) • 1 := by
  rw [coe_unitaryTorusLieMap_apply, smul_one_eq_diagonal, mul_comm]

/-- The skew-Hermitian matrix $`i \operatorname{diag}(\theta)` acts on $`y \in \mathbb{C}^n` by
$`y \mapsto (i \theta_k y_k)_k`. -/
theorem toEuclideanCLM_unitaryTorusLieMap (θ : ι → ℝ) (y : EuclideanSpace ℂ ι) :
    toEuclideanCLM (𝕜 := ℂ) (unitaryTorusLieMap ι θ : Matrix ι ι ℂ) y =
      WithLp.toLp 2 fun k => (θ k : ℂ) * I * y k := by
  ext k
  rw [toEuclideanCLM_apply_apply, coe_unitaryTorusLieMap_apply,
    Finset.sum_eq_single k (fun l _ hl => by simp [diagonal_apply_ne _ hl.symm]) (by simp)]
  simp [mul_comm I]

/-- *The Lie algebra of the diagonal torus is the diagonal part of $`\mathfrak{u}(n)`*: an element
of $`\mathfrak{u}(n)` is of the form $`i \operatorname{diag}(\theta)` exactly when it is a diagonal
matrix. -/
theorem mem_range_unitaryTorusLieMap_iff {X : unitaryLieAlgebra ι} :
    X ∈ LinearMap.range (unitaryTorusLieMap ι) ↔ (X : Matrix ι ι ℂ).IsDiag := by
  refine ⟨fun ⟨θ, hθ⟩ => hθ ▸ isDiag_diagonal _, fun hX => ⟨fun k => ((X : Matrix ι ι ℂ) k k).im,
    Subtype.ext ?_⟩⟩
  rw [coe_unitaryTorusLieMap_apply, ← hX.diagonal_diag]
  congr 1
  ext k
  apply Complex.ext <;> simp

/-- The Lie algebra of the diagonal torus is abelian. -/
@[simp]
theorem lie_unitaryTorusLieMap_unitaryTorusLieMap (θ φ : ι → ℝ) :
    ⁅unitaryTorusLieMap ι θ, unitaryTorusLieMap ι φ⁆ = 0 :=
  Subtype.ext (by simp [Ring.lie_def, diagonal_mul_diagonal, mul_comm, mul_left_comm])

/-- The angular coordinates $`\theta` of $`i \operatorname{diag}(\theta)` are determined by the
matrix. -/
theorem unitaryTorusLieMap_injective : Function.Injective (unitaryTorusLieMap ι) :=
  fun θ φ h ↦ funext fun k ↦ by
    simpa [coe_unitaryTorusLieMap_apply] using
      congrArg (fun X : unitaryLieAlgebra ι ↦ ((X : Matrix ι ι ℂ) k k).im) h

/-- *Permutation matrices permute the diagonal of the torus Lie algebra*: for the matrix
$`\operatorname{permutationUnitary}(\sigma)` of $`\sigma^{-1}`, conjugation sends
$`i \operatorname{diag}(s)` to $`i \operatorname{diag}(s \circ \sigma^{-1})`. -/
@[simp]
theorem unitaryAdjointRepresentation_permutationUnitary_unitaryTorusLieMap (σ : Equiv.Perm ι)
    (s : ι → ℝ) :
    unitaryAdjointRepresentation ι (permutationUnitary σ) (unitaryTorusLieMap ι s) =
      unitaryTorusLieMap ι (s ∘ ⇑σ⁻¹) := by
  refine Subtype.ext ?_
  ext k l
  rw [coe_unitaryAdjointRepresentation_apply]
  simp only [Matrix.mul_apply, Matrix.star_apply, coe_permutationUnitary_apply,
    coe_unitaryTorusLieMap_apply, Matrix.diagonal_apply]
  by_cases hkl : k = l
  · simp [hkl, apply_ite star]
  · simp [hkl, Ne.symm hkl, apply_ite star]

/-! ### Restriction of covectors to the torus -/

variable (ι) in
/-- The *restriction of covectors to the Lie algebra of the diagonal torus*, read in the coordinates
$`\theta` of $`i \operatorname{diag}(\theta)`: $`(pr_{\mathfrak{t}}^* \nu)_k = \nu (i E_{kk})`, so
that $`\nu(i \operatorname{diag}(\theta)) = \sum_k \theta_k (pr_{\mathfrak{t}}^* \nu)_k`
({forward}`TauCeti.apply_unitaryTorusLieMap`). On a coadjoint orbit it is the moment map of the
action of the diagonal torus. -/
def unitaryTorusRestriction : Dual ℝ (unitaryLieAlgebra ι) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun k => LinearMap.applyₗ (unitaryTorusLieMap ι (Pi.single k 1))

theorem unitaryTorusRestriction_apply (ν : Dual ℝ (unitaryLieAlgebra ι)) (k : ι) :
    unitaryTorusRestriction ι ν k = ν (unitaryTorusLieMap ι (Pi.single k 1)) :=
  (rfl)

/-- $`pr_{\mathfrak{t}}^* \nu` is the covector $`\theta \mapsto \nu(i \operatorname{diag}(\theta))`
on $`\mathfrak{t}` in the coordinates {lean}`θ`:
$`\nu(i \operatorname{diag}(\theta)) = \sum_k \theta_k (pr_{\mathfrak{t}}^* \nu)_k`. -/
theorem apply_unitaryTorusLieMap (ν : Dual ℝ (unitaryLieAlgebra ι)) (θ : ι → ℝ) :
    ν (unitaryTorusLieMap ι θ) = ∑ k, θ k * unitaryTorusRestriction ι ν k := by
  conv_lhs => rw [← Finset.univ_sum_single θ]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show Pi.single k (θ k) = θ k • Pi.single k (1 : ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one],
    map_smul, map_smul, smul_eq_mul, unitaryTorusRestriction_apply]

/-- *The torus restriction of $`\langle H, \cdot\rangle` is the diagonal of {lean}`H`*: under the
trace pairing $`\langle H, X\rangle = -i tr(H X)`, the moment map of the diagonal torus reads off
the diagonal entries. -/
@[simp]
theorem unitaryTorusRestriction_unitaryTracePairing (H : selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) :
    unitaryTorusRestriction ι (unitaryTracePairing ι H) = fun k => ((H : Matrix ι ι ℂ) k k).re := by
  ext k
  have h := ofReal_unitaryTracePairing_apply H (unitaryTorusLieMap ι (Pi.single k 1))
  rw [coe_unitaryTorusLieMap_apply, neg_I_mul_trace_mul_diagonal_I_mul] at h
  rw [unitaryTorusRestriction_apply, ← ofReal_re (unitaryTracePairing ι H _), h]
  simp [Pi.single_apply]

/-! ### The torus-fixed covectors -/

variable (ι) in
/-- The *inclusion $`\mathfrak{t}^* \to \mathfrak{u}(n)^*`* sending $`s` to the covector
$`\langle\operatorname{diag}(s), \cdot\rangle` of the real diagonal matrix
$`\operatorname{diag}(s)`. Its image is the set of covectors fixed by the diagonal torus
({forward}`TauCeti.mem_range_unitaryTorusDualInclusion_iff`), and the torus restriction is a left
inverse ({forward}`TauCeti.unitaryTorusRestriction_unitaryTorusDualInclusion`). -/
def unitaryTorusDualInclusion : (ι → ℝ) →ₗ[ℝ] Dual ℝ (unitaryLieAlgebra ι) where
  toFun s := unitaryTracePairing ι ⟨diagonal fun k => (s k : ℂ),
    (isHermitian_diagonal_iff.mpr fun k => conj_ofReal (s k)).isSelfAdjoint⟩
  map_add' s s' := by
    rw [← map_add]
    congr 1
    exact Subtype.ext (by simp)
  map_smul' c s := by
    rw [← map_smul]
    congr 1
    exact Subtype.ext (by ext i j; by_cases h : i = j <;> simp [h])

theorem unitaryTorusDualInclusion_apply (s : ι → ℝ) :
    unitaryTorusDualInclusion ι s =
      unitaryTracePairing ι ⟨diagonal fun k => (s k : ℂ),
        (isHermitian_diagonal_iff.mpr fun k => conj_ofReal (s k)).isSelfAdjoint⟩ :=
  (rfl)

/-- *The covector $`\langle\operatorname{diag}(s), \cdot\rangle` in matrix entries*:
$`\langle\operatorname{diag}(s), X\rangle = \sum_a s_a \operatorname{Im} X_{aa}`. -/
theorem unitaryTorusDualInclusion_apply_apply (s : ι → ℝ) (X : unitaryLieAlgebra ι) :
    unitaryTorusDualInclusion ι s X = ∑ a, s a * ((X : Matrix ι ι ℂ) a a).im := by
  rw [unitaryTorusDualInclusion_apply, unitaryTracePairing_apply, trace]
  simp [diagonal_mul, Finset.mul_sum, Complex.re_sum]

/-- *The torus restriction is a left inverse of the inclusion of $`\mathfrak{t}^*`*: the restriction
of $`\langle\operatorname{diag}(s), \cdot\rangle` to the Lie algebra of the diagonal torus is
{lean}`s`. -/
@[simp]
theorem unitaryTorusRestriction_unitaryTorusDualInclusion (s : ι → ℝ) :
    unitaryTorusRestriction ι (unitaryTorusDualInclusion ι s) = s := by
  rw [unitaryTorusDualInclusion_apply, unitaryTorusRestriction_unitaryTracePairing]
  ext k
  simp

/-- *The covectors fixed by the diagonal torus are $`\mathfrak{t}^*`*: a covector on
$`\mathfrak{u}(n)` is fixed by the coadjoint action of every element of the diagonal torus exactly
when it is $`\langle\operatorname{diag}(s), \cdot\rangle` for a real tuple $`s`. -/
theorem mem_range_unitaryTorusDualInclusion_iff {ν : Dual ℝ (unitaryLieAlgebra ι)} :
    ν ∈ LinearMap.range (unitaryTorusDualInclusion ι) ↔
      ∀ t ∈ unitaryTorus ι, unitaryCoadjointRepresentation ι t ν = ν := by
  constructor
  · rintro ⟨s, rfl⟩ t ht
    obtain ⟨z, rfl⟩ := mem_unitaryTorus_iff_exists_unitaryTorusHom.mp ht
    rw [unitaryTorusDualInclusion_apply, ← Representation.mem_stabilizer,
      mem_stabilizer_unitaryCoadjointRepresentation_unitaryTracePairing_iff]
    simp only [coe_unitaryTorusHom, diagonal_mul_diagonal, mul_comm]
  · intro h
    obtain ⟨H, rfl⟩ := (unitaryTracePairingEquiv ι).surjective ν
    rw [unitaryTracePairingEquiv_apply] at h ⊢
    have hH : (H : Matrix ι ι ℂ).IsHermitian := (H.property : IsSelfAdjoint
        (H : Matrix ι ι ℂ)).isHermitian
    have hdiag : (H : Matrix ι ι ℂ).IsDiag := isDiag_of_forall_commute_unitaryTorusHom fun z =>
      mem_stabilizer_unitaryCoadjointRepresentation_unitaryTracePairing_iff.mp
        (Representation.mem_stabilizer.mpr (h _ (unitaryTorusHom_mem_unitaryTorus z)))
    refine ⟨fun k => ((H : Matrix ι ι ℂ) k k).re, ?_⟩
    rw [unitaryTorusDualInclusion_apply]
    congr 1
    -- The diagonal entries of a Hermitian matrix are real.
    exact Subtype.ext <| (congrArg diagonal (funext hH.coe_re_apply_self)).trans hdiag.diagonal_diag

/-- *The covector $`\langle1, \cdot\rangle` is coadjoint invariant*:
$`\langle\operatorname{diag}(1, \ldots, 1), X\rangle = -i \operatorname{tr} X` is fixed by the
coadjoint action of every unitary matrix, since $`U 1 U^H = 1`. -/
@[simp]
theorem unitaryCoadjointRepresentation_unitaryTorusDualInclusion_one (U : unitaryGroup ι ℂ) :
    unitaryCoadjointRepresentation ι U (unitaryTorusDualInclusion ι 1) =
      unitaryTorusDualInclusion ι 1 := by
  rw [unitaryTorusDualInclusion_apply, unitaryCoadjointRepresentation_unitaryTracePairing]
  congr 1
  exact Subtype.ext (by simp)

/-- *The torus moment map on a coadjoint orbit through $`\mathfrak{t}^*`*: the restriction to the
torus of $`\operatorname{Ad}^*_U \langle\operatorname{diag}(s), \cdot\rangle` is the tuple of
averages $`\sum_i |U_{ki}|^2 s_i` of {lean}`s`, with the doubly stochastic weights $`|U_{ki}|^2`. -/
theorem unitaryTorusRestriction_unitaryCoadjointRepresentation_unitaryTorusDualInclusion
    (U : unitaryGroup ι ℂ) (s : ι → ℝ) :
    unitaryTorusRestriction ι (unitaryCoadjointRepresentation ι U (unitaryTorusDualInclusion ι s)) =
      fun k => ∑ i, ‖(U : Matrix ι ι ℂ) k i‖ ^ 2 * s i := by
  rw [unitaryTorusDualInclusion_apply, unitaryCoadjointRepresentation_unitaryTracePairing,
    unitaryTorusRestriction_unitaryTracePairing]
  ext k
  exact re_mul_diagonal_mul_star_apply_self (U : Matrix ι ι ℂ) s k

/-! ### Kostant's convexity theorem for $`U(n)` -/

/-- *The torus moment image of a coadjoint orbit of $`U(n)` is a permutohedron.* For a Hermitian
matrix {lean}`H`, the restrictions to the Lie algebra of the diagonal torus of the covectors in the
coadjoint orbit through $`\langle H, \cdot\rangle` form the convex hull of the rearrangements of the
eigenvalues of {lean}`H`. This is the Schur–Horn theorem, read through the trace pairing. -/
theorem range_unitaryTorusRestriction_unitaryCoadjointRepresentation {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    Set.range (fun U : unitaryGroup ι ℂ => unitaryTorusRestriction ι
        (unitaryCoadjointRepresentation ι U (unitaryTracePairing ι ⟨H, hH.isSelfAdjoint⟩))) =
      convexHull ℝ (Set.range fun σ : Equiv.Perm ι => hH.eigenvalues ∘ σ) := by
  rw [← hH.range_re_diag_unitary_mul_mul_star (𝕜 := ℂ)]
  simp_rw [unitaryCoadjointRepresentation_unitaryTracePairing,
    unitaryTorusRestriction_unitaryTracePairing, RCLike.re_to_complex, Unitary.coe_star]

/-- *Kostant's convexity theorem for $`U(n)`, permutohedron form.* For
$`\nu = \langle\operatorname{diag}(s), \cdot\rangle \in \mathfrak{t}^*`, the torus moment image of
the coadjoint orbit through $`\nu` is the convex hull of the rearrangements of {lean}`s`. -/
theorem range_unitaryTorusRestriction_unitaryCoadjointRepresentation_unitaryTorusDualInclusion
    (s : ι → ℝ) :
    Set.range (fun U : unitaryGroup ι ℂ => unitaryTorusRestriction ι
        (unitaryCoadjointRepresentation ι U (unitaryTorusDualInclusion ι s))) =
      convexHull ℝ (Set.range fun σ : Equiv.Perm ι => s ∘ σ) := by
  rw [← range_re_diag_unitary_mul_diagonal_mul_star (𝕜 := ℂ)]
  simp_rw [unitaryTorusDualInclusion_apply, unitaryCoadjointRepresentation_unitaryTracePairing,
    unitaryTorusRestriction_unitaryTracePairing, RCLike.re_to_complex, Unitary.coe_star,
    RCLike.ofReal_eq_complex_ofReal]

section Weyl

variable {n : ℕ}

/-- *The Weyl group orbit of a covector in $`\mathfrak{t}^*`.* For
$`\nu = \langle\operatorname{diag}(s), \cdot\rangle`, the torus restrictions of the translates
$`\operatorname{Ad}^*_g \nu` by the elements $`g` of the normalizer of the diagonal torus are
exactly the rearrangements of {lean}`s`: the Weyl group $`N(T) / T` acts on $`\mathfrak{t}^*` by
permuting coordinates. -/
theorem unitaryTorusRestriction_image_normalizer_unitaryTorus (s : Fin n → ℝ) :
    (fun g => unitaryTorusRestriction (Fin n)
        (unitaryCoadjointRepresentation (Fin n) g (unitaryTorusDualInclusion (Fin n) s))) ''
        (Subgroup.normalizer (unitaryTorus (Fin n) : Set (unitaryGroup (Fin n) ℂ))) =
      Set.range fun σ : Equiv.Perm (Fin n) => s ∘ σ := by
  -- The torus restriction of `Ad*_g ν` for `g = diag(z) P` with `P` the matrix of `σ⁻¹`.
  have key (z : Fin n → Circle) (σ : Equiv.Perm (Fin n)) :
      unitaryTorusRestriction (Fin n) (unitaryCoadjointRepresentation (Fin n)
        (unitaryTorusHom (Fin n) z * permutationUnitary σ) (unitaryTorusDualInclusion (Fin n) s)) =
        s ∘ ⇑σ⁻¹ := by
    rw [unitaryTorusRestriction_unitaryCoadjointRepresentation_unitaryTorusDualInclusion]
    ext k
    simp [coe_unitaryTorusHom_mul_permutationUnitary_apply, apply_ite]
  ext d
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨z, σ, rfl⟩ := mem_normalizer_unitaryTorus_iff.mp hg
    exact ⟨σ⁻¹, (key z σ).symm⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨permutationUnitary σ⁻¹, permutationUnitary_mem_normalizer σ⁻¹, ?_⟩
    have h := key 1 σ⁻¹
    rwa [map_one, one_mul, inv_inv] at h

/-- *Kostant's convexity theorem for $`U(n)`.* For
$`\nu = \langle\operatorname{diag}(s), \cdot\rangle \in \mathfrak{t}^*`, the image of the coadjoint
orbit $`K \cdot \nu` under the restriction to the Lie algebra of the diagonal torus is the convex
hull of the restrictions of the Weyl translates of $`\nu`, that is of its translates by the
normalizer of the torus:
$`pr_{\mathfrak{t}}^*(K \cdot \nu) = \operatorname{conv}(pr_{\mathfrak{t}}^*(N(T) \cdot \nu))`. -/
theorem range_unitaryTorusRestriction_eq_convexHull_image_normalizer (s : Fin n → ℝ) :
    Set.range (fun U : unitaryGroup (Fin n) ℂ => unitaryTorusRestriction (Fin n)
        (unitaryCoadjointRepresentation (Fin n) U (unitaryTorusDualInclusion (Fin n) s))) =
      convexHull ℝ ((fun g => unitaryTorusRestriction (Fin n)
        (unitaryCoadjointRepresentation (Fin n) g (unitaryTorusDualInclusion (Fin n) s))) ''
          (Subgroup.normalizer (unitaryTorus (Fin n) : Set (unitaryGroup (Fin n) ℂ)))) := by
  rw [unitaryTorusRestriction_image_normalizer_unitaryTorus,
    range_unitaryTorusRestriction_unitaryCoadjointRepresentation_unitaryTorusDualInclusion]

end Weyl

end TauCeti
