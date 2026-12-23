/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.DiagonalSum
public import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan
public import TauCeti.Analysis.Normed.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Fan dominance and the ideal inequalities

For linear maps $`A, C : E \to F` over $`\Bbbk` between finite-dimensional inner product spaces,
this file proves that $`A` lies in the convex hull of the two-sided unitary orbit $`\{U C V\}` of
$`C` exactly when every Ky Fan sum of $`A` is at most the corresponding Ky Fan sum of $`C`:

  $`A \in \operatorname{conv}\{U C V\} \iff \forall k,\ \sigma_0(A) + \cdots + \sigma_{k-1}(A) \le \sigma_0(C) + \cdots + \sigma_{k-1}(C)`.

Every unitarily invariant seminorm is bounded on that hull by its value at $`C`, so this gives
*Fan dominance*: if the Ky Fan sums of $`A` are dominated by those of $`C`, then $`N A \le N C` for
every unitarily invariant seminorm $`N`. A single family of Ky Fan estimates thus yields the
corresponding estimates in the operator, Frobenius, Ky Fan and nuclear norms at once.

The hard direction reduces to the transfer descent for weak majorization
({name}`TauCeti.IsSymmetricConvex.mem_of_prefixSum_le`). With $`p = \min(\dim E, \dim F)`, write
$`C = \sum_i \sigma_i(C)\, w_i \otimes v_i` over orthonormal families $`(v_i)_{i < p}` and
$`(w_i)_{i < p}` ({name}`LinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne`). The
tuples $`x : \operatorname{Fin}(p) \to \mathbb{R}` with $`\sum_i x_i\, w_i \otimes v_i` in the hull
form a symmetric convex set: permuting or changing the sign of the coordinates of $`x` amounts to
permuting or changing the sign of the vectors $`w_i` and $`v_i`, which is realized by unitaries of
$`F` and $`E`. This set contains the singular values of $`C`, so it contains those of $`A`, which
are weakly majorized by them; and $`A` itself is a unitary multiple of
$`\sum_i \sigma_i(A)\, w_i \otimes v_i`.

Consequences follow. If $`\|B x\| \le c \|A x\|` for every $`x`, then
$`\sigma_i(B) \le c \sigma_i(A)`, so Fan dominance gives the *pointwise comparison*
$`N B \le c N A`. Taking $`B = C A` gives the *ideal inequalities* $`N (C A) \le \|C\| N A` and,
through adjoints, $`N (A C) \le \|C\| N A`. Applied to the inverse of a map $`C` bounded below by
$`c > 0`, they give the reverse inequalities $`c N A \le N (C A)` and $`c N A \le N (A C)`. For a
symmetric right factor $`C` and a map $`A` vanishing on $`T^\perp`, the right ideal inequalities
only need the bounds on $`C` along $`T`, since $`(A C)^\dagger = C A^\dagger` and $`A^\dagger` takes
values in $`T`.

## Main results

* {forward}`LinearMap.mem_twoSidedUnitaryOrbitHull_iff_kyFanSum_le`: the orbit-hull characterization
  of Ky Fan domination.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.map_le_of_kyFanSum_le`: Fan dominance.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.map_le_mul_of_norm_apply_le`,
  {forward}`TauCeti.UnitarilyInvariantSeminorm.mul_map_le_of_mul_norm_apply_le`: the pointwise
  comparison and its reverse.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.map_comp_le_left`,
  {forward}`TauCeti.UnitarilyInvariantSeminorm.map_comp_le_right`: the ideal inequalities.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_comp_left`,
  {forward}`TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_comp_right`: the reverse ideal
  inequalities for factors bounded below.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.map_comp_le_right_of_isSymmetric`,
  {forward}`TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_comp_right_of_isSymmetric`: the right
  ideal inequalities for a symmetric factor bounded, or bounded below, on a subspace.

## References

* K. Fan, *Maximum properties and inequalities for the eigenvalues of completely continuous
  operators*, Proc. Nat. Acad. Sci. U.S.A. *37* (1951), 760–766.
* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer, 1997, Theorem IV.2.2
  (Fan dominance) and Proposition IV.2.4 (ideal inequalities).
* L. Mirsky, _Symmetric gauge functions and unitarily invariant norms_, Quart. J. Math. Oxford
  Ser. (2) *11* (1960), 50–59.
-/

public section

open Module InnerProductSpace

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- *Orbit-hull characterization of Ky Fan domination.* A map {lean}`A` lies in the convex hull of
the two-sided unitary orbit of {lean}`C` exactly when every Ky Fan sum of {lean}`A` is at most the
corresponding Ky Fan sum of {lean}`C`. -/
theorem mem_twoSidedUnitaryOrbitHull_iff_kyFanSum_le {A C : E →ₗ[𝕜] F} :
    A ∈ C.twoSidedUnitaryOrbitHull ↔ ∀ k, A.kyFanSum k ≤ C.kyFanSum k := by
  constructor
  · -- Each Ky Fan sum is a unitarily invariant seminorm.
    intro hA k
    simpa only [TauCeti.UnitarilyInvariantSeminorm.kyFan_apply] using
      (TauCeti.UnitarilyInvariantSeminorm.kyFan 𝕜 E F k).map_le_of_mem_twoSidedUnitaryOrbitHull hA
  · intro h
    classical
    obtain ⟨vA, wA, hvA, hwA, hA⟩ := A.exists_orthonormal_eq_sum_singularValues_smul_rankOne
    obtain ⟨vC, wC, hvC, hwC, hC⟩ := C.exists_orthonormal_eq_sum_singularValues_smul_rankOne
    replace hA : A = diagonalSum 𝕜 vA wA fun i ↦ A.singularValues i := by
      simpa only [diagonalSum_def] using hA
    replace hC : C = diagonalSum 𝕜 vC wC fun i ↦ C.singularValues i := by
      simpa only [diagonalSum_def] using hC
    -- The coefficient tuples `x` whose diagonal sum over `(vC, wC)` lies in the hull form a
    -- symmetric convex set.
    let K : Set (Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → ℝ) :=
      {x | diagonalSum 𝕜 vC wC x ∈ C.twoSidedUnitaryOrbitHull}
    have horbit {v : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → E}
        {w : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → F} (hv : Orthonormal 𝕜 v)
        (hw : Orthonormal 𝕜 w) {x} (hx : x ∈ K) :
        diagonalSum 𝕜 v w x ∈ C.twoSidedUnitaryOrbitHull := by
      obtain ⟨U, V, hUV⟩ :=
        mem_twoSidedUnitaryOrbit.mp (diagonalSum_mem_twoSidedUnitaryOrbit hvC hv hwC hw x)
      rw [← hUV]
      exact linearIsometryEquiv_comp_comp_mem_twoSidedUnitaryOrbitHull hx U V
    have hK : TauCeti.IsSymmetricConvex K := by
      refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun π x hx ↦ ?_, fun x hx i ↦ ?_⟩
      · simpa only [K, Set.mem_ofPred_eq, diagonalSum_add_smul] using
          smul_add_smul_mem_twoSidedUnitaryOrbitHull hx hy ha hb hab
      · simpa only [K, Set.mem_ofPred_eq, diagonalSum_comp_perm] using
          horbit (hvC.comp _ π.symm.injective) (hwC.comp _ π.symm.injective) hx
      · have hw : Orthonormal 𝕜 (Function.update wC i (-wC i)) :=
          hwC.orthonormal_of_forall_eq_or_eq_neg fun j ↦ by
            rcases eq_or_ne j i with rfl | hj
            · simp
            · simp [Function.update_of_ne hj]
        simpa only [K, Set.mem_ofPred_eq, diagonalSum_update_neg] using horbit hvC hw hx
    have hCK : (fun i : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) ↦ C.singularValues i) ∈ K := by
      simp only [K, Set.mem_ofPred_eq, ← hC, self_mem_twoSidedUnitaryOrbitHull]
    -- The singular values of `A` are weakly majorized by those of `C`, so they lie in `K`.
    have hAK : (fun i : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) ↦ A.singularValues i) ∈ K :=
      hK.mem_of_prefixSum_le hCK (fun _ _ hij ↦ A.singularValues_antitone hij)
        (fun _ ↦ A.singularValues_nonneg _) fun k ↦ by
          simpa only [TauCeti.prefixSum_eq_sum_range, kyFanSum_def] using h _
    rw [hA]
    exact horbit hvA hwA hAK

end LinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- *Fan dominance.* If every Ky Fan sum of {lean}`A` is at most the corresponding Ky Fan sum of
{lean}`C`, then {lean}`N A ≤ N C` for every unitarily invariant seminorm {lean}`N`. -/
theorem map_le_of_kyFanSum_le (N : UnitarilyInvariantSeminorm 𝕜 E F) {A C : E →ₗ[𝕜] F}
    (h : ∀ k, A.kyFanSum k ≤ C.kyFanSum k) : N A ≤ N C :=
  N.map_le_of_mem_twoSidedUnitaryOrbitHull
    (LinearMap.mem_twoSidedUnitaryOrbitHull_iff_kyFanSum_le.mpr h)

/-! ### Pointwise comparison -/

/-- *Pointwise comparison.* If $`\|B x\| \le c \cdot \|A x\|` for every $`x`, then
{lean}`N B ≤ c * N A` for every unitarily invariant seminorm {lean}`N`. -/
theorem map_le_mul_of_norm_apply_le (N : UnitarilyInvariantSeminorm 𝕜 E F) {A B : E →ₗ[𝕜] F}
    {c : ℝ} (h : ∀ x, ‖B x‖ ≤ c * ‖A x‖) : N B ≤ c * N A := by
  rcases lt_or_ge c 0 with hc | hc
  · -- A negative constant forces `A = 0` and `B = 0`.
    have hA : A = 0 := LinearMap.ext fun x ↦ norm_le_zero_iff.mp <|
      nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (h x)) hc
    have hB : B = 0 := LinearMap.ext fun x ↦ norm_le_zero_iff.mp <| by simpa [hA] using h x
    simp [hA, hB]
  calc N B ≤ N ((c : 𝕜) • A) := N.map_le_of_kyFanSum_le fun k ↦ by
        simp only [LinearMap.kyFanSum_def, LinearMap.singularValues_smul, RCLike.norm_ofReal,
          abs_of_nonneg hc, smul_apply, smul_eq_mul]
        exact Finset.sum_le_sum fun i _ ↦ LinearMap.singularValues_le_mul_of_norm_apply_le h i
    _ = c * N A := by rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg hc]

/-- *Reverse pointwise comparison.* If $`c \cdot \|A x\| \le \|B x\|` for every $`x`, then
{lean}`c * N A ≤ N B` for every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_le_of_mul_norm_apply_le (N : UnitarilyInvariantSeminorm 𝕜 E F) {A B : E →ₗ[𝕜] F}
    {c : ℝ} (h : ∀ x, c * ‖A x‖ ≤ ‖B x‖) : c * N A ≤ N B := by
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (apply_nonneg _ _)).trans (apply_nonneg _ _)
  rw [← le_inv_mul_iff₀ hc]
  exact N.map_le_mul_of_norm_apply_le fun x ↦ (le_inv_mul_iff₀ hc).mpr (h x)

/-! ### Ideal inequalities -/

/-- *Ideal inequality, left factor.* If $`\|C y\| \le c \cdot \|y\|` for every $`y` (for $`c \ge 0`:
if {lean}`C` has operator norm at most {lean}`c`), then $`N(C(A)) \le c \cdot N(A)` for every
unitarily invariant seminorm {lean}`N`. -/
theorem map_comp_le_left (N : UnitarilyInvariantSeminorm 𝕜 E F) (C : F →ₗ[𝕜] F) (A : E →ₗ[𝕜] F)
    {c : ℝ} (hC : ∀ y, ‖C y‖ ≤ c * ‖y‖) : N (C ∘ₗ A) ≤ c * N A :=
  N.map_le_mul_of_norm_apply_le fun x ↦ hC (A x)

/-- *Ideal inequality, right factor.* If $`\|C x\| \le c \cdot \|x\|` for every $`x` (for
$`c \ge 0`: if {lean}`C` has operator norm at most {lean}`c`), then $`N(A(C)) \le c \cdot N(A)` for
every unitarily invariant seminorm {lean}`N`. -/
theorem map_comp_le_right (N : UnitarilyInvariantSeminorm 𝕜 E F) (A : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] E)
    {c : ℝ} (hC : ∀ x, ‖C x‖ ≤ c * ‖x‖) : N (A ∘ₗ C) ≤ c * N A := by
  rcases lt_or_ge c 0 with hc | hc
  · -- A negative constant forces `E = 0`.
    have hE (x : E) : x = 0 := norm_le_zero_iff.mp <|
      nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (hC x)) hc
    have hA : A = 0 := LinearMap.ext fun x ↦ by simp [hE x]
    simp [hA]
  -- Pass to adjoints, where `C†` is a left factor with the same bound.
  have h := N.compAdjoint.map_comp_le_left (LinearMap.adjoint C) (LinearMap.adjoint A)
    (LinearMap.norm_adjoint_apply_le hc hC)
  rwa [compAdjoint_apply, compAdjoint_apply, ← LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
    LinearMap.adjoint_adjoint] at h

/-- *Reverse ideal inequality, left factor.* If $`c \cdot \|y\| \le \|C y\|` for every $`y`, then
$`c \cdot N(A) \le N(C(A))` for every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_le_map_comp_left (N : UnitarilyInvariantSeminorm 𝕜 E F) (C : F →ₗ[𝕜] F)
    (A : E →ₗ[𝕜] F) {c : ℝ} (hC : ∀ y, c * ‖y‖ ≤ ‖C y‖) : c * N A ≤ N (C ∘ₗ A) :=
  N.mul_map_le_of_mul_norm_apply_le fun x ↦ hC (A x)

/-- *Reverse ideal inequality, right factor.* If $`c \cdot \|x\| \le \|C x\|` for every $`x`, then
$`c \cdot N(A) \le N(A(C))` for every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_le_map_comp_right (N : UnitarilyInvariantSeminorm 𝕜 E F) (A : E →ₗ[𝕜] F)
    (C : E →ₗ[𝕜] E) {c : ℝ} (hC : ∀ x, c * ‖x‖ ≤ ‖C x‖) : c * N A ≤ N (A ∘ₗ C) := by
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (apply_nonneg _ _)).trans (apply_nonneg _ _)
  -- `A = (A C) C⁻¹` and `C⁻¹` has operator norm at most `c⁻¹`.
  obtain ⟨G, hCG, -, hG⟩ := LinearMap.exists_comp_eq_id_of_mul_norm_le hc hC
  have h := N.map_comp_le_right (A ∘ₗ C) G hG
  rw [LinearMap.comp_assoc, hCG, LinearMap.comp_id] at h
  rwa [le_inv_mul_iff₀ hc] at h

/-! ### Ideal inequalities for a symmetric right factor bounded on a subspace -/

/-- For symmetric {lean}`C`, the adjoint seminorm of {lean}`C ∘ₗ LinearMap.adjoint A` is the
seminorm of {lean}`A ∘ₗ C`, since $`(A C)^\dagger = C A^\dagger`. -/
private theorem compAdjoint_comp_adjoint_of_isSymmetric (N : UnitarilyInvariantSeminorm 𝕜 E F)
    (A : E →ₗ[𝕜] F) {C : E →ₗ[𝕜] E} (hC : C.IsSymmetric) :
    N.compAdjoint (C ∘ₗ LinearMap.adjoint A) = N (A ∘ₗ C) := by
  rw [compAdjoint_apply, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, hC.adjoint_eq]

/-- *Ideal inequality, symmetric right factor bounded on a subspace.* If {lean}`A` vanishes on
{lean}`Tᗮ`, {lean}`C` is symmetric, and $`\|C x\| \le c \cdot \|x\|` for every $`x \in T`, then
$`N(A(C)) \le c \cdot N(A)` for every unitarily invariant seminorm {lean}`N`. -/
theorem map_comp_le_right_of_isSymmetric (N : UnitarilyInvariantSeminorm 𝕜 E F) {A : E →ₗ[𝕜] F}
    {C : E →ₗ[𝕜] E} (hC : C.IsSymmetric) {T : Submodule 𝕜 E} (hA : ∀ x ∈ Tᗮ, A x = 0) {c : ℝ}
    (hCT : ∀ x ∈ T, ‖C x‖ ≤ c * ‖x‖) : N (A ∘ₗ C) ≤ c * N A := by
  -- Pass to adjoints: `(A C)† = C A†`, and `A†` takes values in `T`.
  have h := N.compAdjoint.map_le_mul_of_norm_apply_le (A := LinearMap.adjoint A)
    (B := C ∘ₗ LinearMap.adjoint A) fun y ↦
      hCT _ (LinearMap.adjoint_apply_mem_of_forall_mem_orthogonal hA y)
  rwa [compAdjoint_comp_adjoint_of_isSymmetric N A hC, compAdjoint_apply,
    LinearMap.adjoint_adjoint] at h

/-- *Reverse ideal inequality, symmetric right factor bounded below on a subspace.* If {lean}`A`
vanishes on {lean}`Tᗮ`, {lean}`C` is symmetric, and $`c \cdot \|x\| \le \|C x\|` for every
$`x \in T`, then $`c \cdot N(A) \le N(A(C))` for every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_le_map_comp_right_of_isSymmetric (N : UnitarilyInvariantSeminorm 𝕜 E F)
    {A : E →ₗ[𝕜] F} {C : E →ₗ[𝕜] E} (hC : C.IsSymmetric) {T : Submodule 𝕜 E}
    (hA : ∀ x ∈ Tᗮ, A x = 0) {c : ℝ} (hCT : ∀ x ∈ T, c * ‖x‖ ≤ ‖C x‖) :
    c * N A ≤ N (A ∘ₗ C) := by
  -- Pass to adjoints: `(A C)† = C A†`, and `A†` takes values in `T`.
  have h := N.compAdjoint.mul_map_le_of_mul_norm_apply_le (A := LinearMap.adjoint A)
    (B := C ∘ₗ LinearMap.adjoint A) fun y ↦
      hCT _ (LinearMap.adjoint_apply_mem_of_forall_mem_orthogonal hA y)
  rwa [compAdjoint_comp_adjoint_of_isSymmetric N A hC, compAdjoint_apply,
    LinearMap.adjoint_adjoint] at h

end TauCeti.UnitarilyInvariantSeminorm
