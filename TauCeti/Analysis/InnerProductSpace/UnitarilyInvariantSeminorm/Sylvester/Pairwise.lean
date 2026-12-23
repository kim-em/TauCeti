/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Sylvester.Basic
import TauCeti.Analysis.Fourier.HaagerupZsido.Fourier
import TauCeti.Analysis.Fourier.HaagerupZsido.Mass
import TauCeti.Analysis.InnerProductSpace.Projection.ReducedExtension
import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus
import scripts.DocRoles

set_option doc.verso true

/-!
# The pairwise Sylvester bound in unitarily invariant seminorms

Let $`A` and $`B` be symmetric operators on finite-dimensional inner product spaces $`E` and $`F`,
over $`\mathbb{R}` or $`\mathbb{C}`, and suppose that every eigenvalue of $`A` is at distance at
least $`\delta > 0` from every eigenvalue of $`B`. No ordering or interval structure of the two
spectra is assumed. This file proves that every solution of the Sylvester equation $`A X - X B = C`
satisfies

$`\delta N(X) \le (\pi / 2) N(C)`

for every unitarily invariant seminorm $`N`. The estimate is first proved simultaneously for all Ky
Fan sums, $`\delta K_k(X) \le (\pi / 2) K_k(C)`; equivalently, $`(2 \delta / \pi) X` lies in the
convex hull of the two-sided unitary orbit of $`C`, and Fan dominance turns this into the bound for
every $`N`.

## The integral representation

The constant $`\pi / 2` is the mass $`\int |r| = \pi / 2` of the real Haagerup–Zsidó kernel $`r`,
which inverts the variable outside the unit interval: $`\int r(t) \sin(x t)\, dt = 1 / x` for
$`|x| \ge 1` ({name}`TauCeti.HaagerupZsido.integral_realKernel_mul_sin`). In orthonormal eigenbases
with $`A e_i = \alpha_i e_i` and $`B f_j = \beta_j f_j`, the coefficients of the solution are
$`\langle e_i, X f_j \rangle = \langle e_i, C f_j \rangle / (\alpha_i - \beta_j)`, and
$`|\alpha_i - \beta_j| \ge \delta`, so

$`\langle e_i, X f_j \rangle = \delta^{-1} \int r(t) \sin((\alpha_i - \beta_j) t / \delta) \langle e_i, C f_j \rangle\, dt`.

Expanding $`\sin(a - b) = \sin a \cos b - \cos a \sin b`, for orthonormal families $`(u_l)` and
$`(v_l)` the sum $`\sum_l \langle u_l, X v_l \rangle` becomes $`\delta^{-1} \int r(t) g(t)\, dt`,
where

$`g(t) = \sum_l \left(\langle \sin(t A / \delta) u_l, C \cos(t B / \delta) v_l \rangle - \langle \cos(t A / \delta) u_l, C \sin(t B / \delta) v_l \rangle\right)`

is built from the functional calculi of $`A` and $`B`. Since $`\sin^2 + \cos^2 = 1`, Ky Fan's
maximum principle for pairs of contractions ({name}`LinearMap.norm_sum_inner_add_inner_le_kyFanSum`)
gives $`\|g(t)\| \le K_k(C)` whenever there are at most $`k` vectors in each family, and the
variational characterization of the Ky Fan sums yields $`\delta K_k(X) \le (\pi / 2) K_k(C)`.
Working with the real kernel and the sine and cosine of $`A` and $`B` keeps the argument inside the
scalar field, so no complexification is needed over $`\mathbb{R}`.

## Separation on invariant subspaces

The separation hypothesis may also be restricted to subspaces: if $`S` is invariant under $`A`, $`T`
invariant under $`B`, $`X` takes values in $`S` and vanishes on $`T^\perp`, and the eigenvalues of
$`A` on $`S` are at distance at least $`\delta` from those of $`B` on $`T`, the same bound holds.
Replacing $`A` by $`r` on $`S^\perp` and $`B` by $`-r` on $`T^\perp`, with
$`r = \|A\| + \|B\| + \delta`, changes neither $`A X` nor $`X B`, and the new scalar eigenvalues are
at distance at least $`\delta` from every other eigenvalue, so the bound on the whole spaces applies
to the two reduced extensions. This is the form consumed by the pairwise $`\sin \Theta` theorem,
where $`X` is a product of orthogonal projections.

## Main statements

* {forward}`ContinuousLinearMap.mul_kyFanSum_le_pi_div_two_mul_kyFanSum_sylvester_apply`: under
  pairwise separation by $`\delta`, $`\delta K_k(X) \le (\pi / 2) K_k(A X - X B)` for every $`k`.
* {forward}`ContinuousLinearMap.smul_mem_twoSidedUnitaryOrbitHull_sylvester_apply`: the scaled
  solution $`(2 \delta / \pi) X` lies in the convex hull of the two-sided unitary orbit of
  $`A X - X B`.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.mul_map_le_pi_div_two_mul_map_sylvester_apply`: under
  pairwise separation by $`\delta`, $`\delta N(X) \le (\pi / 2) N(A X - X B)` for every unitarily
  invariant seminorm $`N`.
* {forward}`TauCeti.UnitarilyInvariantSeminorm.mul_map_le_pi_div_two_mul_map_sylvester_apply_of_mem`:
  the same bound with the separation restricted to invariant subspaces $`S` and $`T`, for $`X`
  taking values in $`S` and vanishing on $`T^\perp`.

## References

* R. Bhatia, C. Davis, A. McIntosh, *Perturbation of spectral subspaces and solution of linear
  operator equations*, Linear Algebra Appl. *52/53* (1983), 45–67.
* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer (1997), §VII.2.
* U. Haagerup, L. Zsidó, the extremal kernel attaining the constant $`\pi / 2`; see the account in
  S. Albeverio, K. A. Makarov, A. K. Motovilov, _Graph subspaces and the spectral shift function_,
  Canad. J. Math. *55* (2003), 449–503.
-/

public section

open Module MeasureTheory Finset TauCeti.HaagerupZsido
open scoped InnerProductSpace Real

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {A : E →L[𝕜] E} {B : F →L[𝕜] F} {δ : ℝ}

/-- The phase-twisted coefficient sum of {lean}`C : F →ₗ[𝕜] E` against families $`(u_l)` and
$`(v_l)`, written through the functional calculi of symmetric {lean}`S` and {lean}`T`: with
$`S e_i = \alpha_i e_i` and $`T f_j = \beta_j f_j`, the sum
$`\sum_l \left(\langle \sin(\tau S) u_l, C \cos(\tau T) v_l \rangle + \langle \cos(\tau S) u_l, C (-\sin(\tau T)) v_l \rangle\right)`
is
$`\sum_l \sum_i \sum_j \langle u_l, e_i \rangle \langle e_i, C f_j \rangle \langle f_j, v_l \rangle \sin((\alpha_i - \beta_j) \tau)`.
-/
private theorem sum_inner_cfc_add_inner_cfc {n m p : ℕ} {S : E →ₗ[𝕜] E} {T : F →ₗ[𝕜] F}
    (hS : S.IsSymmetric) (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (hm : finrank 𝕜 F = m)
    (C : F →ₗ[𝕜] E) (u : Fin p → E) (v : Fin p → F) (τ : ℝ) :
    ∑ l, (⟪hS.cfc (fun μ ↦ Real.sin (μ * τ)) (u l),
        C (hT.cfc (fun ν ↦ Real.cos (ν * τ)) (v l))⟫_𝕜 +
      ⟪hS.cfc (fun μ ↦ Real.cos (μ * τ)) (u l),
        C (hT.cfc (fun ν ↦ -Real.sin (ν * τ)) (v l))⟫_𝕜) =
      ∑ l, ∑ i, ∑ j, ⟪u l, hS.eigenvectorBasis hn i⟫_𝕜 *
        ⟪hS.eigenvectorBasis hn i, C (hT.eigenvectorBasis hm j)⟫_𝕜 *
          ⟪hT.eigenvectorBasis hm j, v l⟫_𝕜 *
            (Real.sin ((hS.eigenvalues hn i - hT.eigenvalues hm j) * τ) : 𝕜) := by
  set e := hS.eigenvectorBasis hn
  set f := hT.eigenvectorBasis hm
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← e.sum_sum_inner_mul_inner_mul_inner f C, ← e.sum_sum_inner_mul_inner_mul_inner f C]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  -- Move the functional calculi onto the eigenvectors, where they act by scalars.
  rw [hS.isSymmetric_cfc _ (u l), hS.isSymmetric_cfc _ (u l), ← hT.isSymmetric_cfc _ _ (v l),
    ← hT.isSymmetric_cfc _ _ (v l)]
  simp only [e, f, hS.cfc_apply_eigenvectorBasis, hT.cfc_apply_eigenvectorBasis,
    inner_smul_right, inner_smul_left, RCLike.conj_ofReal]
  rw [sub_mul, Real.sin_sub]
  push_cast
  ring

/-- The phase-twisted coefficient sums of {lean}`C : F →ₗ[𝕜] E` against orthonormal families of
{lean}`p` vectors are bounded by the Ky Fan {lean}`p`-sum of {lean}`C`, since
$`\sin^2 + \cos^2 = 1`. -/
private theorem norm_sum_inner_cfc_add_inner_cfc_le_kyFanSum {p : ℕ} {S : E →ₗ[𝕜] E}
    {T : F →ₗ[𝕜] F} (hS : S.IsSymmetric) (hT : T.IsSymmetric) (C : F →ₗ[𝕜] E) {u : Fin p → E}
    {v : Fin p → F} (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (τ : ℝ) :
    ‖∑ l, (⟪hS.cfc (fun μ ↦ Real.sin (μ * τ)) (u l),
        C (hT.cfc (fun ν ↦ Real.cos (ν * τ)) (v l))⟫_𝕜 +
      ⟪hS.cfc (fun μ ↦ Real.cos (μ * τ)) (u l),
        C (hT.cfc (fun ν ↦ -Real.sin (ν * τ)) (v l))⟫_𝕜)‖ ≤ C.kyFanSum p := by
  simpa using C.norm_sum_inner_add_inner_le_kyFanSum (hS.isSymmetric_cfc _)
    (hS.isSymmetric_cfc _) (hT.isSymmetric_cfc _) (hT.isSymmetric_cfc _)
    (fun y ↦ (hS.norm_cfc_apply_sq_add_norm_cfc_apply_sq
      (fun μ _ ↦ Real.sin_sq_add_cos_sq (μ * τ)) y).le)
    (fun x ↦ (hT.norm_cfc_apply_sq_add_norm_cfc_apply_sq (f := fun ν ↦ Real.cos (ν * τ))
      (g := fun ν ↦ -Real.sin (ν * τ))
      (fun ν _ ↦ by rw [neg_sq, add_comm, Real.sin_sq_add_cos_sq]) x).le) hu hv

/-- *The integral representation of the Sylvester solution.* If every eigenvalue of {lean}`A` is at
distance at least $`\delta > 0` from every eigenvalue of {lean}`B`, then for families $`(u_l)` and
$`(v_l)` the coefficient sum $`\sum_l \langle u_l, X v_l \rangle` is $`\delta^{-1}` times the
integral, against the real Haagerup–Zsidó kernel, of the phase-twisted coefficient sums of
$`A X - X B` at $`\tau = t / \delta`.
-/
private theorem sum_inner_eq_inv_mul_integral_realKernel_mul {p : ℕ}
    (hA : (A : E →ₗ[𝕜] E).IsSymmetric) (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (h : End.PointSpectraSeparated (A : E →ₗ[𝕜] E) ⊤ (B : F →ₗ[𝕜] F) ⊤ δ) (hδ : 0 < δ)
    (X : F →L[𝕜] E) (u : Fin p → E) (v : Fin p → F) :
    ∑ l, ⟪u l, (X : F →ₗ[𝕜] E) (v l)⟫_𝕜 = (δ⁻¹ : 𝕜) * ∫ t, (realKernel t : 𝕜) *
      ∑ l, (⟪hA.cfc (fun μ ↦ Real.sin (μ * (t / δ))) (u l),
          (A.sylvester B X) (hB.cfc (fun ν ↦ Real.cos (ν * (t / δ))) (v l))⟫_𝕜 +
        ⟪hA.cfc (fun μ ↦ Real.cos (μ * (t / δ))) (u l),
          (A.sylvester B X) (hB.cfc (fun ν ↦ -Real.sin (ν * (t / δ))) (v l))⟫_𝕜) := by
  -- Expand the phase-twisted sums in the eigenbases.
  rw [← coe_coe (A.sylvester B X)]
  simp only [sum_inner_cfc_add_inner_cfc hA hB rfl rfl]
  set C : F →ₗ[𝕜] E := ((A.sylvester B X : F →L[𝕜] E) : F →ₗ[𝕜] E) with hC
  set e := hA.eigenvectorBasis rfl
  set f := hB.eigenvectorBasis rfl
  set α := hA.eigenvalues rfl
  set β := hB.eigenvalues rfl
  have hgap (i j) : δ ≤ |α i - β j| :=
    h.le_abs_sub (by simpa using hA.hasEigenvalue_eigenvalues rfl i)
      (by simpa using hB.hasEigenvalue_eigenvalues rfl j)
  have hij (i j) : α i - β j ≠ 0 := abs_pos.mp (hδ.trans_le (hgap i j))
  set c : Fin p → Fin (finrank 𝕜 E) → Fin (finrank 𝕜 F) → 𝕜 :=
    fun l i j ↦ ⟪u l, e i⟫_𝕜 * ⟪e i, C (f j)⟫_𝕜 * ⟪f j, v l⟫_𝕜
  -- In the eigenbases, `X` has the coefficients `(αᵢ - βⱼ)⁻¹ ⟪eᵢ, C fⱼ⟫`.
  have hX (l) : ⟪u l, (X : F →ₗ[𝕜] E) (v l)⟫_𝕜 =
      ∑ i, ∑ j, ((α i - β j)⁻¹ : ℝ) * c l i j := by
    rw [← e.sum_sum_inner_mul_inner_mul_inner f]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [coe_coe, inner_eigenvectorBasis_apply_eq_inv_mul_inner_sylvester_apply hA hB rfl rfl
      X i j (hij i j)]
    simp only [c, hC, coe_coe]
    ring
  calc _ = ∑ i, ∑ j, ((α i - β j)⁻¹ : ℝ) * ∑ l, c l i j := by
        simp only [hX, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_comm
    _ = _ := sum_sum_inv_sub_mul_eq_inv_mul_integral_realKernel_mul hδ
        (fun i _ j _ ↦ hgap i j) _
    _ = _ := by
        congr 2 with t
        congr 1
        simp only [mul_sum]
        rw [Finset.sum_comm (s := univ (α := Fin p))]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm (s := univ (α := Fin p))]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ mul_comm _ _

/-- *The simultaneous Ky Fan estimate for the Sylvester equation.* Let {lean}`A` and {lean}`B` be
symmetric operators on finite-dimensional inner product spaces. If every eigenvalue of {lean}`A` is
at distance at least {lean}`δ` from every eigenvalue of {lean}`B`, then for every {lean}`k` the Ky
Fan {lean}`k`-sums satisfy $`\delta K_k(X) \le (\pi / 2) K_k(A X - X B)`. In particular every
solution of the Sylvester equation $`A X - X B = C` satisfies $`\delta K_k(X) \le (\pi / 2) K_k(C)`
for all {lean}`k` at once. -/
theorem mul_kyFanSum_le_pi_div_two_mul_kyFanSum_sylvester_apply
    (hA : (A : E →ₗ[𝕜] E).IsSymmetric) (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (h : End.PointSpectraSeparated (A : E →ₗ[𝕜] E) ⊤ (B : F →ₗ[𝕜] F) ⊤ δ) (X : F →L[𝕜] E)
    (k : ℕ) :
    δ * (X : F →ₗ[𝕜] E).kyFanSum k ≤
      π / 2 * ((A.sylvester B X : F →L[𝕜] E) : F →ₗ[𝕜] E).kyFanSum k := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ (LinearMap.kyFanSum_nonneg _ _)).trans
      (mul_nonneg (by positivity) (LinearMap.kyFanSum_nonneg _ _))
  set C : F →ₗ[𝕜] E := ((A.sylvester B X : F →L[𝕜] E) : F →ₗ[𝕜] E)
  rw [mul_comm, ← le_div_iff₀ hδ]
  refine (LinearMap.kyFanSum_le_iff _).mpr fun p hp u v hu hv ↦ ?_
  rw [sum_inner_eq_inv_mul_integral_realKernel_mul hA hB h hδ X u v, norm_mul,
    norm_inv, RCLike.norm_ofReal, abs_of_pos hδ, div_eq_inv_mul]
  gcongr
  calc _ ≤ ∫ t, |realKernel t| * C.kyFanSum k :=
        norm_integral_le_of_norm_le (integrable_realKernel.abs.mul_const _)
          (.of_forall fun t ↦ by
            rw [norm_mul, RCLike.norm_ofReal]
            exact mul_le_mul_of_nonneg_left
              ((norm_sum_inner_cfc_add_inner_cfc_le_kyFanSum hA hB C hu hv _).trans
                (C.kyFanSum_mono hp)) (abs_nonneg _))
    _ = π / 2 * C.kyFanSum k := by rw [integral_mul_const, integral_abs_realKernel]

/-- *The unitary-orbit form of the pairwise Sylvester bound.* Let {lean}`A` and {lean}`B` be
symmetric operators on finite-dimensional inner product spaces. If every eigenvalue of {lean}`A` is
at distance at least $`\delta \ge 0` from every eigenvalue of {lean}`B`, then $`(2 \delta / \pi) X`
lies in the convex hull of the two-sided unitary orbit $`\{U (A X - X B) V\}` of $`A X - X B`. -/
theorem smul_mem_twoSidedUnitaryOrbitHull_sylvester_apply (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (h : End.PointSpectraSeparated (A : E →ₗ[𝕜] E) ⊤ (B : F →ₗ[𝕜] F) ⊤ δ) (hδ : 0 ≤ δ)
    (X : F →L[𝕜] E) :
    ((2 * δ / π : ℝ) : 𝕜) • (X : F →ₗ[𝕜] E) ∈
      ((A.sylvester B X : F →L[𝕜] E) : F →ₗ[𝕜] E).twoSidedUnitaryOrbitHull := by
  refine LinearMap.mem_twoSidedUnitaryOrbitHull_iff_kyFanSum_le.mpr fun k ↦ ?_
  rw [LinearMap.kyFanSum_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have hk := mul_kyFanSum_le_pi_div_two_mul_kyFanSum_sylvester_apply hA hB h X k
  calc 2 * δ / π * (X : F →ₗ[𝕜] E).kyFanSum k = 2 / π * (δ * (X : F →ₗ[𝕜] E).kyFanSum k) := by
        ring
    _ ≤ 2 / π * (π / 2 * ((A.sylvester B X : F →L[𝕜] E) : F →ₗ[𝕜] E).kyFanSum k) := by gcongr
    _ = _ := by field_simp

end ContinuousLinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {A : E →L[𝕜] E} {B : F →L[𝕜] F} {δ : ℝ}

/-- *The pairwise Sylvester bound.* Let {lean}`A` and {lean}`B` be symmetric operators on
finite-dimensional inner product spaces. If every eigenvalue of {lean}`A` is at distance at least
{lean}`δ` from every eigenvalue of {lean}`B`, then $`\delta N(X) \le (\pi / 2) N(A X - X B)` for
every unitarily invariant seminorm {lean}`N`. In particular every solution of the Sylvester equation
$`A X - X B = C` satisfies $`\delta N(X) \le (\pi / 2) N(C)`. -/
theorem mul_map_le_pi_div_two_mul_map_sylvester_apply (N : UnitarilyInvariantSeminorm 𝕜 F E)
    (hA : (A : E →ₗ[𝕜] E).IsSymmetric) (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (h : End.PointSpectraSeparated (A : E →ₗ[𝕜] E) ⊤ (B : F →ₗ[𝕜] F) ⊤ δ) (X : F →L[𝕜] E) :
    δ * N X ≤ π / 2 * N (A.sylvester B X) := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ.le (apply_nonneg _ _)).trans
      (mul_nonneg (by positivity) (apply_nonneg _ _))
  have hN := N.map_le_of_mem_twoSidedUnitaryOrbitHull
    (ContinuousLinearMap.smul_mem_twoSidedUnitaryOrbitHull_sylvester_apply hA hB h hδ X)
  rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at hN
  calc δ * N X = π / 2 * (2 * δ / π * N X) := by field_simp
    _ ≤ π / 2 * N (A.sylvester B X) := by gcongr

/-- *The pairwise Sylvester bound on invariant subspaces.* Let {lean}`A` and {lean}`B` be symmetric
operators on finite-dimensional inner product spaces, let {lean}`S` be invariant under {lean}`A` and
{lean}`T` invariant under {lean}`B`, and let {lean}`X` take values in {lean}`S` and vanish on
{lean}`Tᗮ`. If every eigenvalue of {lean}`A` on {lean}`S` is at distance at least {lean}`δ` from
every eigenvalue of {lean}`B` on {lean}`T`, then $`\delta N(X) \le (\pi / 2) N(A X - X B)` for every
unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_le_pi_div_two_mul_map_sylvester_apply_of_mem
    (N : UnitarilyInvariantSeminorm 𝕜 F E) (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric) {S : Submodule 𝕜 E} {T : Submodule 𝕜 F}
    (hS : ∀ x ∈ S, A x ∈ S) (hT : ∀ y ∈ T, B y ∈ T)
    (h : End.PointSpectraSeparated (A : E →ₗ[𝕜] E) S (B : F →ₗ[𝕜] F) T δ)
    {X : F →L[𝕜] E} (hXS : ∀ y, X y ∈ S) (hXT : ∀ y ∈ Tᗮ, X y = 0) :
    δ * N X ≤ π / 2 * N (A.sylvester B X) := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ.le (apply_nonneg _ _)).trans
      (mul_nonneg (by positivity) (apply_nonneg _ _))
  -- Replace `A` on `Sᗮ` and `B` on `Tᗮ` by the scalars `r` and `-r`, far from both spectra.
  set r := ‖A‖ + ‖B‖ + δ
  have hsyl : (A.reducedExtension S r).sylvester (B.reducedExtension T (-r)) X =
      A.sylvester B X := by
    have hBT : ∀ y ∈ Tᗮ, B y ∈ Tᗮ := fun _ hy ↦
      hB.orthogonalComplement_mem_invtSubmodule (p := T) (fun z hz ↦ hT z hz) hy
    ext y
    -- `X` kills `B P_{Tᗮ} y`, so `X B y = X B P_T y`.
    have hy : X (B y) = X (B (T.starProjection y)) := by
      conv_lhs => rw [← T.starProjection_add_starProjection_orthogonal y]
      rw [map_add, map_add, hXT _ (hBT _ (Tᗮ.starProjection_apply_mem y)), add_zero]
    simp only [ContinuousLinearMap.sylvester_apply, sub_apply, ContinuousLinearMap.comp_apply,
      A.reducedExtension_apply_of_mem S r (hXS _), B.reducedExtension_apply, map_add, map_smul,
      hXT _ (Tᗮ.starProjection_apply_mem y), smul_zero, add_zero, hy]
  -- The eigenvalues of the extensions are those of `A` on `S` and of `B` on `T`, together
  -- with `r` and `-r`, and `r` exceeds every eigenvalue of `A` and `B` in absolute value by `δ`.
  have hsep : End.PointSpectraSeparated (A.reducedExtension S r : E →ₗ[𝕜] E) ⊤
      (B.reducedExtension T (-r) : F →ₗ[𝕜] F) ⊤ δ := by
    refine End.pointSpectraSeparated_iff.mpr fun μ hμ ν hν ↦ ?_
    have hA0 := norm_nonneg A
    have hB0 := norm_nonneg B
    rcases A.restrictedPointSpectrum_reducedExtension_subset hS r hμ with rfl | hμ <;>
      rcases B.restrictedPointSpectrum_reducedExtension_subset hT (-r) hν with rfl | hν
    · exact le_abs.mpr (Or.inl (by linarith))
    · have := (abs_le.mp (ContinuousLinearMap.abs_le_norm_of_mem_restrictedPointSpectrum hν)).2
      exact le_abs.mpr (Or.inl (by linarith))
    · have := (abs_le.mp (ContinuousLinearMap.abs_le_norm_of_mem_restrictedPointSpectrum hμ)).1
      exact le_abs.mpr (Or.inl (by linarith))
    · exact h.le_abs_sub hμ hν
  simpa only [hsyl] using N.mul_map_le_pi_div_two_mul_map_sylvester_apply
    (A.isSymmetric_reducedExtension hA hS r) (B.isSymmetric_reducedExtension hB hT (-r)) hsep X

end TauCeti.UnitarilyInvariantSeminorm
