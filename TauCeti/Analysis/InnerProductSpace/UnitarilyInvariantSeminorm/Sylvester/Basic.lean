/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.FanDominance
public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitarily invariant bounds for the Sylvester equation

This file bounds solutions of the Sylvester equation $`A X - X B = C` in unitarily invariant
seminorms, for operators on finite-dimensional inner product spaces.

## The Frobenius bound

Let $`A` and $`B` be symmetric operators on finite-dimensional inner product spaces $`E` and $`F`,
with orthonormal eigenbases $`(u_i)`, $`(v_j)` and eigenvalues $`(\alpha_i)`, $`(\beta_j)`. The
Sylvester operator $`X \mapsto A X - X B` multiplies the matrix coefficient
$`X_{ij} = \langle u_i, X v_j \rangle` by $`\alpha_i - \beta_j`, so the Frobenius seminorm of
$`A X - X B` is

$`\|A X - X B\|_F^2 = \sum_i \sum_j (\alpha_i - \beta_j)^2 \|X_{ij}\|^2`.

If the spectra of $`A` and $`B` are at distance at least $`\delta`, every factor
$`(\alpha_i - \beta_j)^2` is at least $`\delta^2`, and therefore
$`\delta \|X\|_F \le \|A X - X B\|_F`. Equivalently, every solution of the Sylvester equation
$`A X - X B = C` satisfies $`\delta \|X\|_F \le \|C\|_F`. For the Frobenius seminorm the constant is
$`1`; the corresponding bound for a general unitarily invariant seminorm under the same pairwise
separation hypothesis carries the constant $`\pi / 2` (see
{module -checked}`TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Sylvester.Pairwise`).

## The interval/exterior bound

If the spectrum of $`A` lies in the interval $`[a, b]` and that of $`B` outside
$`(a - \delta, b + \delta)`, then $`\delta N(X) \le N(A X - X B)` for every unitarily invariant
seminorm $`N`, again with constant $`1`; the same holds with the roles of $`A` and $`B` exchanged.
With centre $`c = (a + b) / 2` and radius $`r = (b - a) / 2`, for symmetric $`A` and $`B` the
hypothesis gives $`\|(A - c) x\| \le r \|x\|` and $`(r + \delta) \|y\| \le \|(B - c) y\|`. Since
$`A X - X B = (A - c) X - X (B - c)`, the ideal inequality $`N((A - c) X) \le r N(X)` and its
reverse $`(r + \delta) N(X) \le N(X (B - c))` give $`(r + \delta) N(X) \le r N(X) + N(A X - X B)`.
This argument needs neither symmetry nor a real centre, so it is stated first for an arbitrary
centre $`c : \mathbb{k}` and norm bounds of this shape.

The spectral hypotheses may also be restricted to subspaces: if $`S` is invariant under $`A`, $`T`
invariant under $`B`, $`X` takes values in $`S` and vanishes on $`T^\perp`, and the eigenvalues of
$`A` on $`S` lie in $`[a, b]` while those of $`B` on $`T` lie outside $`(a - \delta, b + \delta)`,
the same bound holds. On the left only the values of $`X` matter; on the right the symmetry of $`B`
lets the bounds along $`T` pass through the adjoint of $`X`. This is the form consumed by the
$`\sin \Theta` theorems, where $`X` is a product of orthogonal projections.

## Main statements

* {forward}`ContinuousLinearMap.sq_frobenius_sylvester_apply`: the exact formula for
  $`\|A X - X B\|_F^2` in orthonormal eigenbases of $`A` and $`B`.
* {forward}`ContinuousLinearMap.mul_frobenius_le_frobenius_sylvester_apply`: if the point spectra of
  $`A` and $`B` are at distance at least $`\delta`, then $`\delta \|X\|_F \le \|A X - X B\|_F`.

In the namespace {name}`TauCeti.UnitarilyInvariantSeminorm`:

* {forward (full := TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_sylvester_apply_of_norm_sub_smul_le_of_le_norm_sub_smul)}`mul_map_le_map_sylvester_apply_of_norm_sub_smul_le_of_le_norm_sub_smul`,
  {forward (full := TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_sylvester_apply_of_le_norm_sub_smul_of_norm_sub_smul_le)}`mul_map_le_map_sylvester_apply_of_le_norm_sub_smul_of_norm_sub_smul_le`:
  if $`A - c` is bounded by $`r` and $`B - c` bounded below by $`r + \delta`, or the other way
  round, then $`\delta N(X) \le N(A X - X B)`.
* {forward (full := TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap)}`mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap`,
  {forward (full := TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap)}`mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap`:
  under an interval/exterior gap between the spectra of symmetric $`A` and $`B`, in either
  orientation, $`\delta N(X) \le N(A X - X B)`.
* {forward (full := TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_of_mem)}`mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_of_mem`,
  {forward (full := TauCeti.UnitarilyInvariantSeminorm.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap_of_mem)}`mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap_of_mem`:
  the same bound with the gap hypothesis restricted to invariant subspaces $`S` and $`T`, for $`X`
  taking values in $`S` and vanishing on $`T^\perp`.

## References

* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer (1997), §VII.2.
* C. Davis, W. M. Kahan, _The rotation of eigenvectors by a perturbation. III_,
  SIAM J. Numer. Anal. *7* (1970), 1–46.
* R. Bhatia, C. Davis, A. McIntosh, *Perturbation of spectral subspaces and solution of linear
  operator equations*, Linear Algebra Appl. *52/53* (1983), 45–67.
-/

public section

open Module TauCeti.UnitarilyInvariantSeminorm
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {A : E →L[𝕜] E} {B : F →L[𝕜] F} {n m : ℕ} {δ : ℝ}

/-- *The Frobenius seminorm of $`A X - X B` in eigenbases.* For symmetric {lean}`A` and {lean}`B`
with ordered orthonormal eigenbases $`(u_i)`, $`(v_j)` and eigenvalues $`(\alpha_i)`, $`(\beta_j)`,
$`\|A X - X B\|_F^2 = \sum_i \sum_j (\alpha_i - \beta_j)^2 \|\langle u_i, X v_j \rangle\|^2`. -/
theorem sq_frobenius_sylvester_apply (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric) (hn : finrank 𝕜 E = n) (hm : finrank 𝕜 F = m)
    (X : F →L[𝕜] E) :
    frobenius 𝕜 F E (A.sylvester B X) ^ 2 =
      ∑ i, ∑ j, (hA.eigenvalues hn i - hB.eigenvalues hm j) ^ 2 *
        ‖⟪hA.eigenvectorBasis hn i, X (hB.eigenvectorBasis hm j)⟫_𝕜‖ ^ 2 := by
  rw [sq_frobenius_apply_eq_sum_norm_inner_sq (hB.eigenvectorBasis hm) (hA.eigenvectorBasis hn),
    Finset.sum_comm]
  simp_rw [coe_coe, inner_sylvester_apply_eigenvectorBasis hA hB hn hm, norm_mul,
    RCLike.norm_ofReal, mul_pow, sq_abs]

/-- *The Frobenius Sylvester bound.* In finite dimension, if {lean}`A` and {lean}`B` are symmetric
and every eigenvalue of {lean}`A` is at distance at least {lean}`δ` from every eigenvalue of
{lean}`B`, then $`\delta \|X\|_F \le \|A X - X B\|_F` for every {lean}`X`. In particular every
solution of the Sylvester equation $`A X - X B = C` satisfies $`\delta \|X\|_F \le \|C\|_F`. -/
theorem mul_frobenius_le_frobenius_sylvester_apply (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (h : End.PointSpectraSeparated (A : E →ₗ[𝕜] E) ⊤ (B : F →ₗ[𝕜] F) ⊤ δ) (X : F →L[𝕜] E) :
    δ * frobenius 𝕜 F E X ≤ frobenius 𝕜 F E (A.sylvester B X) := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · exact (mul_nonpos_of_nonpos_of_nonneg hδ.le (apply_nonneg _ _)).trans (apply_nonneg _ _)
  rw [← pow_le_pow_iff_left₀ (by positivity) (apply_nonneg _ _) two_ne_zero, mul_pow,
    sq_frobenius_sylvester_apply hA hB rfl rfl,
    sq_frobenius_apply_eq_sum_norm_inner_sq (hB.eigenvectorBasis rfl) (hA.eigenvectorBasis rfl),
    Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right ?_ (by positivity)
  -- Each eigenvalue difference is at least `δ` in absolute value.
  have hij := h.le_abs_sub
    (by simpa using hA.hasEigenvalue_eigenvalues rfl i)
    (by simpa using hB.hasEigenvalue_eigenvalues rfl j)
  simpa using pow_le_pow_left₀ hδ hij 2

end ContinuousLinearMap

namespace TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {A : E →L[𝕜] E} {B : F →L[𝕜] F} {c : 𝕜} {a b r δ : ℝ}

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- As a linear map, $`A X - X B` equals $`(A - c) X - X (B - c)` for every scalar {lean}`c`. -/
private theorem coe_sylvester_apply_eq_sub_smul_one (A : E →L[𝕜] E) (B : F →L[𝕜] F) (c : 𝕜)
    (X : F →L[𝕜] E) :
    ((A.sylvester B X : F →L[𝕜] E) : F →ₗ[𝕜] E) =
      ((A - c • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ (X : F →ₗ[𝕜] E) -
        (X : F →ₗ[𝕜] E) ∘ₗ ((B - c • 1 : F →L[𝕜] F) : F →ₗ[𝕜] F) := by
  rw [← ContinuousLinearMap.sub_smul_one_sylvester_sub_smul_one A B c,
    ContinuousLinearMap.sylvester_apply, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- The Sylvester bound from an upper ideal estimate on the left and a lower one on the right: if
$`N((A - c) X) \le r N(X)` and $`(r + \delta) N(X) \le N(X (B - c))`, then
$`\delta N(X) \le N(A X - X B)`. -/
private theorem mul_map_le_map_sylvester_apply_of_map_comp_le_of_le_map_comp
    (N : UnitarilyInvariantSeminorm 𝕜 F E) {X : F →L[𝕜] E}
    (hA : N (((A - c • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ (X : F →ₗ[𝕜] E)) ≤ r * N X)
    (hB : (r + δ) * N X ≤ N ((X : F →ₗ[𝕜] E) ∘ₗ ((B - c • 1 : F →L[𝕜] F) : F →ₗ[𝕜] F))) :
    δ * N X ≤ N (A.sylvester B X) := by
  -- `X (B - c) = (A - c) X - (A X - X B)`.
  have h := map_sub_le_add N (((A - c • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ (X : F →ₗ[𝕜] E))
    (((A - c • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ X - X ∘ₗ ((B - c • 1 : F →L[𝕜] F) : F →ₗ[𝕜] F))
  rw [sub_sub_cancel, ← coe_sylvester_apply_eq_sub_smul_one] at h
  linarith

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- The Sylvester bound from a lower ideal estimate on the left and an upper one on the right: if
$`(r + \delta) N(X) \le N((A - c) X)` and $`N(X (B - c)) \le r N(X)`, then
$`\delta N(X) \le N(A X - X B)`. -/
private theorem mul_map_le_map_sylvester_apply_of_le_map_comp_of_map_comp_le
    (N : UnitarilyInvariantSeminorm 𝕜 F E) {X : F →L[𝕜] E}
    (hA : (r + δ) * N X ≤ N (((A - c • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ (X : F →ₗ[𝕜] E)))
    (hB : N ((X : F →ₗ[𝕜] E) ∘ₗ ((B - c • 1 : F →L[𝕜] F) : F →ₗ[𝕜] F)) ≤ r * N X) :
    δ * N X ≤ N (A.sylvester B X) := by
  -- `(A - c) X = X (B - c) + (A X - X B)`.
  have h := map_add_le_add N ((X : F →ₗ[𝕜] E) ∘ₗ ((B - c • 1 : F →L[𝕜] F) : F →ₗ[𝕜] F))
    (((A - c • 1 : E →L[𝕜] E) : E →ₗ[𝕜] E) ∘ₗ X - X ∘ₗ ((B - c • 1 : F →L[𝕜] F) : F →ₗ[𝕜] F))
  rw [add_sub_cancel, ← coe_sylvester_apply_eq_sub_smul_one] at h
  linarith

/-- *Sylvester bound from a disc and the exterior of a larger disc.* If $`\|A x - c x\| \le r \|x\|`
for every $`x` and $`(r + \delta) \|y\| \le \|B y - c y\|` for every $`y`, then
$`\delta N(X) \le N(A X - X B)` for every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_le_map_sylvester_apply_of_norm_sub_smul_le_of_le_norm_sub_smul
    (N : UnitarilyInvariantSeminorm 𝕜 F E) (hA : ∀ x, ‖A x - c • x‖ ≤ r * ‖x‖)
    (hB : ∀ y, (r + δ) * ‖y‖ ≤ ‖B y - c • y‖) (X : F →L[𝕜] E) :
    δ * N X ≤ N (A.sylvester B X) :=
  N.mul_map_le_map_sylvester_apply_of_map_comp_le_of_le_map_comp
    (N.map_comp_le_left _ _ (by simpa using hA))
    (N.mul_map_le_map_comp_right _ _ (by simpa using hB))

/-- *Sylvester bound from the exterior of a disc and a smaller disc.* If
$`(r + \delta) \|x\| \le \|A x - c x\|` for every $`x` and $`\|B y - c y\| \le r \|y\|` for every
$`y`, then $`\delta N(X) \le N(A X - X B)` for every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_le_map_sylvester_apply_of_le_norm_sub_smul_of_norm_sub_smul_le
    (N : UnitarilyInvariantSeminorm 𝕜 F E) (hA : ∀ x, (r + δ) * ‖x‖ ≤ ‖A x - c • x‖)
    (hB : ∀ y, ‖B y - c • y‖ ≤ r * ‖y‖) (X : F →L[𝕜] E) :
    δ * N X ≤ N (A.sylvester B X) :=
  N.mul_map_le_map_sylvester_apply_of_le_map_comp_of_map_comp_le
    (N.mul_map_le_map_comp_left _ _ (by simpa using hA))
    (N.map_comp_le_right _ _ (by simpa using hB))

/-- The interval $`(a - \delta, b + \delta)` is the open ball about $`(a + b) / 2` of radius
$`(b - a) / 2 + \delta`. -/
private theorem ball_eq_Ioo_sub_add :
    Metric.ball ((a + b) / 2) ((b - a) / 2 + δ) = Set.Ioo (a - δ) (b + δ) := by
  rw [Real.Ioo_eq_ball]
  congr 1 <;> ring

/-- *The interval/exterior Sylvester bound on invariant subspaces.* Let {lean}`A` and {lean}`B` be
symmetric operators on finite-dimensional inner product spaces, let {lean}`S` be invariant under
{lean}`A` and {lean}`T` invariant under {lean}`B`, and let {lean}`X` take values in {lean}`S` and
vanish on {lean}`Tᗮ`. If the eigenvalues of {lean}`A` on {lean}`S` lie in $`[a, b]` and those of
{lean}`B` on {lean}`T` outside $`(a - \delta, b + \delta)`, then $`\delta N(X) \le N(A X - X B)` for
every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_of_mem
    (N : UnitarilyInvariantSeminorm 𝕜 F E) (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric) {S : Submodule 𝕜 E} {T : Submodule 𝕜 F}
    (hS : ∀ x ∈ S, A x ∈ S) (hT : ∀ y ∈ T, B y ∈ T)
    (h : End.PointIntervalExteriorGap (A : E →ₗ[𝕜] E) S (B : F →ₗ[𝕜] F) T a b δ)
    {X : F →L[𝕜] E} (hXS : ∀ y, X y ∈ S) (hXT : ∀ y ∈ Tᗮ, X y = 0) :
    δ * N X ≤ N (A.sylvester B X) := by
  have hA' {x : E} (hx : x ∈ S) :=
    hA.norm_apply_sub_smul_le_of_pointSpectrumIn hS
      (h.pointSpectrumIn_Icc.mono le_rfl (Real.Icc_eq_closedBall a b).subset) hx
  have hB' {y : F} (hy : y ∈ T) :=
    hB.mul_norm_le_norm_apply_sub_smul_of_pointSpectrumIn hT (h.pointSpectrumIn_compl_Ioo.mono
      le_rfl (Set.compl_subset_compl.mpr ball_eq_Ioo_sub_add.subset)) hy
  exact N.mul_map_le_map_sylvester_apply_of_map_comp_le_of_le_map_comp
    (c := (((a + b) / 2 : ℝ) : 𝕜))
    (N.map_le_mul_of_norm_apply_le fun y ↦ by simpa using hA' (hXS y))
    (N.mul_map_le_map_comp_right_of_isSymmetric
      (by simpa using hB.sub (LinearMap.IsSymmetric.one.smul (RCLike.conj_ofReal ((a + b) / 2))))
      hXT fun y hy ↦ by simpa using hB' hy)

/-- *The interval/exterior Sylvester bound on invariant subspaces, reversed orientation.* Let
{lean}`A` and {lean}`B` be symmetric operators on finite-dimensional inner product spaces, let
{lean}`S` be invariant under {lean}`A` and {lean}`T` invariant under {lean}`B`, and let {lean}`X`
take values in {lean}`S` and vanish on {lean}`Tᗮ`. If the eigenvalues of {lean}`B` on {lean}`T` lie
in $`[a, b]` and those of {lean}`A` on {lean}`S` outside $`(a - \delta, b + \delta)`, then
$`\delta N(X) \le N(A X - X B)` for every unitarily invariant seminorm {lean}`N`. -/
theorem mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap_of_mem
    (N : UnitarilyInvariantSeminorm 𝕜 F E) (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric) {S : Submodule 𝕜 E} {T : Submodule 𝕜 F}
    (hS : ∀ x ∈ S, A x ∈ S) (hT : ∀ y ∈ T, B y ∈ T)
    (h : End.PointIntervalExteriorGap (B : F →ₗ[𝕜] F) T (A : E →ₗ[𝕜] E) S a b δ)
    {X : F →L[𝕜] E} (hXS : ∀ y, X y ∈ S) (hXT : ∀ y ∈ Tᗮ, X y = 0) :
    δ * N X ≤ N (A.sylvester B X) := by
  have hA' {x : E} (hx : x ∈ S) :=
    hA.mul_norm_le_norm_apply_sub_smul_of_pointSpectrumIn hS (h.pointSpectrumIn_compl_Ioo.mono
      le_rfl (Set.compl_subset_compl.mpr ball_eq_Ioo_sub_add.subset)) hx
  have hB' {y : F} (hy : y ∈ T) :=
    hB.norm_apply_sub_smul_le_of_pointSpectrumIn hT
      (h.pointSpectrumIn_Icc.mono le_rfl (Real.Icc_eq_closedBall a b).subset) hy
  exact N.mul_map_le_map_sylvester_apply_of_le_map_comp_of_map_comp_le
    (c := (((a + b) / 2 : ℝ) : 𝕜))
    (N.mul_map_le_of_mul_norm_apply_le fun y ↦ by simpa using hA' (hXS y))
    (N.map_comp_le_right_of_isSymmetric
      (by simpa using hB.sub (LinearMap.IsSymmetric.one.smul (RCLike.conj_ofReal ((a + b) / 2))))
      hXT fun y hy ↦ by simpa using hB' hy)

/-- *The interval/exterior Sylvester bound.* Let {lean}`A` and {lean}`B` be symmetric operators on
finite-dimensional inner product spaces. If the eigenvalues of {lean}`A` lie in $`[a, b]` and those
of {lean}`B` outside $`(a - \delta, b + \delta)`, then $`\delta N(X) \le N(A X - X B)` for every
unitarily invariant seminorm {lean}`N`. In particular every solution of the Sylvester equation
$`A X - X B = C` satisfies $`\delta N(X) \le N(C)`. -/
theorem mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap
    (N : UnitarilyInvariantSeminorm 𝕜 F E) (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (h : End.PointIntervalExteriorGap (A : E →ₗ[𝕜] E) ⊤ (B : F →ₗ[𝕜] F) ⊤ a b δ)
    (X : F →L[𝕜] E) :
    δ * N X ≤ N (A.sylvester B X) :=
  N.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_of_mem hA hB
    (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top) h (fun _ ↦ Submodule.mem_top)
    fun y hy ↦ by simp_all [Submodule.top_orthogonal_eq_bot]

/-- *The interval/exterior Sylvester bound, reversed orientation.* Let {lean}`A` and {lean}`B` be
symmetric operators on finite-dimensional inner product spaces. If the eigenvalues of {lean}`B` lie
in $`[a, b]` and those of {lean}`A` outside $`(a - \delta, b + \delta)`, then
$`\delta N(X) \le N(A X - X B)` for every unitarily invariant seminorm {lean}`N`. In particular
every solution of the Sylvester equation $`A X - X B = C` satisfies $`\delta N(X) \le N(C)`. -/
theorem mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap
    (N : UnitarilyInvariantSeminorm 𝕜 F E) (hA : (A : E →ₗ[𝕜] E).IsSymmetric)
    (hB : (B : F →ₗ[𝕜] F).IsSymmetric)
    (h : End.PointIntervalExteriorGap (B : F →ₗ[𝕜] F) ⊤ (A : E →ₗ[𝕜] E) ⊤ a b δ)
    (X : F →L[𝕜] E) :
    δ * N X ≤ N (A.sylvester B X) :=
  N.mul_map_le_map_sylvester_apply_of_pointIntervalExteriorGap_swap_of_mem hA hB
    (fun _ _ ↦ Submodule.mem_top) (fun _ _ ↦ Submodule.mem_top) h (fun _ ↦ Submodule.mem_top)
    fun y hy ↦ by simp_all [Submodule.top_orthogonal_eq_bot]

end TauCeti.UnitarilyInvariantSeminorm
