/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Box
public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax
import TauCeti.Analysis.PDE.Spectrum.Operator.Box
import TauCeti.Analysis.PDE.Spectrum.Rectangle
import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.BoxDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# The mixed eigenvalues of $`-\Delta` on a rectangle, listed by min–max

On the rectangle $`R = (a 0, b 0) \times (a 1, b 1)` of the Euclidean plane
({name}`TauCeti.PDE.boxDomain` on {lean}`Fin 2`), take the Dirichlet condition on the left side
$`\Gamma = \{a 0\} \times (a 1, b 1)` and the Neumann condition on the other three sides. This file
identifies the first two min–max mixed eigenvalues $`\lambda_0(\Gamma) \le \lambda_1(\Gamma)` of
$`-\Delta` ({name}`TauCeti.PDE.mixedEigenvalue`, counted from $`k = 0` with multiplicity) when $`R`
has the Rellich property, which the unit square has
({name}`TauCeti.W1p.isCompactOperator_value_boxDomain_zero_one`). With $`L_0 = b 0 - a 0` and
$`L_1 = b 1 - a 1`:

* the min–max values are exactly the separated eigenvalues
  $`((2k + 1) \pi / (2 L_0))^2 + (l \pi / L_1)^2`, $`k, l \ge 0`;
* $`\lambda_0(\Gamma) = (\pi / (2 L_0))^2`, which holds on every box with a Dirichlet face
  ({name}`TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_zero`);
* $`\lambda_1(\Gamma) = \min((3 \pi / (2 L_0))^2, (\pi / (2 L_0))^2 + (\pi / L_1)^2)`.

On the unit square $`\lambda_0(\Gamma) = \pi^2 / 4` and $`\lambda_1(\Gamma) = 5 \pi^2 / 4`, not
$`9 \pi^2 / 4`: the second mode $`\sin(\pi x / 2) \cos(\pi y)` oscillates in the Neumann direction,
and its eigenvalue lies below that of the second mode $`\sin(3 \pi x / 2)` of the interval with one
Dirichlet endpoint.

The separated modes $`\sin ((2k + 1) \pi (x 0 - a 0) / (2 L_0)) \cos (l \pi (x 1 - a 1) / L_1)` are
complete in $`L^2(R)` and are the only weak eigenfunctions
({name}`TauCeti.PDE.exists_ne_zero_forall_inner_gradient_eq_iff_boxDomain_left`), and the min–max
values are the weak mixed eigenvalues
({name}`TauCeti.PDE.isMixedEigenvalue_iff_exists_mixedEigenvalue_eq`). The list
$`\lambda_0(\Gamma) \le \lambda_1(\Gamma) \le \cdots` repeats each eigenvalue as often as its
multiplicity, so $`\lambda_1(\Gamma)` is the second least eigenvalue only because the least one is
simple ({name}`TauCeti.PDE.exists_value_ae_eq_mul_sin_of_forall_inner_gradient_eq_boxDomain_left`):
two orthonormal eigenfunctions for $`\lambda_0(\Gamma)` cannot both be multiples of the same sine.

## Main declarations

* {forward}`TauCeti.PDE.range_mixedEigenvalue_laplacian_boxDomain_left`: the min–max values are the
  separated eigenvalues.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_left_zero_lt_one`:
  $`\lambda_0(\Gamma) < \lambda_1(\Gamma)`.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_left_one`: the value of
  $`\lambda_1(\Gamma)`.
* {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_zero_one_left_zero` and
  {forward}`TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_zero_one_left_one`:
  $`\lambda_0(\Gamma) = \pi^2 / 4` and $`\lambda_1(\Gamma) = 5 \pi^2 / 4` on the unit square.

## References

* R. Courant and D. Hilbert, _Methods of Mathematical Physics_, Vol. I, Chapter VI, §1–§2 and §4
  (the min–max characterization with natural boundary conditions, and the eigenvalues of
  rectangles by separation of variables).
-/

public section

namespace TauCeti.PDE

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Real

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

variable {a b : Fin 2 → ℝ}

/-- The left side $`\{a 0\} \times (a 1, b 1)` of a rectangle misses the rectangle. -/
private theorem disjoint_left_boxDomain :
    Disjoint {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)}
      (boxDomain a b : Set (EuclideanSpace ℝ (Fin 2))) :=
  disjoint_boxDomain_of_forall_apply_eq_left (i := 0) fun _ hx ↦ hx.1

/-- {name}`TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_zero` for the left side of a rectangle.
-/
private theorem mixedEigenvalue_laplacian_boxDomain_left_zero (hab : ∀ i, a i < b i)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := boxDomain a b) (p := 2))) :
    mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0 0 =
      (π / (2 * (b 0 - a 0))) ^ 2 :=
  mixedEigenvalue_laplacian_boxDomain_zero (i := 0) hab (fun _ hx ↦ hx.1)
    (fun _ hx0 hx1 ↦ subset_closure ⟨hx0, hx1 1 (by decide)⟩) hK

/-- *The min–max mixed eigenvalues of a rectangle with one Dirichlet side.* On the rectangle
$`(a 0, b 0) \times (a 1, b 1)` with the Rellich property, with a Dirichlet condition on the left
side $`\Gamma = \{a 0\} \times (a 1, b 1)` and a Neumann condition on the other three sides, the
values $`\lambda_k(\Gamma)` of the min–max principle are exactly the numbers
$`((2k + 1) \pi / (2 (b 0 - a 0)))^2 + (l \pi / (b 1 - a 1))^2`, $`k, l \in \mathbb{N}`. -/
theorem range_mixedEigenvalue_laplacian_boxDomain_left (hab : ∀ i, a i < b i)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := boxDomain a b) (p := 2))) :
    range (mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0) =
      {kappa | ∃ k l : ℕ,
        kappa = ((2 * k + 1) * π / (2 * (b 0 - a 0))) ^ 2 + (l * π / (b 1 - a 1)) ^ 2} := by
  ext kappa
  rw [mem_range, mem_ofPred_eq, ← exists_ne_zero_forall_inner_gradient_eq_iff_boxDomain_left hab,
    ← isMixedEigenvalue_iff_exists_mixedEigenvalue_eq _ isCoercive_mixedForm_laplacian_one
      disjoint_left_boxDomain
      (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) hK (nonempty_boxDomain hab),
    isMixedEigenvalue_iff]
  simp only [energyFormH1_one_zero_zero_eq_inner]

/-- *The least mixed eigenvalue of the rectangle occurs once in the min–max list*:
$`\lambda_0(\Gamma) < \lambda_1(\Gamma)` for the left side $`\Gamma = \{a 0\} \times (a 1, b 1)` of
a rectangle with the Rellich property, since $`\lambda_0(\Gamma)` is a simple eigenvalue. -/
theorem mixedEigenvalue_laplacian_boxDomain_left_zero_lt_one (hab : ∀ i, a i < b i)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := boxDomain a b) (p := 2))) :
    mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0 0 <
      mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0 1 := by
  have hΓ := disjoint_left_boxDomain (a := a) (b := b)
  have h0 := mixedEigenvalue_laplacian_boxDomain_left_zero hab hK
  obtain ⟨basis, u, hvalue, heq⟩ :=
    exists_hilbertBasis_mixedEigenvalue_laplacian hΓ hK (nonempty_boxDomain hab)
  refine (monotone_mixedEigenvalue_laplacian hΓ hK (nonempty_boxDomain hab)
    zero_le_one).lt_of_ne fun h01 ↦ ?_
  -- Both `e₀` and `e₁` are eigenfunctions for `λ₀(Γ)`, hence multiples of the same sine.
  obtain ⟨r₀, hr₀⟩ := exists_value_ae_eq_mul_sin_of_forall_inner_gradient_eq_boxDomain_left hab
    (u := u 0) fun v ↦ by rw [heq, h0]
  obtain ⟨r₁, hr₁⟩ := exists_value_ae_eq_mul_sin_of_forall_inner_gradient_eq_boxDomain_left hab
    (u := u 1) fun v ↦ by rw [heq, ← h01, h0]
  rw [hvalue] at hr₀ hr₁
  have he : r₁ • basis 0 = r₀ • basis 1 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul r₁ (basis 0), Lp.coeFn_smul r₀ (basis 1), hr₀, hr₁]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃, h₄, smul_eq_mul, smul_eq_mul]
    ring
  -- Pairing with `e₀` gives `r₁ = 0`, so `e₁ = 0`, which is not a basis vector.
  have hr : r₁ = 0 := by
    have h := congrArg (fun f ↦ ⟪basis 0, f⟫_ℝ) he
    simp only [real_inner_smul_right, basis.orthonormal.inner_eq_zero zero_ne_one,
      real_inner_self_eq_norm_sq, basis.orthonormal.1 0] at h
    simpa using h
  refine basis.orthonormal.ne_zero 1 (Lp.ext (hr₁.trans ?_))
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (boxDomain a b :
    Set (EuclideanSpace ℝ (Fin 2))))] with x hx
  rw [hx, hr, zero_mul, Pi.zero_apply]

/-- Among the numbers $`(2k + 1)^2 c^2 + l^2 d^2`, $`k, l \in \mathbb{N}`, those above $`c^2` are at
least $`\min (9 c^2) (c^2 + d^2)`: either $`l \ge 1`, or $`l = 0` and $`k \ge 1`. -/
private theorem min_le_of_sq_lt_sq_mul_add_sq_mul {c d : ℝ} (k l : ℕ)
    (h : c ^ 2 < (2 * k + 1) ^ 2 * c ^ 2 + l ^ 2 * d ^ 2) :
    min (9 * c ^ 2) (c ^ 2 + d ^ 2) ≤ (2 * k + 1) ^ 2 * c ^ 2 + l ^ 2 * d ^ 2 := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk1 : (1 : ℝ) ≤ (2 * k + 1) ^ 2 := by nlinarith
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at h
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h9 : (9 : ℝ) ≤ (2 * k + 1) ^ 2 := by nlinarith
      refine (min_le_left _ _).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right h9 (sq_nonneg c)]
  · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hl2 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    refine (min_le_right _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hk1 (sq_nonneg c),
      mul_le_mul_of_nonneg_right hl2 (sq_nonneg d)]

/-- *The second mixed eigenvalue of a rectangle with one Dirichlet side.* On the rectangle
$`(a 0, b 0) \times (a 1, b 1)` with the Rellich property, with a Dirichlet condition on the left
side $`\Gamma = \{a 0\} \times (a 1, b 1)` and a Neumann condition on the other three sides, the
min–max value $`\lambda_1(\Gamma)` is the smaller of $`(3 \pi / (2 (b 0 - a 0)))^2`, the eigenvalue
of $`\sin (3 \pi (x 0 - a 0) / (2 (b 0 - a 0)))`, and
$`(\pi / (2 (b 0 - a 0)))^2 + (\pi / (b 1 - a 1))^2`, the eigenvalue of
$`\sin (\pi (x 0 - a 0) / (2 (b 0 - a 0))) \cos (\pi (x 1 - a 1) / (b 1 - a 1))`. -/
theorem mixedEigenvalue_laplacian_boxDomain_left_one (hab : ∀ i, a i < b i)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := boxDomain a b) (p := 2))) :
    mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0 1 =
      min ((3 * π / (2 * (b 0 - a 0))) ^ 2)
        ((π / (2 * (b 0 - a 0))) ^ 2 + (π / (b 1 - a 1)) ^ 2) := by
  have hrange := range_mixedEigenvalue_laplacian_boxDomain_left hab hK
  have h0 := mixedEigenvalue_laplacian_boxDomain_left_zero hab hK
  have h01 := mixedEigenvalue_laplacian_boxDomain_left_zero_lt_one hab hK
  have hmono := monotone_mixedEigenvalue_laplacian disjoint_left_boxDomain hK
    (nonempty_boxDomain hab)
  -- In terms of `c = π / (2 L₀)` and `d = π / L₁`, the eigenvalues are `(2k + 1)² c² + l² d²`.
  set c := π / (2 * (b 0 - a 0)) with hc_def
  set d := π / (b 1 - a 1) with hd_def
  have hc : 0 < c := div_pos Real.pi_pos (by linarith [hab 0])
  have hd : 0 < d := div_pos Real.pi_pos (by linarith [hab 1])
  have hform (k l : ℕ) : ((2 * k + 1) * π / (2 * (b 0 - a 0))) ^ 2 + (l * π / (b 1 - a 1)) ^ 2 =
      (2 * k + 1) ^ 2 * c ^ 2 + l ^ 2 * d ^ 2 := by
    rw [hc_def, hd_def]
    ring
  have h3 : (3 * π / (2 * (b 0 - a 0))) ^ 2 = 9 * c ^ 2 := by
    rw [hc_def]
    ring
  rw [h3]
  rw [h0] at h01
  have hmin : c ^ 2 < min (9 * c ^ 2) (c ^ 2 + d ^ 2) :=
    lt_min (by nlinarith [mul_pos hc hc]) (by nlinarith [mul_pos hd hd])
  refine (le_antisymm ?_ ?_).symm
  · -- `λ₁(Γ) > λ₀(Γ)` is the least eigenvalue above `c²`.
    obtain ⟨k, l, hkl⟩ := hrange.subset (mem_range_self 1)
    rw [hkl, hform] at h01 ⊢
    exact min_le_of_sq_lt_sq_mul_add_sq_mul k l h01
  · -- The minimum is an eigenvalue above `λ₀(Γ)`, so it is `λⱼ(Γ)` for some `j ≥ 1`.
    obtain ⟨j, hj⟩ : min (9 * c ^ 2) (c ^ 2 + d ^ 2) ∈ range (mixedEigenvalue volume
        (boxDomain a b) {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)}
        (fun _ ↦ 1) 0 0) := by
      rw [hrange]
      rcases min_choice (9 * c ^ 2) (c ^ 2 + d ^ 2) with h | h <;> rw [h]
      · exact ⟨1, 0, by rw [hform]; push_cast; ring⟩
      · exact ⟨0, 1, by rw [hform]; push_cast; ring⟩
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [h0] at hj
      exact hmin.ne hj
    rw [← hj]
    exact hmono (Nat.one_le_iff_ne_zero.2 hj0)

/-- *The least mixed eigenvalue of the unit square with one Dirichlet side* is
$`\lambda_0(\Gamma) = \pi^2 / 4`, for $`\Gamma = \{0\} \times (0, 1)` with the Neumann condition on
the other three sides. -/
theorem mixedEigenvalue_laplacian_boxDomain_zero_one_left_zero :
    mixedEigenvalue volume (boxDomain (0 : Fin 2 → ℝ) 1)
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 ∈ Ioo 0 1} (fun _ ↦ 1) 0 0 0 = π ^ 2 / 4 := by
  have h := mixedEigenvalue_laplacian_boxDomain_left_zero (a := 0) (b := 1)
    (fun _ ↦ zero_lt_one) W1p.isCompactOperator_value_boxDomain_zero_one
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, mul_one] at h
  rw [h]
  ring

/-- *The second mixed eigenvalue of the unit square with one Dirichlet side* is
$`\lambda_1(\Gamma) = 5 \pi^2 / 4 = (\pi / 2)^2 + \pi^2`, with eigenfunction
$`\sin(\pi x / 2) \cos(\pi y)`, for $`\Gamma = \{0\} \times (0, 1)` with the Neumann condition on
the other three sides. It is not $`9 \pi^2 / 4`, the second eigenvalue $`(3 \pi / 2)^2` of the
interval $`(0, 1)` with a Dirichlet condition at $`0`.
-/
theorem mixedEigenvalue_laplacian_boxDomain_zero_one_left_one :
    mixedEigenvalue volume (boxDomain (0 : Fin 2 → ℝ) 1)
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 ∈ Ioo 0 1} (fun _ ↦ 1) 0 0 1 =
      5 * π ^ 2 / 4 := by
  have h := mixedEigenvalue_laplacian_boxDomain_left_one (a := 0) (b := 1)
    (fun _ ↦ zero_lt_one) W1p.isCompactOperator_value_boxDomain_zero_one
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, mul_one, div_one] at h
  rw [h, min_eq_right (by nlinarith [Real.pi_pos])]
  ring

end TauCeti.PDE
