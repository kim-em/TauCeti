/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CourantFischer
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
import TauCeti.Analysis.InnerProductSpace.OrthonormalSplitting
import scripts.DocRoles

set_option doc.verso true

/-!
# Successive Rayleigh minima and the ordered eigenbasis of a compact form pair

Let $`P` be a compact form pair over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`: a compact
injective inclusion $`j : V \to H` of dense range and a bounded Hermitian form $`a` on $`V` whose
energy $`q(u) = \operatorname{re} a(u, u)` satisfies $`c \|u\|^2 \le q(u) + \omega \|j u\|^2` with
$`c > 0`. When $`V` and $`H` are complete and $`H` is infinite dimensional, this file constructs an
eigenbasis of the pair by *successive minimization*: $`u_0` minimizes $`q` on the sphere
$`\|j u\| = 1`, and $`u_n` minimizes $`q` on the part of that sphere where $`j u` is orthogonal to
$`j u_0, \ldots, j u_{n-1}`. The constraint of the $`n`-th step is
{forward}`TauCeti.CompactFormPair.successiveConstraint`, and
{forward}`TauCeti.CompactFormPair.IsSuccessiveMinima` says that every $`u_n` is such a minimizer.

* Each step is possible ({forward}`TauCeti.CompactFormPair.exists_isSuccessiveMinima`): when $`H` is
  infinite dimensional, the orthogonal complement of finitely many vectors meets the range of $`j`
  outside $`0`
  ({forward}`TauCeti.CompactFormPair.unitConstraint_orthogonal_nonempty_of_finiteDimensional`), so
  the constrained minimum of {name}`TauCeti.CompactFormPair.exists_isMinOn_energy_unitConstraint`
  exists.
* The images $`j u_n` are orthonormal and the eigenvalues $`\lambda_n = q(u_n)` are nondecreasing,
  since the spheres shrink.
* Every $`u_n` satisfies the *full* weak eigen-equation
  $`a(u_n, v) = \lambda_n \langle j u_n, j v \rangle` for every $`v : V`
  ({forward}`TauCeti.CompactFormPair.IsSuccessiveMinima.mem_formEigenspace`). The Euler–Lagrange
  equation of a constrained minimum only gives it for $`j v` orthogonal to
  $`j u_0, \ldots, j u_{n-1}`; for $`v = u_k` with $`k < n` both sides vanish by the Hermitian law
  and the equation of $`u_k`.
* $`\lambda_n \to +\infty`
  ({forward}`TauCeti.CompactFormPair.IsSuccessiveMinima.tendsto_energy_atTop`), because only
  finitely many eigenvectors with orthonormal images have eigenvalue below any bound
  ({name}`TauCeti.CompactFormPair.tendsto_eigenvalue_cofinite_atTop`).
* *Completeness*: the $`j u_n` form a Hilbert basis of $`H`
  ({forward}`TauCeti.CompactFormPair.IsSuccessiveMinima.hilbertBasis`). A nonzero $`v` with $`j v`
  orthogonal to every $`j u_n` would be a competitor at every step, giving
  $`\lambda_n \|j v\|^2 \le q(v)` for all $`n`, against $`\lambda_n \to +\infty`. For $`x \in H`
  orthogonal to every $`j u_n`, the solution $`w` of the shifted weak equation
  $`a(w, v) + \omega \langle j w, j v \rangle = \langle x, j v \rangle` has $`j w` orthogonal to
  every $`j u_n`, since
  $`a(u_n, \cdot) + \omega \langle j u_n, j \cdot \rangle = (\lambda_n + \omega) \langle j u_n, j \cdot \rangle`
  with $`\lambda_n + \omega > 0`; so $`w = 0`, and $`x` is orthogonal to the dense range of $`j`.

Together these give the ordered eigenbasis
({forward}`TauCeti.CompactFormPair.exists_ordered_eigenbasis`), which discharges the eigenbasis
hypothesis of Courant–Fischer: the successive minima are the min–max values
({forward}`TauCeti.CompactFormPair.IsSuccessiveMinima.energy_eq_rayleighMinMax`).

## References

* V. Ivrii, _Partial Differential Equations_, Chapter 13, §13.1, Theorem 4 and its proof.
* J. K. Hunter, _Notes on Partial Differential Equations_, Chapter 4, Theorem 4.25.
-/

public section

noncomputable section

open Filter RCLike Set Submodule
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (P : CompactFormPair 𝕜 V H)

/-! ### Spheres orthogonal to finitely many vectors -/

/-- If {lean}`H` is infinite dimensional, the constrained sphere of the orthogonal complement of a
finite-dimensional submodule {lean}`K` of {lean}`H` is nonempty: some $`u : V` has $`j u \bot K` and
$`\|j u\| = 1`. -/
theorem unitConstraint_orthogonal_nonempty_of_finiteDimensional (hH : ¬ FiniteDimensional 𝕜 H)
    (K : Submodule 𝕜 H) [FiniteDimensional 𝕜 K] : (P.unitConstraint Kᗮ).Nonempty := by
  refine unitConstraint_nonempty_iff.2 ?_
  by_contra! h
  -- Otherwise `u ↦ P_K (j u)` is injective, so `V` and the dense range of `j` are finite
  -- dimensional, hence the range of `j` is closed and equal to `H`.
  let f : V →ₗ[𝕜] K := K.orthogonalProjectionOnto.toLinearMap ∘ₗ (P.inclusion : V →ₗ[𝕜] H)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun u hu ↦ P.injective ?_
    rw [map_zero]
    exact h u (orthogonalProjectionOnto_eq_zero_iff.1 hu)
  have : FiniteDimensional 𝕜 V := Module.Finite.of_injective f hf
  have hclosed : IsClosed (range P.inclusion) := by
    simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
      (LinearMap.range (P.inclusion : V →ₗ[𝕜] H)).isClosed_of_finiteDimensional
  have hsurj : Function.Surjective P.inclusion := by
    rw [← range_eq_univ, ← hclosed.closure_eq, P.denseRange.closure_range]
  exact hH (Module.Finite.of_surjective (P.inclusion : V →ₗ[𝕜] H) hsurj)

/-! ### Successive constraints -/

/-- The constraint of the {lean}`n`-th successive minimum along $`u : \mathbb{N} \to V`: the
orthogonal complement in {lean}`H` of $`j u_0, \ldots, j u_{n-1}`. -/
def successiveConstraint (u : ℕ → V) (n : ℕ) : Submodule 𝕜 H :=
  (span 𝕜 (P.inclusion '' (u '' Iio n)))ᗮ

variable {P} {u : ℕ → V} {n : ℕ}

theorem successiveConstraint_def (u : ℕ → V) (n : ℕ) :
    P.successiveConstraint u n = (span 𝕜 (P.inclusion '' (u '' Iio n)))ᗮ :=
  (rfl)

@[simp]
theorem mem_successiveConstraint {x : H} :
    x ∈ P.successiveConstraint u n ↔ ∀ k < n, ⟪P.inclusion (u k), x⟫_𝕜 = 0 := by
  rw [successiveConstraint_def, ← image_comp]
  exact (mem_orthogonalBilin_span (B := innerₛₗ 𝕜)).trans forall_mem_image

variable (P u) in
@[simp]
theorem successiveConstraint_zero : P.successiveConstraint u 0 = ⊤ := by
  simp [successiveConstraint_def]

variable (P u) in
/-- The successive constraints shrink. -/
theorem antitone_successiveConstraint : Antitone (P.successiveConstraint u) :=
  fun _ _ hmn ↦ orthogonal_le (span_mono (image_mono (image_mono (Iio_subset_Iio hmn))))

variable (P u n) in
theorem isClosed_successiveConstraint : IsClosed (P.successiveConstraint u n : Set H) :=
  isClosed_orthogonal _

/-! ### Successive minima -/

variable (P) in
/-- $`u : \mathbb{N} \to V` is a sequence of *successive Rayleigh minimizers* of a compact form
pair: every $`u_n` minimizes the energy on the constrained sphere
$`\{u \mid \|j u\| = 1,\ j u \perp j u_0, \ldots, j u_{n-1}\}`. -/
def IsSuccessiveMinima (u : ℕ → V) : Prop :=
  ∀ n, u n ∈ P.unitConstraint (P.successiveConstraint u n) ∧
    IsMinOn P.energy (P.unitConstraint (P.successiveConstraint u n)) (u n)

theorem isSuccessiveMinima_iff :
    P.IsSuccessiveMinima u ↔ ∀ n, u n ∈ P.unitConstraint (P.successiveConstraint u n) ∧
      IsMinOn P.energy (P.unitConstraint (P.successiveConstraint u n)) (u n) :=
  Iff.rfl

variable (P) in
/-- *Successive minima exist* when {lean}`V` is complete and {lean}`H` is infinite dimensional. -/
theorem exists_isSuccessiveMinima [CompleteSpace V] (hH : ¬ FiniteDimensional 𝕜 H) :
    ∃ u : ℕ → V, P.IsSuccessiveMinima u := by
  obtain ⟨u, hu⟩ := seq_of_forall_finite_exists (P := fun (c : V) (t : Set V) ↦
      c ∈ P.unitConstraint (span 𝕜 (P.inclusion '' t))ᗮ ∧
        IsMinOn P.energy (P.unitConstraint (span 𝕜 (P.inclusion '' t))ᗮ) c) fun t ht ↦
    have : FiniteDimensional 𝕜 (span 𝕜 (P.inclusion '' t)) :=
      FiniteDimensional.span_of_finite 𝕜 (ht.image _)
    P.exists_isMinOn_energy_unitConstraint _ (isClosed_orthogonal _)
      (P.unitConstraint_orthogonal_nonempty_of_finiteDimensional hH _)
  exact ⟨u, isSuccessiveMinima_iff.2 fun n ↦ by simpa only [successiveConstraint_def] using hu n⟩

namespace IsSuccessiveMinima

variable (hu : P.IsSuccessiveMinima u)
include hu

theorem mem_unitConstraint (n : ℕ) : u n ∈ P.unitConstraint (P.successiveConstraint u n) :=
  (hu n).1

theorem isMinOn (n : ℕ) :
    IsMinOn P.energy (P.unitConstraint (P.successiveConstraint u n)) (u n) :=
  (hu n).2

theorem norm_inclusion (n : ℕ) : ‖P.inclusion (u n)‖ = 1 :=
  (CompactFormPair.mem_unitConstraint.1 (hu.mem_unitConstraint n)).2

theorem inclusion_mem_successiveConstraint (n : ℕ) :
    P.inclusion (u n) ∈ P.successiveConstraint u n :=
  (CompactFormPair.mem_unitConstraint.1 (hu.mem_unitConstraint n)).1

theorem ne_zero (n : ℕ) : u n ≠ 0 :=
  fun h ↦ by simpa [h] using hu.norm_inclusion n

/-- The images $`j u_n` of successive minimizers are orthonormal. -/
theorem orthonormal : Orthonormal 𝕜 fun n ↦ P.inclusion (u n) := by
  have h {k n : ℕ} (hkn : k < n) : ⟪P.inclusion (u k), P.inclusion (u n)⟫_𝕜 = 0 :=
    mem_successiveConstraint.1 (hu.inclusion_mem_successiveConstraint n) k hkn
  refine ⟨hu.norm_inclusion, fun k n hkn ↦ ?_⟩
  rcases lt_or_gt_of_ne hkn with hlt | hlt
  · exact h hlt
  · rw [inner_eq_zero_symm]
    exact h hlt

/-- The successive minima $`\lambda_n = q(u_n)` are nondecreasing. -/
theorem monotone_energy : Monotone fun n ↦ P.energy (u n) :=
  monotone_nat_of_le_succ fun n ↦ hu.isMinOn n
    (unitConstraint_mono (P.antitone_successiveConstraint u n.le_succ)
      (hu.mem_unitConstraint (n + 1)))

/-- *The full eigen-equation.* Every successive minimizer $`u_n` is a variational eigenvector with
eigenvalue $`\lambda_n = q(u_n)`: $`a(u_n, v) = \lambda_n \langle j u_n, j v \rangle` for every
$`v : V`, not only for the {lean}`v` with $`j v` orthogonal to $`j u_0, \ldots, j u_{n-1}`. -/
theorem mem_formEigenspace (n : ℕ) : u n ∈ P.formEigenspace (P.energy (u n)) := by
  induction n using Nat.strong_induction_on with | _ n ih
  have hon := hu.orthonormal
  have hon' : Orthonormal 𝕜 fun k : Fin n ↦ P.inclusion (u k) :=
    hon.comp _ Fin.val_injective
  -- The earlier eigenvectors are invisible to `a(uₙ, ·)` and to `⟪j uₙ, j ·⟫`.
  have hinner (k : Fin n) : ⟪P.inclusion (u n), P.inclusion (u k)⟫_𝕜 = 0 :=
    hon.2 k.isLt.ne'
  have hform (k : Fin n) : P.form (u n) (u k) = 0 := by
    rw [P.hermitian, CompactFormPair.mem_formEigenspace.1 (ih k k.isLt),
      inner_eq_zero_symm.1 (hinner k), mul_zero, star_zero]
  refine CompactFormPair.mem_formEigenspace.2 fun v ↦ ?_
  -- Split off the components of `v` along `u₀, …, uₙ₋₁`.
  set c : Fin n → 𝕜 := fun k ↦ ⟪P.inclusion (u k), P.inclusion v⟫_𝕜
  set w := v - ∑ k, c k • u k
  have hw : P.inclusion w ∈ P.successiveConstraint u n := by
    have h : P.inclusion w ∈ (span 𝕜 (range fun k : Fin n ↦ P.inclusion (u k)))ᗮ := by
      simpa only [w, c, map_sub, map_sum, map_smul] using
        hon'.sub_sum_inner_smul_mem_orthogonal (P.inclusion v)
    exact mem_successiveConstraint.2 fun m hm ↦ mem_orthogonal_span_range_iff.1 h ⟨m, hm⟩
  have hEL := form_apply_eq_mul_inner_of_isMinOn (hu.mem_unitConstraint n) (hu.isMinOn n) hw
  have hv : v = w + ∑ k, c k • u k := by simp [w]
  rw [hv, map_add, map_add, inner_add_right, hEL, map_sum, map_sum, inner_sum]
  simp [hform, hinner, inner_smul_right]

/-- *The successive minima tend to $`+\infty`.* -/
theorem tendsto_energy_atTop : Tendsto (fun n ↦ P.energy (u n)) atTop atTop :=
  Nat.cofinite_eq_atTop ▸ tendsto_eigenvalue_cofinite_atTop hu.orthonormal hu.mem_formEigenspace

/-- A form-domain vector {lean}`v` with $`j v` orthogonal to every $`j u_n` is zero. -/
theorem eq_zero_of_forall_inner_eq_zero {v : V}
    (hv : ∀ n, ⟪P.inclusion (u n), P.inclusion v⟫_𝕜 = 0) : v = 0 := by
  -- Otherwise `v` competes at every step: `λₙ ‖j v‖² ≤ q(v)` for every `n`, against `λₙ → +∞`.
  by_contra hv0
  have hj := P.norm_inclusion_pos hv0
  obtain ⟨n, hn⟩ := (hu.tendsto_energy_atTop.eventually_gt_atTop
    (P.energy v / ‖P.inclusion v‖ ^ 2)).exists
  have h := mul_norm_sq_le_energy_of_isMinOn (hu.isMinOn n)
    (mem_successiveConstraint.2 fun k _ ↦ hv k)
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith

/-- *Completeness.* When {lean}`V` is complete, the orthogonal complement of the span of the images
$`j u_n` of successive minimizers is trivial. -/
theorem orthogonal_span_eq_bot [CompleteSpace V] :
    (span 𝕜 (range fun n ↦ P.inclusion (u n)))ᗮ = ⊥ := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_mul_norm_sq_le_energy_add
  have hunit := ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm P.inclusion hc
    le_rfl fun u ↦ by simpa only [energy_def] using h u
  set a := ContinuousLinearMap.shiftedForm P.inclusion P.form ω
  refine eq_bot_iff.2 fun x hx ↦ (mem_bot 𝕜).2 ?_
  have hx' (n : ℕ) : ⟪x, P.inclusion (u n)⟫_𝕜 = 0 := by
    rw [inner_eq_zero_symm]
    exact inner_right_of_mem_orthogonal (subset_span (mem_range_self n)) hx
  -- The solution `w` of `a(w, v) + ω ⟪j w, j v⟫ = ⟪x, j v⟫` vanishes.
  have hsol (v : V) :
      a (InnerProductSpace.formSolutionMap a hunit P.inclusion x) v = ⟪x, P.inclusion v⟫_𝕜 :=
    InnerProductSpace.apply_formSolutionMap a hunit P.inclusion x v
  generalize InnerProductSpace.formSolutionMap a hunit P.inclusion x = w at hsol
  have hw : w = 0 := by
    refine hu.eq_zero_of_forall_inner_eq_zero fun n ↦ ?_
    have hpos : 0 < P.energy (u n) + ω :=
      neg_lt_iff_pos_add.1 (neg_lt_of_formEigenspace_ne_bot hc h
        ((Submodule.ne_bot_iff _).2 ⟨u n, hu.mem_formEigenspace n, hu.ne_zero n⟩))
    have h1 : a (u n) w = ((P.energy (u n) + ω : ℝ) : 𝕜) *
        ⟪P.inclusion (u n), P.inclusion w⟫_𝕜 := by
      rw [ContinuousLinearMap.shiftedForm_apply,
        CompactFormPair.mem_formEigenspace.1 (hu.mem_formEigenspace n),
        ofReal_add, add_mul]
    have h2 : a (u n) w = 0 := by
      rw [ContinuousLinearMap.shiftedForm_eq_star P.inclusion P.hermitian ω, hsol, hx', star_zero]
    rw [h2, eq_comm, mul_eq_zero] at h1
    exact h1.resolve_left (ofReal_ne_zero.2 hpos.ne')
  have h0 (v : V) : ⟪x, P.inclusion v⟫_𝕜 = 0 := by
    rw [← hsol v, hw]
    simp
  exact P.denseRange.eq_zero_of_inner_left 𝕜 h0

variable [CompleteSpace V] [CompleteSpace H]

/-- The Hilbert basis of {lean}`H` formed by the images $`j u_n` of successive minimizers
({forward}`TauCeti.CompactFormPair.IsSuccessiveMinima.coe_hilbertBasis`). -/
def hilbertBasis : HilbertBasis ℕ 𝕜 H :=
  HilbertBasis.mkOfOrthogonalEqBot hu.orthonormal hu.orthogonal_span_eq_bot

@[simp]
theorem coe_hilbertBasis : ⇑hu.hilbertBasis = fun n ↦ P.inclusion (u n) :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- *The successive minima are the min–max values*: $`q(u_n)` is the infimum, over the
$`(n + 1)`-dimensional subspaces $`M` of {lean}`V`, of the largest Rayleigh quotient on $`M`. -/
theorem energy_eq_rayleighMinMax (n : ℕ) : P.energy (u n) = P.rayleighMinMax ⊤ n :=
  eigenvalue_eq_rayleighMinMax hu.hilbertBasis (by simp) hu.monotone_energy
    hu.mem_formEigenspace n

end IsSuccessiveMinima

variable (P) in
/-- *The ordered eigenbasis of a compact form pair.* If {lean}`V` and {lean}`H` are complete and
{lean}`H` is infinite dimensional, there are $`u_n \in V` whose images $`j u_n` form a Hilbert basis
of {lean}`H`, and nondecreasing reals $`\lambda_n \to +\infty`, such that
$`a(u_n, v) = \lambda_n \langle j u_n, j v \rangle` for every $`n` and every $`v : V`. -/
theorem exists_ordered_eigenbasis [CompleteSpace V] [CompleteSpace H]
    (hH : ¬ FiniteDimensional 𝕜 H) :
    ∃ (b : HilbertBasis ℕ 𝕜 H) (u : ℕ → V) (lam : ℕ → ℝ), (∀ n, P.inclusion (u n) = b n) ∧
      Monotone lam ∧ Tendsto lam atTop atTop ∧ ∀ n, u n ∈ P.formEigenspace (lam n) := by
  obtain ⟨u, hu⟩ := P.exists_isSuccessiveMinima hH
  exact ⟨hu.hilbertBasis, u, fun n ↦ P.energy (u n), by simp, hu.monotone_energy,
    hu.tendsto_energy_atTop, hu.mem_formEigenspace⟩

end CompactFormPair

end TauCeti
