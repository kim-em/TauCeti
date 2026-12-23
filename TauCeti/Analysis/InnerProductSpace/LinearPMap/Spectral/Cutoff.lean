/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Order.Northcott
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectrumParts
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral cutoffs of operators with compact resolvent

Let $`A` be a partial linear map on an inner product space with compact resolvent. If $`v` is an
orthonormal family of eigenvectors of $`A`, with $`A(v(i)) = \lambda(i) \cdot v(i)`, then for every
$`R` only finitely many eigenvalues satisfy $`\|\lambda(i)\| \le R`: the norm of the eigenvalue
family is a Northcott function
({forward}`LinearPMap.HasCompactResolvent.northcott_norm_of_orthonormal`). Indeed the compact
resolvent $`R(z)` acts on $`v(i)` as multiplication by $`(z - \lambda(i))^{-1}`, and a compact
operator has only finitely many orthonormal eigenvectors with eigenvalue of norm at least
$`\delta > 0` ({name}`IsCompactOperator.finite_setOf_le_norm_of_orthonormal`). So a spectral cutoff
of such an operator, keeping the eigenbasis vectors with eigenvalues of norm at most $`R`, keeps
only finitely many of them, and $`0` is isolated among the eigenvalues.

For a symmetric operator with a Hilbert basis $`b` of eigenvectors with real eigenvalues
$`\lambda(k)`, the Parseval expansions
$`\operatorname{re} \langle A(u), u\rangle = \sum \lambda(k) \|\langle b(k), u\rangle\|^2` and
$`\|A(u)\|^2 = \sum \lambda(k)^2 \|\langle b(k), u\rangle\|^2` give the lower bounds of a spectral
cutoff: if the coefficients of $`u` vanish on all eigenvalues below $`c`, then
$`c \|u\|^2 \le \operatorname{re} \langle A(u), u\rangle`, and if they vanish on all eigenvalues of
absolute value below $`c`, then $`c \|u\| \le \|A u\|`. With compact resolvent these give positive
spectral gaps, the least positive eigenvalue for the quadratic form and the least nonzero absolute
value of an eigenvalue for the norm. For a nonnegative operator the eigenvectors with nonpositive
eigenvalues span its kernel.

The same expansion controls the _spectral truncation_ of a nonnegative symmetric operator $`A`. Let
$`\Pi_R`, the projection {name}`HilbertBasis.projection` of $`b` onto
$`\{k \mid \lambda(k) \le R\}`, be the coordinate projection onto the eigenvectors with eigenvalues
at most $`R` ({name}`HilbertBasis.projection`). With compact resolvent it has finite rank, and for
every bounded operator $`T` the truncation $`T \circ \Pi_R` approximates $`T` on the domain of $`A`:

$`R \|T(u) - T(\Pi_R(u))\|^2 \le \|T\|^2 \operatorname{re} \langle A(u), u\rangle`.

Measured in the form norm $`(\operatorname{re} \langle A(u), u\rangle)^{1/2}` on the domain of $`A`,
the error is at most $`\|T\| / \sqrt{R}`. This is how a bounded operator is replaced by finite-rank
operators built from finitely many eigenvectors, up to an error controlled in the form norm.

## Main results

* {forward}`LinearPMap.HasCompactResolvent.northcott_norm_of_orthonormal`: the eigenvalues attached
  to an orthonormal family of eigenvectors of an operator with compact resolvent have only finitely
  many members of norm at most $`R`, for every $`R`.
* {forward}`LinearPMap.HasCompactResolvent.exists_pos_forall_norm_lt_imp_eq_zero`: $`0` is isolated
  among the eigenvalues attached to an orthonormal family of eigenvectors.
* {forward}`LinearPMap.IsFormalAdjoint.mul_norm_sq_le_re_inner_of_hilbertBasis`: the lower bound
  $`c \|u\|^2 \le \operatorname{re} \langle A(u), u\rangle` for $`u` orthogonal to the eigenbasis
  vectors with eigenvalues below $`c`.
* {forward}`LinearPMap.IsFormalAdjoint.mul_norm_le_norm_apply_of_hilbertBasis`: the lower bound
  $`c \|u\| \le \|A u\|` for $`u` orthogonal to the eigenbasis vectors with eigenvalues of absolute
  value below $`c`.
* {forward}`LinearPMap.IsFormalAdjoint.hasSum_re_inner_of_hilbertBasis`: the quadratic form
  $`\operatorname{re} \langle A(u), u\rangle` as the Parseval sum
  $`\sum \lambda(k) \|\langle b(k), u\rangle\|^2`.
* {forward}`LinearPMap.mem_pointSpectrum_of_hilbertBasis`,
  {forward}`LinearPMap.IsFormalAdjoint.pointSpectrum_eq_range_of_hilbertBasis`: the eigenvalues of a
  symmetric operator with an eigenbasis are the eigenvalues of the basis vectors.
* {forward}`LinearPMap.IsFormalAdjoint.mul_norm_projection_sq_le_re_inner`,
  {forward}`LinearPMap.IsFormalAdjoint.mul_norm_apply_sub_apply_projection_sq_le_re_inner`: the
  spectral truncation estimate above, for nonnegative eigenvalues.
* {forward}`LinearPMap.HasCompactResolvent.finite_setOf_le`,
  {forward}`LinearPMap.HasCompactResolvent.exists_finset_projection_setOf_le_apply_eq_sum`,
  {forward}`LinearPMap.HasCompactResolvent.hasFiniteRange_projection_setOf_le`: with compact
  resolvent and eigenvalues bounded below, only finitely many eigenvalues are at most $`R`, and the
  spectral truncation $`\Pi_R` is a finite sum of rank-one maps, so it has finite rank.
* {forward}`LinearPMap.HasCompactResolvent.exists_pos_mul_norm_sq_le_re_inner`,
  {forward}`LinearPMap.HasCompactResolvent.exists_pos_mul_norm_le_norm_apply`: positive spectral
  gaps on the complement of the eigenvectors with nonpositive, respectively zero, eigenvalues.

## References

* M. Reed and B. Simon, _Methods of Modern Mathematical Physics IV: Analysis of Operators_,
  §XIII.14.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {A : E →ₗ.[𝕜] E}

/-- If {lean}`A` has compact resolvent and {lean}`v` is an orthonormal family of eigenvectors of
{lean}`A`, with $`A(v(i)) = \lambda(i) \cdot v(i)`, then for every $`R` only finitely many
eigenvalues satisfy $`\|\lambda(i)\| \le R`. -/
theorem HasCompactResolvent.northcott_norm_of_orthonormal (h : A.HasCompactResolvent)
    {ι : Type*} {v : ι → E} (hv : Orthonormal 𝕜 v) {lam : ι → 𝕜}
    (hA : ∀ i, ∃ hi : v i ∈ A.domain, A ⟨v i, hi⟩ = lam i • v i) :
    Northcott fun i ↦ ‖lam i‖ where
  finite_le R := by
    obtain ⟨z, hz, hK⟩ := hasCompactResolvent_def.mp h
    have hR (i : ι) : A.resolvent z (v i) = (z - lam i)⁻¹ • v i := by
      obtain ⟨hi, hAi⟩ := hA i
      exact resolvent_apply_of_apply_eq_smul hz ⟨v i, hi⟩ hAi
    -- `z` lies in the resolvent set, so it is not an eigenvalue.
    have hne (i : ι) : z - lam i ≠ 0 := by
      obtain ⟨hi, hAi⟩ := hA i
      exact sub_ne_zero_of_apply_eq_smul hz ⟨v i, hi⟩ (hv.ne_zero i) hAi
    set M := ‖z‖ + |R| + 1
    have hM : 0 < M := by positivity
    refine (hK.finite_setOf_le_norm_of_orthonormal (T := (A.resolvent z : E →ₗ[𝕜] E)) hv hR
      (inv_pos.2 hM)).subset fun i (hi : ‖lam i‖ ≤ R) ↦ ?_
    have hle : ‖z - lam i‖ ≤ M :=
      (norm_sub_le z (lam i)).trans (by linarith [le_abs_self R])
    simpa only [Set.mem_ofPred_eq, norm_inv] using inv_anti₀ (norm_pos_iff.2 (hne i)) hle

/-- If {lean}`A` has compact resolvent and {lean}`v` is an orthonormal family of eigenvectors of
{lean}`A` with eigenvalues $`\lambda(i)`, then $`0` is isolated among these eigenvalues: there is
$`c > 0`, the least norm of a nonzero eigenvalue when one exists, such that $`\|\lambda(i)\| < c`
forces $`\lambda(i) = 0`. -/
theorem HasCompactResolvent.exists_pos_forall_norm_lt_imp_eq_zero (h : A.HasCompactResolvent)
    {ι : Type*} {v : ι → E} (hv : Orthonormal 𝕜 v) {lam : ι → 𝕜}
    (hA : ∀ i, ∃ hi : v i ∈ A.domain, A ⟨v i, hi⟩ = lam i • v i) :
    ∃ c > 0, ∀ i, ‖lam i‖ < c → lam i = 0 := by
  by_cases hne : ∃ i, lam i ≠ 0
  · have := h.northcott_norm_of_orthonormal hv hA
    obtain ⟨i₀, hi₀ : lam i₀ ≠ 0, hmin⟩ :=
      Northcott.exists_min_image (fun i ↦ ‖lam i‖) {i | lam i ≠ 0} hne
    exact ⟨‖lam i₀‖, norm_pos_iff.2 hi₀, fun i hi ↦ not_not.1 fun hi' ↦ hi.not_ge (hmin i hi')⟩
  · exact ⟨1, one_pos, fun i _ ↦ not_not.1 fun hi ↦ hne ⟨i, hi⟩⟩

section HilbertBasis

variable {κ : Type*} (b : HilbertBasis κ 𝕜 E) {lam : κ → ℝ}

/-- The eigenvalue $`\lambda(k)` of a basis vector of a Hilbert basis {lean}`b` of eigenvectors,
$`A(b(k)) = \lambda(k) \cdot b(k)`, is in the point spectrum of {lean}`A`. -/
theorem mem_pointSpectrum_of_hilbertBasis
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) (k : κ) :
    (lam k : 𝕜) ∈ A.pointSpectrum :=
  have ⟨hk, hAk⟩ := hb k
  mem_pointSpectrum_iff_exists.2 ⟨⟨b k, hk⟩, b.orthonormal.ne_zero k, hAk⟩

/-- The eigenvalues of a symmetric operator {lean}`A` with a Hilbert basis {lean}`b` of
eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with $`\lambda(k)` real, are exactly the
$`\lambda(k)`. -/
theorem IsFormalAdjoint.pointSpectrum_eq_range_of_hilbertBasis (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) :
    A.pointSpectrum = Set.range fun k ↦ (lam k : 𝕜) := by
  ext z
  refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ mem_pointSpectrum_of_hilbertBasis b hb k⟩
  -- The eigenvector `x` has a nonzero coefficient `⟪b k, x⟫`, and `z ⟪b k, x⟫ = λ k ⟪b k, x⟫`.
  obtain ⟨x, hx0, hx⟩ := mem_pointSpectrum_iff_exists.1 hz
  obtain ⟨k, hk⟩ := b.exists_inner_ne_zero hx0
  obtain ⟨hk', hAk⟩ := hb k
  have hsymm := hA ⟨b k, hk'⟩ x
  simp only [hAk, hx, inner_smul_left, inner_smul_right, conj_ofReal] at hsymm
  exact ⟨k, mul_right_cancel₀ hk hsymm⟩

/-- *Parseval for the quadratic form.* Let {lean}`A` be symmetric with a Hilbert basis {lean}`b` of
eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with $`\lambda(k)` real. For {lean}`u` in the
domain, the quadratic form $`\operatorname{re} \langle A(u), u\rangle` is the sum
$`\sum \lambda(k) \|\langle b(k), u\rangle\|^2`. -/
theorem IsFormalAdjoint.hasSum_re_inner_of_hilbertBasis (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) (u : A.domain) :
    HasSum (fun k ↦ lam k * ‖⟪b k, (u : E)⟫_𝕜‖ ^ 2) (re ⟪A u, (u : E)⟫_𝕜) := by
  have hterm (k : κ) : ⟪A u, b k⟫_𝕜 * ⟪b k, (u : E)⟫_𝕜 =
      ((lam k * ‖⟪b k, (u : E)⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    obtain ⟨hk, hAk⟩ := hb k
    have h1 := hA u ⟨b k, hk⟩
    simp only at h1
    rw [h1, hAk, inner_smul_right, ← inner_conj_symm (u : E) (b k), mul_assoc, RCLike.conj_mul]
    push_cast
    ring
  simpa only [hterm, ofReal_re] using hasSum_re _ (b.hasSum_inner_mul_inner (A u) u)

/-- Let {lean}`A` be symmetric with a Hilbert basis {lean}`b` of eigenvectors,
$`A(b(k)) = \lambda(k) \cdot b(k)` with $`\lambda(k)` real. If the coefficients
$`\langle b(k), u\rangle` of {lean}`u` in the domain vanish whenever $`\lambda(k) < c`, then
$`c \|u\|^2 \le \operatorname{re} \langle A(u), u\rangle`. -/
theorem IsFormalAdjoint.mul_norm_sq_le_re_inner_of_hilbertBasis (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {c : ℝ} (u : A.domain)
    (hu : ∀ k, lam k < c → ⟪b k, (u : E)⟫_𝕜 = 0) :
    c * ‖(u : E)‖ ^ 2 ≤ re ⟪A u, (u : E)⟫_𝕜 := by
  refine hasSum_le (fun k ↦ ?_) ((b.hasSum_norm_inner_sq u).mul_left c)
    (hA.hasSum_re_inner_of_hilbertBasis b hb u)
  rcases lt_or_ge (lam k) c with hk | hk
  · simp [hu k hk]
  · exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

/-- *Spectral cutoff estimate.* Let {lean}`A` be symmetric with a Hilbert basis {lean}`b` of
eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with $`\lambda(k)` real. If the coefficients
$`\langle b(k), u\rangle` of {lean}`u` in the domain vanish whenever $`|\lambda(k)| < c`, then
$`c \|u\| \le \|A u\|`. -/
theorem IsFormalAdjoint.mul_norm_le_norm_apply_of_hilbertBasis (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {c : ℝ} (u : A.domain)
    (hu : ∀ k, |lam k| < c → ⟪b k, (u : E)⟫_𝕜 = 0) :
    c * ‖(u : E)‖ ≤ ‖A u‖ := by
  rcases lt_or_ge c 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg hc.le (norm_nonneg _)).trans (norm_nonneg _)
  -- The coefficients of `A u` are `λ k ⟪b k, u⟫`; compare the two Parseval sums.
  have hcoef (k : κ) : ⟪b k, A u⟫_𝕜 = (lam k : 𝕜) * ⟪b k, (u : E)⟫_𝕜 := by
    obtain ⟨hk, hAk⟩ := hb k
    have h1 := hA ⟨b k, hk⟩ u
    simp only at h1
    rw [← h1, hAk, inner_smul_left, conj_ofReal]
  have hsq : (c * ‖(u : E)‖) ^ 2 ≤ ‖A u‖ ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun k ↦ ?_) ((b.hasSum_norm_inner_sq u).mul_left (c ^ 2))
      (b.hasSum_norm_inner_sq (A u))
    rw [hcoef, norm_mul, norm_ofReal, mul_pow]
    rcases lt_or_ge |lam k| c with hk | hk
    · simp [hu k hk]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hk 2) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _) two_ne_zero).1 hsq

/-- *Spectral gap of the quadratic form.* Let {lean}`A` be symmetric with compact resolvent and with
a Hilbert basis {lean}`b` of eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with $`\lambda(k)`
real. There is $`c > 0` such that $`c \|u\|^2 \le \operatorname{re} \langle A(u), u\rangle` for
every $`u` in the domain orthogonal to the eigenbasis vectors with nonpositive eigenvalues. When
there is a positive eigenvalue, $`c` can be taken to be the least one. -/
theorem HasCompactResolvent.exists_pos_mul_norm_sq_le_re_inner (h : A.HasCompactResolvent)
    (hA : A.IsFormalAdjoint A) (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) :
    ∃ c > 0, ∀ u : A.domain, (∀ k, lam k ≤ 0 → ⟪b k, (u : E)⟫_𝕜 = 0) →
      c * ‖(u : E)‖ ^ 2 ≤ re ⟪A u, (u : E)⟫_𝕜 := by
  obtain ⟨c, hc, hgap⟩ := h.exists_pos_forall_norm_lt_imp_eq_zero b.orthonormal hb
  refine ⟨c, hc, fun u hu ↦ hA.mul_norm_sq_le_re_inner_of_hilbertBasis b hb u fun k hk ↦ hu k ?_⟩
  -- No eigenvalue lies in `(0, c)`.
  exact not_lt.1 fun hk' ↦
    hk'.ne' (ofReal_eq_zero.1 (hgap k (by rwa [norm_ofReal, abs_of_pos hk'])))

/-- *Spectral gap on the kernel complement.* Let {lean}`A` be symmetric with compact resolvent and
with a Hilbert basis {lean}`b` of eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with
$`\lambda(k)` real. There is $`c > 0` such that $`c \|u\| \le \|A u\|` for every $`u` in the domain
orthogonal to the eigenbasis vectors with eigenvalue zero. When there is a nonzero eigenvalue, $`c`
can be taken to be the least absolute value of one. -/
theorem HasCompactResolvent.exists_pos_mul_norm_le_norm_apply (h : A.HasCompactResolvent)
    (hA : A.IsFormalAdjoint A) (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) :
    ∃ c > 0, ∀ u : A.domain, (∀ k, lam k = 0 → ⟪b k, (u : E)⟫_𝕜 = 0) →
      c * ‖(u : E)‖ ≤ ‖A u‖ := by
  obtain ⟨c, hc, hgap⟩ := h.exists_pos_forall_norm_lt_imp_eq_zero b.orthonormal hb
  exact ⟨c, hc, fun u hu ↦ hA.mul_norm_le_norm_apply_of_hilbertBasis b hb u fun k hk ↦
    hu k (ofReal_eq_zero.1 (hgap k (by rwa [norm_ofReal])))⟩

/-- *Spectral truncation of a nonnegative operator.* Let {lean}`A` be symmetric with a Hilbert basis
{lean}`b` of eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with $`\lambda(k) \ge 0`. For every
{lean}`R` and every {lean}`u` in the domain, the part of {lean}`u` along the eigenvectors with
eigenvalues greater than {lean}`R` satisfies
$`R \|P(u)\|^2 \le \operatorname{re} \langle A(u), u\rangle`, where $`P` is the projection
{name}`HilbertBasis.projection` of $`b` onto $`\{k \mid R < \lambda(k)\}`. -/
theorem IsFormalAdjoint.mul_norm_projection_sq_le_re_inner (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) (hlam : ∀ k, 0 ≤ lam k)
    (R : ℝ) (u : A.domain) :
    R * ‖b.projection {k | R < lam k} u‖ ^ 2 ≤ re ⟪A u, (u : E)⟫_𝕜 :=
  b.mul_norm_projection_sq_le _ (fun _ hk ↦ le_of_lt hk) (fun k _ ↦ hlam k)
    (hA.hasSum_re_inner_of_hilbertBasis b hb u)

/-- *Truncation estimate for a nonnegative operator.* Let {lean}`A` be symmetric with a Hilbert
basis {lean}`b` of eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with $`\lambda(k) \ge 0`, and
let $`\Pi_R`, the projection {name}`HilbertBasis.projection` of $`b` onto
$`\{k \mid \lambda(k) \le R\}`, be its spectral truncation at {lean}`R`. Every bounded operator
{lean}`T` satisfies
$`R \|T(u) - T(\Pi_R(u))\|^2 \le \|T\|^2 \operatorname{re} \langle A(u), u\rangle` for {lean}`u` in
the domain of {lean}`A`. -/
theorem IsFormalAdjoint.mul_norm_apply_sub_apply_projection_sq_le_re_inner
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (hA : A.IsFormalAdjoint A)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) (hlam : ∀ k, 0 ≤ lam k)
    (T : E →L[𝕜] F) (R : ℝ) (u : A.domain) :
    R * ‖T u - T (b.projection {k | lam k ≤ R} u)‖ ^ 2 ≤ ‖T‖ ^ 2 * re ⟪A u, (u : E)⟫_𝕜 := by
  have hcompl : {k | R < lam k} = {k | lam k ≤ R}ᶜ := by
    ext k
    simp
  have hsub : T u - T (b.projection {k | lam k ≤ R} u) = T (b.projection {k | R < lam k} u) := by
    simp [hcompl, b.projection_compl]
  have hform := hA.hasSum_re_inner_of_hilbertBasis b hb u
  rw [hsub]
  rcases le_or_gt 0 R with hR | hR
  · exact b.mul_norm_apply_projection_sq_le _ T hR (fun _ hk ↦ le_of_lt hk) (fun k _ ↦ hlam k)
      hform
  -- For `R < 0` the left side is nonpositive and the quadratic form is nonnegative.
  exact (mul_nonpos_of_nonpos_of_nonneg hR.le (sq_nonneg _)).trans
    (mul_nonneg (sq_nonneg _) (hform.nonneg fun k ↦ mul_nonneg (hlam k) (sq_nonneg _)))

/-- *Spectral windows are finite.* Let {lean}`A` have compact resolvent and a Hilbert basis
{lean}`b` of eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with real eigenvalues bounded below by
{lean}`m`. Then for every {lean}`R` only finitely many eigenvalues satisfy $`\lambda(k) \le R`. -/
theorem HasCompactResolvent.finite_setOf_le (h : A.HasCompactResolvent)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {m : ℝ}
    (hlam : ∀ k, m ≤ lam k) (R : ℝ) : {k | lam k ≤ R}.Finite := by
  refine ((h.northcott_norm_of_orthonormal b.orthonormal hb).finite_le (max R (-m))).subset ?_
  intro k (hk : lam k ≤ R)
  simp only [Set.mem_ofPred_eq, norm_ofReal, abs_le]
  constructor <;> linarith [hlam k, le_max_left R (-m), le_max_right R (-m)]

/-- *Spectral truncations are finite sums.* Let {lean}`A` have compact resolvent and a Hilbert basis
{lean}`b` of eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with real eigenvalues bounded below by
{lean}`m`. Then for every {lean}`R` there is a finite set $`S` of indices, exactly those with
$`\lambda(k) \le R`, such that the spectral truncation
{lean}`b.projection {k | lam k ≤ R}` sends each $`f` to
$`\sum_{k \in S} \langle b(k), f \rangle \, b(k)`. -/
theorem HasCompactResolvent.exists_finset_projection_setOf_le_apply_eq_sum
    (h : A.HasCompactResolvent)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {m : ℝ}
    (hlam : ∀ k, m ≤ lam k) (R : ℝ) :
    ∃ S : Finset κ, (∀ k, k ∈ S ↔ lam k ≤ R) ∧
      ∀ f, b.projection {k | lam k ≤ R} f = ∑ k ∈ S, ⟪b k, f⟫_𝕜 • b k := by
  obtain ⟨S, hS⟩ : ∃ S : Finset κ, (S : Set κ) = {k | lam k ≤ R} :=
    ⟨_, (h.finite_setOf_le b hb hlam R).coe_toFinset⟩
  exact ⟨S, fun k ↦ by simpa using Set.ext_iff.1 hS k, fun f ↦ by rw [← hS, b.projection_eq_sum]⟩

/-- *Spectral truncations have finite rank.* Let {lean}`A` have compact resolvent and a Hilbert
basis {lean}`b` of eigenvectors, $`A(b(k)) = \lambda(k) \cdot b(k)` with real eigenvalues bounded
below by {lean}`m`. Then for every {lean}`R` the spectral truncation
{lean}`b.projection {k | lam k ≤ R}` has finite rank. -/
theorem HasCompactResolvent.hasFiniteRange_projection_setOf_le (h : A.HasCompactResolvent)
    (hb : ∀ k, ∃ hk : b k ∈ A.domain, A ⟨b k, hk⟩ = (lam k : 𝕜) • b k) {m : ℝ}
    (hlam : ∀ k, m ≤ lam k) (R : ℝ) :
    (b.projection {k | lam k ≤ R} : E →ₗ[𝕜] E).HasFiniteRange :=
  b.hasFiniteRange_projection _ (h.finite_setOf_le b hb hlam R)

end HilbertBasis

end LinearPMap
