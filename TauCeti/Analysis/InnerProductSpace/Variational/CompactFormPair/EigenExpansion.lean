/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Variational.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvector expansions on a compact form pair

Let $`P` be a compact form pair over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` with complete form
domain $`V`: a compact injective inclusion $`j : V \to H` of dense range and a bounded Hermitian
form $`a` on $`V` whose energy $`q(u) = \operatorname{re} a(u, u)` satisfies
$`c \|u\|^2 \le q(u) + \omega \|j(u)\|^2` with $`c > 0`. Suppose that $`H` has a Hilbert basis $`b`
of images $`b(k) = j(u(k))` of variational eigenvectors,
$`a(u(k), v) = \lambda(k) \langle j(u(k)), j(v)\rangle` for every $`v`, with any index type and in
any order. This file describes $`V`, $`a` and $`q` in the coordinates $`\langle b(k), x\rangle` of
$`H`:

* every $`w : V` is the sum of its *eigenvector expansion*
  $`w = \sum \langle b(k), j(w)\rangle u(k)`, converging in the norm of $`V`
  ({forward}`TauCeti.CompactFormPair.hasSum_inner_smul`);
* the form is diagonal,
  $`a(w, v) = \sum \lambda(k) \langle j(w), b(k)\rangle \langle b(k), j(v)\rangle`
  ({forward}`TauCeti.CompactFormPair.hasSum_form`), and so is the energy,
  $`q(w) = \sum \lambda(k) |\langle b(k), j(w)\rangle|^2`
  ({forward}`TauCeti.CompactFormPair.hasSum_energy`); with Parseval's identity in $`H` this gives
  $`q(w) + \alpha \|j(w)\|^2 = \sum (\lambda(k) + \alpha) |\langle b(k), j(w)\rangle|^2` for every
  real $`\alpha` ({forward}`TauCeti.CompactFormPair.hasSum_energy_add`);
* the energy of the truncation error $`w - \sum_{k \in s} \langle b(k), j(w)\rangle u(k)` is the sum
  of the $`\lambda(k) |\langle b(k), j(w)\rangle|^2` over the indices outside $`s`
  ({forward}`TauCeti.CompactFormPair.hasSum_energy_sub_sum`);
* a vector $`x : H` lies in the range of $`j` exactly when
  $`\sum \lambda(k) |\langle b(k), x\rangle|^2` is summable
  ({forward}`TauCeti.CompactFormPair.mem_range_inclusion_iff_summable`), and then $`x` is the image
  of the sum $`\sum \langle b(k), x\rangle u(k)`
  ({forward}`TauCeti.CompactFormPair.exists_inclusion_eq_and_hasSum_of_summable`).

Informally, for the Dirichlet form of the Laplacian on $`(0, \pi)`, with $`V = H^1_0`, $`H = L^2`
and the eigenvectors $`\sin((k+1)(x))` of eigenvalue $`(k+1)^2`, these describe $`H^1_0` and the
Dirichlet energy by sine coefficients. For a real coercive symmetric form and a continuous map $`J`
that need not be injective, the corresponding statements are
{name (scope := "TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion")}`TauCeti.IsCoercive.mem_range_iff_summable_mul_inner_sq`
and
{name (scope := "TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion")}`TauCeti.IsCoercive.hasSum_inner_smul`;
the results here allow complex scalars and a form that is only bounded below, so that some
$`\lambda(k)` may be negative.

The eigenvalues are bounded below, $`\lambda(k) > -\omega`, but they may be negative, and the sums
above are unconditional sums over the index type. The proof works in the energy space of the shifted
form $`a + \omega \langle j(\cdot), j(\cdot)\rangle`, a Hilbert space whose norm is equivalent to
that of $`V`. There the rescaled eigenvectors $`u(k) / \sqrt{\lambda(k) + \omega}` are orthonormal,
since $`a(u(k), u(l)) + \omega \langle j(u(k)), j(u(l))\rangle` is
$`(\lambda(k) + \omega) \langle b(k), b(l)\rangle`, and their span has trivial orthogonal
complement: an energy-orthogonal $`v` has $`\langle b(k), j(v)\rangle = 0` for every $`k`, so
$`j(v) = 0` and $`v = 0`. They are therefore a Hilbert basis of the energy space, and the expansions
above are its Fourier expansions.

## References

* V. Ivrii, _Partial Differential Equations_, Chapter 13, §13.1, the proof of Theorem 4 (the
  eigenfunctions are complete in the energy space).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.5.1, Theorem 1 and its proof (the
  eigenfunctions, rescaled by $`\lambda(k)^{-1/2}`, form an orthonormal basis of the energy space).
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H}
  {ι : Type*} {b : HilbertBasis ι 𝕜 H} {u : ι → V} {lam : ι → ℝ}

/-- An eigenvector {lean}`u k` whose image is a basis vector has shifted eigenvalue
$`\lambda(k) + \omega > 0`, for a shift {lean}`ω` in a shifted coercivity bound. -/
private theorem add_pos_of_hilbertBasis {c ω : ℝ} (hc : 0 < c)
    (hcω : ∀ w, c * ‖w‖ ^ 2 ≤ P.energy w + ω * ‖P.inclusion w‖ ^ 2)
    (hb : ∀ k, P.inclusion (u k) = b k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) (k : ι) :
    0 < lam k + ω := by
  have hne : P.formEigenspace (lam k) ≠ ⊥ := fun h ↦ b.orthonormal.ne_zero k <| by
    rw [← hb, (Submodule.eq_bot_iff _).1 h _ (heq k), map_zero]
  linarith [neg_lt_of_formEigenspace_ne_bot hc hcω hne]

/-- A family {lean}`e` in the energy space of a coercive Hermitian form on {lean}`V` whose
coordinates are nonzero multiples $`\langle e(k), w\rangle = s(k) \langle b(k), j(w)\rangle` of the
coordinates of $`j(w)` spans a subspace with trivial orthogonal complement: an energy-orthogonal
$`w` has $`j(w) = 0`, so $`w = 0`.
-/
private theorem orthogonal_span_range_eq_bot {a : CoerciveHermitianForm 𝕜 V}
    {e : ι → a.EnergySpace} {s : ι → ℝ} (hs : ∀ k, s k ≠ 0)
    (hinner : ∀ k w, ⟪e k, a.toEnergySpace w⟫_𝕜 = (s k : 𝕜) * ⟪b k, P.inclusion w⟫_𝕜) :
    (Submodule.span 𝕜 (Set.range e))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  obtain ⟨w, rfl⟩ := a.toEnergySpace.surjective x
  have hcoord (k : ι) : ⟪b k, P.inclusion w⟫_𝕜 = 0 := by
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self k)) hx
    rw [hinner] at h
    exact (mul_eq_zero.1 h).resolve_left (ofReal_ne_zero.2 (hs k))
  have hjw : P.inclusion w = 0 :=
    b.eq_zero_of_forall_inner_eq_zero fun k ↦ inner_eq_zero_symm.1 (hcoord k)
  rw [P.injective (hjw.trans (map_zero _).symm), map_zero]

/-- The energy space of a shift $`a + \omega \langle j(\cdot), j(\cdot)\rangle` of {lean}`P` has a
Hilbert basis $`e` of rescaled eigenvectors, $`s k \cdot e k = u k` with
$`s(k) = \sqrt{\lambda(k) + \omega} > 0`, whose coordinates are
$`\langle e(k), w\rangle = s(k) \langle b(k), j(w)\rangle`. -/
private theorem exists_hilbertBasis_energySpace [CompleteSpace V]
    (hb : ∀ k, P.inclusion (u k) = b k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k)) :
    ∃ (a : CoerciveHermitianForm 𝕜 V) (e : HilbertBasis ι 𝕜 a.EnergySpace) (s : ι → ℝ) (ω : ℝ),
      (∀ k, 0 < s k) ∧ (∀ k, s k ^ 2 = lam k + ω) ∧
      (∀ k, (s k : 𝕜) • e k = a.toEnergySpace (u k)) ∧
      ∀ k w, ⟪e k, a.toEnergySpace w⟫_𝕜 = (s k : 𝕜) * ⟪b k, P.inclusion w⟫_𝕜 := by
  classical
  obtain ⟨c, hc, ω, hcω⟩ := P.exists_mul_norm_sq_le_energy_add
  let a := CoerciveHermitianForm.ofSemibounded P.form P.inclusion P.hermitian hc
    (by simpa only [energy_def] using hcω) ω le_rfl
  have hlam := add_pos_of_hilbertBasis hc hcω hb heq
  set s : ι → ℝ := fun k ↦ √(lam k + ω)
  have hs (k : ι) : 0 < s k := Real.sqrt_pos.2 (hlam k)
  have hs2 (k : ι) : s k ^ 2 = lam k + ω := Real.sq_sqrt (hlam k).le
  have hform (k : ι) (w : V) :
      a.form (u k) w = ((lam k + ω : ℝ) : 𝕜) * ⟪b k, P.inclusion w⟫_𝕜 := by
    rw [CoerciveHermitianForm.ofSemibounded_form, ContinuousLinearMap.shiftedForm_apply,
      mem_formEigenspace.1 (heq k), hb]
    push_cast
    ring
  set e : ι → a.EnergySpace := fun k ↦ (((s k)⁻¹ : ℝ) : 𝕜) • a.toEnergySpace (u k)
  have hinner (k : ι) (w : V) :
      ⟪e k, a.toEnergySpace w⟫_𝕜 = (s k : 𝕜) * ⟪b k, P.inclusion w⟫_𝕜 := by
    have hsq : (s k)⁻¹ * (lam k + ω) = s k := by
      rw [← hs2]
      field_simp [(hs k).ne']
    simp only [e, inner_smul_left, conj_ofReal, CoerciveHermitianForm.inner_toEnergySpace,
      hform, ← mul_assoc, ← ofReal_mul, hsq]
  have hse (k : ι) : (s k : 𝕜) • e k = a.toEnergySpace (u k) := by
    simp only [e, smul_smul, ← ofReal_mul, mul_inv_cancel₀ (hs k).ne', ofReal_one, one_smul]
  -- The rescaled eigenvectors are orthonormal: `⟪e k, e l⟫ = s k / s l ⟪b k, b l⟫`.
  have hortho : Orthonormal 𝕜 e := by
    refine orthonormal_iff_ite.2 fun k l ↦ ?_
    have hel : e l = a.toEnergySpace ((((s l)⁻¹ : ℝ) : 𝕜) • u l) := by rw [map_smul]
    rw [hel, hinner, map_smul, hb, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
    split_ifs with hkl
    · rw [hkl, mul_one, ← ofReal_mul, mul_inv_cancel₀ (hs l).ne', ofReal_one]
    · simp
  have hsp := orthogonal_span_range_eq_bot (fun k ↦ (hs k).ne') hinner
  exact ⟨a, HilbertBasis.mkOfOrthogonalEqBot hortho hsp, s, ω, hs, hs2,
    fun k ↦ by rw [HilbertBasis.coe_mkOfOrthogonalEqBot, hse],
    fun k w ↦ by rw [HilbertBasis.coe_mkOfOrthogonalEqBot, hinner]⟩

variable [CompleteSpace V] (hb : ∀ k, P.inclusion (u k) = b k)
  (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
include hb heq

/-- *The eigenvector expansion converges in the form domain.* If the images $`j(u(k))` of
variational eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, then every $`w : V` is the sum
$`\sum \langle b(k), j(w)\rangle u(k)` of its eigenvector expansion, converging in the norm of
{lean}`V`. -/
theorem hasSum_inner_smul (w : V) : HasSum (fun k ↦ ⟪b k, P.inclusion w⟫_𝕜 • u k) w := by
  obtain ⟨a, e, s, -, -, -, hse, hinner⟩ := exists_hilbertBasis_energySpace hb heq
  have h := (e.hasSum_repr (a.toEnergySpace w)).mapL
    (a.toEnergySpace.symm : a.EnergySpace →L[𝕜] V)
  simpa only [e.repr_apply_apply, hinner, mul_comm (s _ : 𝕜), mul_smul, hse, map_smul,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using h

/-- *The form is diagonal in an eigenbasis.* If the images $`j(u(k))` of variational
eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues $`\lambda(k)`, then
$`a(w, v) = \sum \lambda(k) \langle j(w), b(k)\rangle \langle b(k), j(v)\rangle`. -/
theorem hasSum_form (w v : V) :
    HasSum (fun k ↦ (lam k : 𝕜) * ⟪P.inclusion w, b k⟫_𝕜 * ⟪b k, P.inclusion v⟫_𝕜)
      (P.form w v) := by
  convert (hasSum_inner_smul hb heq v).mapL (P.form w) using 1
  funext k
  rw [map_smul, P.hermitian, mem_formEigenspace.1 (heq k), hb, smul_eq_mul, star_mul',
    star_def, conj_ofReal, inner_conj_symm]
  ring

/-- *The energy is diagonal in an eigenbasis.* If the images $`j(u(k))` of variational
eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues $`\lambda(k)`, then
$`q(w) = \sum \lambda(k) |\langle b(k), j(w)\rangle|^2`. -/
theorem hasSum_energy (w : V) :
    HasSum (fun k ↦ lam k * ‖⟪b k, P.inclusion w⟫_𝕜‖ ^ 2) (P.energy w) := by
  rw [energy_def]
  convert hasSum_re _ (hasSum_form hb heq w w) using 2 with k
  rw [mul_assoc, ← inner_conj_symm (P.inclusion w) (b k), RCLike.conj_mul, ← ofReal_pow,
    ← ofReal_mul, ofReal_re]

/-- *Parseval's identity for the shifted energy.* If the images $`j(u(k))` of variational
eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues $`\lambda(k)`, then for
every real {lean}`α`,
$`q(w) + \alpha \|j(w)\|^2 = \sum (\lambda(k) + \alpha) |\langle b(k), j(w)\rangle|^2`. -/
theorem hasSum_energy_add (α : ℝ) (w : V) :
    HasSum (fun k ↦ (lam k + α) * ‖⟪b k, P.inclusion w⟫_𝕜‖ ^ 2)
      (P.energy w + α * ‖P.inclusion w‖ ^ 2) := by
  simpa only [add_mul] using
    (hasSum_energy hb heq w).add ((b.hasSum_norm_inner_sq (P.inclusion w)).mul_left α)

/-- *The truncation error.* If the images $`j(u(k))` of variational eigenvectors form a Hilbert
basis {lean}`b` of {lean}`H`, with eigenvalues $`\lambda(k)`, then for every finite set {lean}`s` of
indices the energy of $`w - \sum_{k \in s} \langle b(k), j(w)\rangle u(k)` is the sum of
$`\lambda(k) |\langle b(k), j(w)\rangle|^2` over the $`k \notin s`.
-/
theorem hasSum_energy_sub_sum [DecidableEq ι] (w : V) (s : Finset ι) :
    HasSum (fun k ↦ if k ∈ s then 0 else lam k * ‖⟪b k, P.inclusion w⟫_𝕜‖ ^ 2)
      (P.energy (w - ∑ k ∈ s, ⟪b k, P.inclusion w⟫_𝕜 • u k)) := by
  convert hasSum_energy hb heq (w - ∑ k ∈ s, ⟪b k, P.inclusion w⟫_𝕜 • u k) using 2 with k
  simp only [map_sub, map_sum, map_smul, hb, inner_sub_right]
  split_ifs with hk <;>
    simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, hk]

/-- *Convergence of the eigenvector expansion of a vector of {lean}`H`.* If the images $`j(u(k))` of
variational eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues
$`\lambda(k)`, and $`x : H` has $`\sum \lambda(k) |\langle b(k), x\rangle|^2 < \infty`, then
$`\sum \langle b(k), x\rangle u(k)` converges in {lean}`V` to a vector whose image under $`j` is
{lean}`x`. -/
theorem exists_inclusion_eq_and_hasSum_of_summable {x : H}
    (hx : Summable fun k ↦ lam k * ‖⟪b k, x⟫_𝕜‖ ^ 2) :
    ∃ w, P.inclusion w = x ∧ HasSum (fun k ↦ ⟪b k, x⟫_𝕜 • u k) w := by
  obtain ⟨a, e, s, ω, -, hs2, hse, -⟩ := exists_hilbertBasis_energySpace hb heq
  -- The energy coordinates `s k ⟪b k, x⟫` are square summable, since `s k ^ 2 = λ k + ω`.
  have hsum : Summable fun k ↦ ‖(s k : 𝕜) * ⟪b k, x⟫_𝕜‖ ^ 2 := by
    simpa only [norm_mul, mul_pow, norm_ofReal, sq_abs, hs2, add_mul] using
      hx.add ((b.summable_norm_inner_sq x).mul_left ω)
  let f : lp (fun _ : ι ↦ 𝕜) 2 := ⟨fun k ↦ (s k : 𝕜) * ⟪b k, x⟫_𝕜, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum)⟩
  have h := (e.hasSum_repr_symm f).mapL (a.toEnergySpace.symm : a.EnergySpace →L[𝕜] V)
  simp only [f, lp.coe_mk, mul_comm (s _ : 𝕜), mul_smul, hse, map_smul,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
  refine ⟨_, (h.mapL P.inclusion).unique ?_, h⟩
  simpa only [map_smul, hb, b.repr_apply_apply] using b.hasSum_repr x

/-- *The range of the inclusion in coordinates.* If the images $`j(u(k))` of variational
eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues $`\lambda(k)`, then
$`x : H` lies in the range of $`j` if and only if
$`\sum \lambda(k) |\langle b(k), x\rangle|^2 < \infty`. -/
theorem mem_range_inclusion_iff_summable {x : H} :
    x ∈ Set.range P.inclusion ↔ Summable fun k ↦ lam k * ‖⟪b k, x⟫_𝕜‖ ^ 2 := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    exact (hasSum_energy hb heq w).summable
  · obtain ⟨w, hw, -⟩ := exists_inclusion_eq_and_hasSum_of_summable hb heq hx
    exact ⟨w, hw⟩

end CompactFormPair

end TauCeti
