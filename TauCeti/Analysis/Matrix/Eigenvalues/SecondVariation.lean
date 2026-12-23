/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Smooth
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Spectrum
import scripts.DocRoles

set_option doc.verso true

/-!
# Second variation of simple eigenvalues

Let $`M` of type {forward_lean}`ℝ → Matrix n n 𝕜` be a curve of Hermitian matrices over
{forward_lean}`RCLike 𝕜`, twice differentiable at $`t_0`, and let $`\lambda_i(t)`, the $`i`-th
ordered eigenvalue {name}`Matrix.IsHermitian.eigenvalues₀` of $`M(t)`, be simple at $`t_0`, with
unit eigenvector $`u`. Write $`U` for the eigenvector unitary of $`M t_0`, whose columns $`u_k` are
eigenvectors for the eigenvalues $`\lambda_k`. *Hadamard's second variation formula*
({forward}`Matrix.hasDerivAt_deriv_eigenvalues₀`) computes the second derivative

$`\lambda_i''(t_0) = \operatorname{Re} \langle u, M''(t_0) u \rangle + 2 \sum_{\lambda_k \ne \lambda_i} \frac{|\langle u_k, M'(t_0) u \rangle|^2}{\lambda_i - \lambda_k}`,

where $`\langle u_k, M'(t_0) u \rangle` is the $`k`-th coordinate of $`M' (t_0) u` in the
eigenbasis. Along a straight line $`A + t \cdot B` of Hermitian matrices only the second term
remains ({forward}`Matrix.IsHermitian.hasDerivAt_deriv_eigenvalues₀_add_smul`): it is the Hessian of
the simple eigenvalue in the direction $`B`. Each eigenvalue below $`\lambda_i` pushes it up and
each eigenvalue above pushes it down, with strength inversely proportional to the gap. This is the
repulsion that, fed into Itô's formula for the eigenvalues of a Hermitian matrix-valued Brownian
motion, produces the drift $`\sum_{j \ne i} (\lambda_i - \lambda_j)^{-1}` of Dyson's eigenvalue
equation.

## Implementation notes

A simple eigenvalue has a differentiable curve solving the eigenvalue equation and passing through
$`u` at $`t_0` ({forward}`Matrix.exists_eigenvector_curve`), namely a scalar multiple of
$`\operatorname{adjugate}(\lambda_i(t) - M(t)) \cdot u`: the adjugate of a singular matrix maps into
its kernel, and at $`t_0` it acts on $`u` by the nonzero product
$`\prod_{k \ne i} (\lambda_i - \lambda_k)`
({name}`Matrix.IsHermitian.adjugate_scalar_sub_mulVec_eq_prod_smul`). Along this curve $`w`, the
first variation formula writes $`\lambda_i'` as the Rayleigh quotient
$`\operatorname{Re} \langle w, M' w \rangle / \langle w, w \rangle` near $`t_0`
({name}`Matrix.deriv_eigenvalues₀_eq_div`), which is differentiated by the product rule.
Differentiating $`M w = \lambda_i w` at $`t_0` gives $`(\lambda_i - M) w' = M' u - \lambda_i' u`,
which determines the coordinates of $`w'` in the eigenbasis off the eigenvalue $`\lambda_i`; the
coordinate along $`u` drops out.

## References

* T. Tao, _Topics in Random Matrix Theory_, American Mathematical Society (2012), §1.3.5
  (Hadamard's first and second variation formulas).
* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press (2010), proof of Theorem 4.3.2 (derivatives of eigenvalues along matrix
  Brownian motion).
* T. Kato, _Perturbation Theory for Linear Operators_, Springer (1995), Chapter II, §2.
-/

public section

noncomputable section

open Filter Topology

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ### Linear algebra at a simple eigenvalue -/

/-- Let {lean}`u` be an eigenvector of a Hermitian matrix {lean}`A` for the eigenvalue {lean}`μ`,
and let {lean}`w'` solve $`(\mu - A) w' = B u - b u`. Then
$`\operatorname{Re} \langle w', B u - b u \rangle` is the sum of
$`|(U^\mathsf{H} B u)_k|^2 / (\mu - \lambda_k)` over the eigenvalues $`\lambda_k \ne \mu`, where
$`U` is the eigenvector unitary of {lean}`A`. -/
private theorem re_star_dotProduct_sub_smul_eq_sum {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    {μ b : ℝ} {u w' : n → 𝕜} (hu : A *ᵥ u = (μ : 𝕜) • u)
    (hw' : B *ᵥ u - (b : 𝕜) • u = (μ : 𝕜) • w' - A *ᵥ w') :
    RCLike.re (star w' ⬝ᵥ (B *ᵥ u - (b : 𝕜) • u)) =
      ∑ k with hA.eigenvalues k ≠ μ,
        ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ (B *ᵥ u)) k‖ ^ 2 /
          (μ - hA.eigenvalues k) := by
  set U : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜)
  set d := hA.eigenvalues
  set v := B *ᵥ u - (b : 𝕜) • u
  set y := star U *ᵥ w'
  set z := star U *ᵥ (B *ᵥ u)
  have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.property
  have hUA : star U * A = diagonal (RCLike.ofReal ∘ d) * star U := by
    rw [← hA.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary, Matrix.mul_assoc _ U, hU',
      Matrix.mul_one]
  -- The eigen-coordinates of `v`, read off from the equation for `w'` and from that of `u`.
  have hv₁ (k : n) : (star U *ᵥ v) k = ((μ - d k : ℝ) : 𝕜) * y k := by
    rw [hw', mulVec_sub, mulVec_smul, mulVec_mulVec, hUA, ← mulVec_mulVec, Pi.sub_apply,
      Pi.smul_apply, mulVec_diagonal, smul_eq_mul, Function.comp_apply]
    push_cast
    ring
  have hv₂ (k : n) (hk : d k ≠ μ) : (star U *ᵥ v) k = z k := by
    rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply,
      hA.star_eigenvectorUnitary_mulVec_apply_eq_zero hu hk, smul_zero, sub_zero]
  -- The unitary `U` preserves the inner product.
  have hinner : star w' ⬝ᵥ v = star y ⬝ᵥ (star U *ᵥ v) := by
    rw [star_mulVec, ← dotProduct_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose,
      mulVec_mulVec, ← star_eq_conjTranspose, hU', one_mulVec]
  rw [hinner, Finset.sum_filter, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · have hgap : ((μ - d k : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast sub_ne_zero.2 (Ne.symm hk)
    have hyk : y k = z k / ((μ - d k : ℝ) : 𝕜) := by
      rw [eq_div_iff hgap, mul_comm, ← hv₁, hv₂ k hk]
    rw [hv₂ k hk, Pi.star_apply, hyk, star_div₀, div_mul_eq_mul_div]
    simp only [RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_mul]
    norm_cast
  · rw [hv₁, not_not.1 hk, sub_self, RCLike.ofReal_zero, zero_mul, mul_zero, map_zero]

/-! ### Curves of eigenvectors -/

variable {M : ℝ → Matrix n n 𝕜}

/-- Let {lean}`u` solve $`M(t_0) u = \lambda_i(t_0) u` for a simple eigenvalue $`\lambda_i(t_0)`; it
need not be normalized. Then some curve $`w` with $`w t_0 = u` solves the eigenvalue equation
$`M(t) w(t) = \lambda_i(t) w(t)` for every $`t`, and is differentiable at {lean}`t₀` when the
entries of {lean}`M` are. The statement does not assert that $`w(t)` is nonzero for $`t \ne t_0`. -/
theorem exists_eigenvector_curve (hM : ∀ t, (M t).IsHermitian) {t₀ : ℝ}
    (hMd : ∀ a b, DifferentiableAt ℝ (fun s ↦ M s a b) t₀) {i : Fin (Fintype.card n)}
    (hi : ∀ j ≠ i, (hM t₀).eigenvalues₀ j ≠ (hM t₀).eigenvalues₀ i) {u : n → 𝕜}
    (hu : M t₀ *ᵥ u = ((hM t₀).eigenvalues₀ i : 𝕜) • u) :
    ∃ w : ℝ → n → 𝕜, w t₀ = u ∧ DifferentiableAt ℝ w t₀ ∧
      ∀ t, M t *ᵥ w t = ((hM t).eigenvalues₀ i : 𝕜) • w t := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  set p : 𝕜 := ∏ k ∈ Finset.univ.erase (e i),
    (((hM t₀).eigenvalues₀ i - (hM t₀).eigenvalues k : ℝ) : 𝕜)
  have hp : p ≠ 0 := by
    have h := (hM t₀).prod_erase_sub_eigenvalues_ne_zero hi
    rw [(hM t₀).eigenvalues_apply_equivOfCardEq] at h
    simp only [p, ← RCLike.ofReal_prod]
    exact_mod_cast h
  refine ⟨fun t ↦ p⁻¹ • (adjugate (scalar n ((hM t).eigenvalues₀ i : 𝕜) - M t) *ᵥ u), ?_, ?_,
    fun t ↦ ?_⟩
  · have he := (hM t₀).eigenvalues_apply_equivOfCardEq i
    have h := (hM t₀).adjugate_scalar_sub_mulVec_eq_prod_smul (k₀ := e i) (he ▸ hu)
    rw [he] at h
    dsimp only
    rw [h, smul_smul, inv_mul_cancel₀ hp, one_smul]
  · -- `λᵢ` is differentiable by the first variation formula at a unit eigenvector of `M t₀`.
    have hlam : DifferentiableAt ℝ (fun t ↦ (hM t).eigenvalues₀ i) t₀ := by
      have hv := (hM t₀).mulVec_eigenvectorBasis (e i)
      rw [(hM t₀).eigenvalues_apply_equivOfCardEq, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hv
      refine (hasFDerivAt_eigenvalues₀ hM hMd hi hv ?_).differentiableAt
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        (hM t₀).eigenvectorBasis.orthonormal.1, RCLike.ofReal_one, one_pow]
    -- Each entry of the adjugate is the determinant of a matrix with differentiable entries.
    have hadj (a b : n) : DifferentiableAt ℝ
        (fun t ↦ adjugate (scalar n ((hM t).eigenvalues₀ i : 𝕜) - M t) a b) t₀ := by
      have hK (k l : n) : DifferentiableAt ℝ (fun t ↦ ((scalar n ((hM t).eigenvalues₀ i : 𝕜) -
          M t).updateRow b (Pi.single a 1)) k l) t₀ := by
        simp only [updateRow_apply, Matrix.sub_apply, scalar_apply, diagonal_apply]
        split_ifs
        · exact differentiableAt_const _
        · exact (RCLike.ofRealCLM.differentiableAt.comp t₀ hlam).sub (hMd k l)
        · exact (differentiableAt_const _).sub (hMd k l)
      simpa only [adjugate_apply] using
        (hasDerivAt_det_of_entries_adjugate fun k l ↦ (hK k l).hasDerivAt).differentiableAt
    refine (differentiableAt_pi.2 fun a ↦ ?_).const_smul p⁻¹
    simp only [mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun b _ ↦ (hadj a b).mul_const (u b)
  · -- `λᵢ (t)` is a root of the characteristic polynomial, so `λᵢ (t) - M t` is singular and its
    -- adjugate maps into its kernel.
    set μ := (hM t).eigenvalues₀ i
    set v := adjugate (scalar n (μ : 𝕜) - M t) *ᵥ u
    have h0 : (scalar n (μ : 𝕜) - M t) *ᵥ v = 0 := by
      rw [mulVec_mulVec, mul_adjugate, (hM t).det_scalar_eigenvalues₀_sub_eq_zero, zero_smul,
        zero_mulVec]
    rw [sub_mulVec, sub_eq_zero, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec,
      one_mulVec] at h0
    dsimp only
    rw [mulVec_smul, ← h0, smul_comm]

omit [DecidableEq n] in
/-- Differentiating the eigenvalue equation $`M(t) w(t) = \lambda(t) w(t)` at {lean}`t₀`, where
{lean}`w t₀ = u`, gives $`M'(t_0) u - \lambda'(t_0) u = \lambda(t_0) w' - M(t_0) w'`. -/
private theorem mulVec_sub_smul_eq_of_hasDerivAt {t₀ : ℝ}
    (hMd : ∀ a b, DifferentiableAt ℝ (fun s ↦ M s a b) t₀) {lam : ℝ → ℝ} {lam' : ℝ}
    (hlam : HasDerivAt lam lam' t₀) {w : ℝ → n → 𝕜} {w' u : n → 𝕜} (hw : HasDerivAt w w' t₀)
    (hw₀ : w t₀ = u) (hweig : ∀ t, M t *ᵥ w t = (lam t : 𝕜) • w t) :
    (of fun a b ↦ deriv (fun s ↦ M s a b) t₀) *ᵥ u - (lam' : 𝕜) • u =
      (lam t₀ : 𝕜) • w' - M t₀ *ᵥ w' := by
  have h := (hasDerivAt_mulVec_of_entries (fun a b ↦ (hMd a b).hasDerivAt) hw).sub
    (hlam.smul hw)
  -- The differentiated function vanishes identically.
  have h' : (of fun a b ↦ deriv (fun s ↦ M s a b) t₀) *ᵥ w t₀ + M t₀ *ᵥ w' -
      (lam t₀ • w' + lam' • w t₀) = 0 :=
    h.unique <| (hasDerivAt_const t₀ (0 : n → 𝕜)).congr_of_eventuallyEq <|
      Eventually.of_forall fun t ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply', hweig t, RCLike.real_smul_eq_coe_smul (K := 𝕜),
          sub_self]
  rw [hw₀, RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜)] at h'
  linear_combination (exp := 1) h'

/-! ### The second variation formula -/

/-- *Hadamard's second variation formula.* Let {lean}`M` be a curve of Hermitian matrices whose
entries are differentiable near {lean}`t₀` and whose entrywise derivative $`M'` is differentiable at
{lean}`t₀`, and let {lean}`u` be a unit eigenvector of {lean}`M t₀` for a simple ordered eigenvalue
$`\lambda_i = ` {lean}`(hM t₀).eigenvalues₀ i`. Then the derivative of
{lean}`fun t ↦ (hM t).eigenvalues₀ i` has derivative

$`\operatorname{Re} \langle u, M''(t_0) u \rangle + 2 \sum_{\lambda_k \ne \lambda_i} \frac{|(U^\mathsf{H} M'(t_0) u)_k|^2}{\lambda_i - \lambda_k}`

at {lean}`t₀`, where $`U` is the eigenvector unitary of {lean}`M t₀` and
$`\lambda_k` is the $`k`-th entry of {lean}`(hM t₀).eigenvalues`. The coordinate
$`(U^\mathsf{H} M'(t_0) u)_k` is $`\langle u_k, M'(t_0) u \rangle` for the eigenvector
$`u_k` in the $`k`-th column of $`U`. -/
theorem hasDerivAt_deriv_eigenvalues₀ (hM : ∀ t, (M t).IsHermitian) {t₀ : ℝ}
    (hMd : ∀ᶠ t in 𝓝 t₀, ∀ a b, DifferentiableAt ℝ (fun s ↦ M s a b) t)
    (hM₂ : ∀ a b, DifferentiableAt ℝ (deriv fun s ↦ M s a b) t₀) {i : Fin (Fintype.card n)}
    (hi : ∀ j ≠ i, (hM t₀).eigenvalues₀ j ≠ (hM t₀).eigenvalues₀ i) {u : n → 𝕜}
    (hu : M t₀ *ᵥ u = ((hM t₀).eigenvalues₀ i : 𝕜) • u) (hu1 : star u ⬝ᵥ u = 1) :
    HasDerivAt (deriv fun t ↦ (hM t).eigenvalues₀ i)
      (RCLike.re (star u ⬝ᵥ (of (fun a b ↦ deriv (deriv fun s ↦ M s a b) t₀) *ᵥ u)) +
        2 * ∑ k with (hM t₀).eigenvalues k ≠ (hM t₀).eigenvalues₀ i,
          ‖(star ((hM t₀).eigenvectorUnitary : Matrix n n 𝕜) *ᵥ
            (of (fun a b ↦ deriv (fun s ↦ M s a b) t₀) *ᵥ u)) k‖ ^ 2 /
              ((hM t₀).eigenvalues₀ i - (hM t₀).eigenvalues k)) t₀ := by
  have hMd₀ := hMd.self_of_nhds
  set M' : ℝ → Matrix n n 𝕜 := fun t ↦ of fun a b ↦ deriv (fun s ↦ M s a b) t
  set lam' := deriv (fun t ↦ (hM t).eigenvalues₀ i) t₀
  have hB : (M' t₀).IsHermitian := by
    simpa only [fderiv_apply_one_eq_deriv] using isHermitian_fderiv_apply hM t₀ 1
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  obtain ⟨w, hw₀, hwd, hweig⟩ := exists_eigenvector_curve hM hMd₀ hi hu
  have hw' := hwd.hasDerivAt
  -- `λᵢ'` is the Rayleigh quotient of `M'` along `w`, near `t₀`.
  have hev : (deriv fun t ↦ (hM t).eigenvalues₀ i) =ᶠ[𝓝 t₀] fun t ↦
      RCLike.re (star (w t) ⬝ᵥ (M' t *ᵥ w t)) / RCLike.re (star (w t) ⬝ᵥ w t) := by
    have hsimple : ∀ᶠ t in 𝓝 t₀, ∀ j ≠ i, (hM t).eigenvalues₀ j ≠ (hM t).eigenvalues₀ i := by
      have hc (j : Fin (Fintype.card n)) :=
        continuousAt_eigenvalues₀ hM (fun a b ↦ (hMd₀ a b).continuousAt) j
      refine eventually_all.2 fun j ↦ ?_
      obtain rfl | hj := eq_or_ne j i
      · exact Eventually.of_forall fun _ h ↦ absurd rfl h
      · filter_upwards [((hc j).sub (hc i)).eventually_ne (sub_ne_zero.2 (hi j hj))] with t ht _
        exact sub_ne_zero.1 ht
    filter_upwards [hMd, hsimple, hwd.continuousAt.eventually_ne (hw₀ ▸ hu0)] with t hd hs hne
    exact deriv_eigenvalues₀_eq_div hM hd hs (hweig t) hne
  have hlam' : lam' = RCLike.re (star u ⬝ᵥ (M' t₀ *ᵥ u)) := by
    simpa only [hw₀, hu1, RCLike.one_re, div_one] using hev.self_of_nhds
  -- Differentiating `M w = λᵢ w` at `t₀` determines `w'` off the eigenvalue `λᵢ`.
  have hfirst := mulVec_sub_smul_eq_of_hasDerivAt hMd₀
    (hasFDerivAt_eigenvalues₀ hM hMd₀ hi hu hu1).differentiableAt.hasDerivAt hw' hw₀ hweig
  have hf := hasDerivAt_re_star_dotProduct_mulVec_of_entries (C := M')
    (C' := of fun a b ↦ deriv (deriv fun s ↦ M s a b) t₀) hw' fun a b ↦ (hM₂ a b).hasDerivAt
  have hg := hasDerivAt_re_star_dotProduct_mulVec_of_entries (C := fun _ ↦ 1) (C' := 0) hw'
    fun _ _ ↦ hasDerivAt_const t₀ _
  simp only [one_mulVec, zero_mulVec, dotProduct_zero, map_zero, add_zero] at hg
  have hR := hf.div hg (by simp [hw₀, hu1])
  refine (hR.congr_of_eventuallyEq hev).congr_deriv ?_
  -- Assemble `λᵢ'' = Re ⟪u, M'' u⟫ + 2 Re ⟪w', M' u - λᵢ' u⟫` and evaluate the last term.
  have hS := re_star_dotProduct_sub_smul_eq_sum (hM t₀) hu hfirst
  rw [dotProduct_sub, dotProduct_smul, map_sub, smul_eq_mul, RCLike.re_ofReal_mul] at hS
  simp only [hw₀, hu1, RCLike.one_re, one_pow, div_one, mul_one, ← hlam']
  rw [← hS, ← hB.star_dotProduct_mulVec_comm, star_dotProduct u (deriv w t₀)]
  simp only [RCLike.star_def, RCLike.conj_re]
  ring

/-- *Hadamard's second variation formula along a line.* If {lean}`u` is a unit eigenvector of a
Hermitian matrix {lean}`A` for a simple ordered eigenvalue $`\lambda_i = `
{lean}`hA.eigenvalues₀ i`, and {lean}`B` is Hermitian, then the derivative of
{lean}`fun t : ℝ ↦ (hA.add (hB.smul (IsSelfAdjoint.all t))).eigenvalues₀ i` has derivative
$`2 \sum_{\lambda_k \ne \lambda_i} \frac{|(U^\mathsf{H} B u)_k|^2}{\lambda_i - \lambda_k}` at
$`t = 0`, where $`U` is the eigenvector unitary of {lean}`A` and $`\lambda_k`, the $`k`-th
eigenvalue ({name}`Matrix.IsHermitian.eigenvalues`) of $`A`. -/
theorem IsHermitian.hasDerivAt_deriv_eigenvalues₀_add_smul {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {i : Fin (Fintype.card n)}
    (hi : ∀ j ≠ i, hA.eigenvalues₀ j ≠ hA.eigenvalues₀ i) {u : n → 𝕜}
    (hu : A *ᵥ u = (hA.eigenvalues₀ i : 𝕜) • u) (hu1 : star u ⬝ᵥ u = 1) :
    HasDerivAt (deriv fun t : ℝ ↦ (hA.add (hB.smul (IsSelfAdjoint.all t))).eigenvalues₀ i)
      (2 * ∑ k with hA.eigenvalues k ≠ hA.eigenvalues₀ i,
        ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ (B *ᵥ u)) k‖ ^ 2 /
          (hA.eigenvalues₀ i - hA.eigenvalues k)) 0 := by
  have hM : ∀ t : ℝ, (A + t • B).IsHermitian := fun t ↦ hA.add (hB.smul (IsSelfAdjoint.all t))
  have hline (a b : n) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (A + s • B) a b) (B a b) t := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, one_smul] using
      ((hasDerivAt_id' t).smul_const (B a b)).const_add (A a b)
  have hderiv (a b : n) : (deriv fun s : ℝ ↦ (A + s • B) a b) = fun _ ↦ B a b :=
    funext fun t ↦ (hline a b t).deriv
  have hB' : (of fun a b ↦ deriv (fun s : ℝ ↦ (A + s • B) a b) 0) = B := by
    ext a b
    rw [of_apply, hderiv]
  have hC : (of fun a b ↦ deriv (deriv fun s : ℝ ↦ (A + s • B) a b) 0) = 0 := by
    ext a b
    rw [of_apply, hderiv, deriv_const, Matrix.zero_apply]
  -- At `t = 0` the matrix `A + 0 • B` is `A`, with the same spectral data.
  have hspec : ∀ (X : Matrix n n 𝕜) (hX : X.IsHermitian), X = A →
      hX.eigenvalues₀ = hA.eigenvalues₀ ∧ hX.eigenvalues = hA.eigenvalues ∧
        (hX.eigenvectorUnitary : Matrix n n 𝕜) = hA.eigenvectorUnitary := by
    rintro X hX rfl
    exact ⟨rfl, rfl, rfl⟩
  have h0 : A + (0 : ℝ) • B = A := by rw [zero_smul, add_zero]
  obtain ⟨h₁, h₂, h₃⟩ := hspec _ (hM 0) h0
  have h := hasDerivAt_deriv_eigenvalues₀ hM
    (Eventually.of_forall fun t a b ↦ (hline a b t).differentiableAt)
    (fun a b ↦ by rw [hderiv]; exact differentiableAt_const _) (t₀ := 0) (i := i)
    (by rw [h₁]; exact hi) (u := u) (by rw [h₁, h0]; exact hu) hu1
  rwa [hB', hC, zero_mulVec, dotProduct_zero, map_zero, zero_add, h₁, h₂, h₃] at h

end Matrix
