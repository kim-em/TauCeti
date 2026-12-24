/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Topology.Algebra.Module.Span
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigenbasis of the asymptotic operator of a nondegenerate loop

Let $`F` be a finite-dimensional complex inner product space, such as $`\mathbb{C}^n`, with its
standard complex structure $`J_0 = I`, its Euclidean inner product
$`\operatorname{Re} \langle \cdot, \cdot \rangle` and its symplectic form
$`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`. For a continuous loop $`S` of
real-linear maps of $`F` that are infinitesimally symplectic,
$`\omega_0(S_t v, w) + \omega_0(v, S_t w) = 0`, the _asymptotic operator_

$`A \zeta = J_0 (\zeta' - S_t \zeta)`

acts from $`H^1(F)` to $`H^0(F)`, as $`I` times
{name (full := TauCeti.CircleSobolev.loopOperator)}`CircleSobolev.loopOperator` applied to $`T` and
$`S`. In Floer theory it is the operator acting on the loops of a cylindrical end asymptotic to a
periodic orbit, written in a unitary trivialization along the orbit, in which the almost complex
structure is $`J_0`; the linearized Floer operator on the end is $`\partial s + A`. This file shows
that $`A` is diagonalizable with real eigenvalues bounded away from $`0` when the loop is
nondegenerate.

* *Symmetry.* For the real inner product of $`H^0`,
  $`\langle A a, b \rangle = \langle a, A b \rangle` for $`a, b \in H^1(F)`
  ({forward (full := TauCeti.CircleSobolev.real_inner_I_smul_loopOperator_comm)}`CircleSobolev.real_inner_I_smul_loopOperator_comm`),
  and shifting $`S` by a real multiple of the constant loop $`J_0` preserves infinitesimal
  symplecticity
  ({forward (full := TauCeti.CircleSobolev.im_inner_sub_smul_const_I_add_eq_zero)}`CircleSobolev.im_inner_sub_smul_const_I_add_eq_zero`),
  as does passing along the segment between two such loops
  ({forward (full := TauCeti.CircleSobolev.im_inner_add_smul_sub_apply_add_eq_zero)}`CircleSobolev.im_inner_add_smul_sub_apply_add_eq_zero`).
  The derivative term is symmetric by integration by parts on the circle
  ({name (full := TauCeti.CircleSobolev.inner_derivative_inclusion)}`CircleSobolev.inner_derivative_inclusion`),
  since $`J_0 d/dt` multiplies the $`n`-th Fourier coefficient by the real number $`-2\pi n/T`. The
  zero-order term $`-J_0 S_t` is a pointwise symmetric multiplication operator, and Parseval's
  identity
  ({name (full := TauCeti.CircleSobolev.real_inner_ofContinuousMap)}`CircleSobolev.real_inner_ofContinuousMap`)
  turns its inner products into integrals over the circle.
* *Eigenbasis.* Suppose the loop is nondegenerate, that is, $`L_S \zeta = \zeta' - S \zeta` is
  invertible (by
  {name (full := TauCeti.CircleSobolev.isInvertible_loopOperator_iff)}`CircleSobolev.isInvertible_loopOperator_iff`,
  exactly when $`\zeta' = S \zeta` has no nonzero periodic solution). Then $`A` is invertible, and
  its inverse followed by the inclusion $`H^1 \to H^0` is a compact (Rellich), symmetric and
  injective operator $`K` on $`H^0`. The spectral theorem for compact self-adjoint operators
  ({name}`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero`) gives a Hilbert
  basis of $`H^0` of eigenvectors of $`K` with nonzero eigenvalues $`\mu`. They lie in $`H^1` and
  are eigenvectors of $`A` with eigenvalues $`\lambda = \mu^{-1}`, and
  $`|\lambda| \ge (\|K\| + 1)^{-1}`
  ({forward (full := TauCeti.CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul)}`CircleSobolev.exists_hilbertBasis_I_smul_loopOperator_eq_smul`).
  Since $`A` is an isomorphism $`H^1 \to H^0`, these eigenvectors span a dense subspace of $`H^1`
  ({forward (full := TauCeti.CircleSobolev.dense_span_of_I_smul_loopOperator_eq_smul)}`CircleSobolev.dense_span_of_I_smul_loopOperator_eq_smul`).
* *Classical eigenfunctions.* An element $`a \in H^1(F)` with continuous representative $`\zeta` is
  an eigenvector of $`A` for the eigenvalue $`\lambda` exactly when
  $`\zeta' = S_t \zeta - \lambda J_0 \zeta` holds classically
  ({forward (full := TauCeti.CircleSobolev.I_smul_loopOperator_eq_smul_iff)}`CircleSobolev.I_smul_loopOperator_eq_smul_iff`),
  that is, $`J_0 (\zeta' - S_t \zeta) = \lambda \zeta`.

In the eigenbasis the stationary cylinder operator $`\partial s + A` splits into the scalar
operators $`d/ds + \lambda`, one for each eigenvalue, each invertible on the line because
$`\lambda \ne 0`, with inverses bounded uniformly by the spectral gap. This decomposition is the
standard route to the invertibility of $`\partial s + A` at a nondegenerate orbit; the operators on
the cylinder are not treated here.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2 (the self-adjoint operator $`J_0 \partial_t + S` on $`W^{1,2}(S^1)`
  and the invertibility of $`\partial_s + A` at a nondegenerate orbit).
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc. 27
  (1995), 1–33.
-/

public section

noncomputable section

open Complex Module.End

universe u

namespace TauCeti

namespace CircleSobolev

/-- Shifting an infinitesimally symplectic loop {lean}`S` by a real multiple of $`I \cdot id`
preserves infinitesimal symplecticity for
$`\omega_0(v, w) = \operatorname{Im} \langle v, w \rangle`. -/
theorem im_inner_sub_smul_const_I_add_eq_zero (T : ℝ) {F : Type u} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {S : C(AddCircle T, F →L[ℝ] F)}
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) (δ : ℝ)
    (t : AddCircle T) (v w : F) :
    (inner ℂ
        ((S - δ • ContinuousMap.const (AddCircle T) (I • ContinuousLinearMap.id ℝ F)) t v) w).im +
      (inner ℂ v
        ((S - δ • ContinuousMap.const (AddCircle T) (I • ContinuousLinearMap.id ℝ F)) t w)).im =
      0 := by
  simp only [sub_apply, smul_apply, ContinuousMap.const_apply,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, inner_sub_right, Complex.sub_im]
  have h1 : (inner ℂ (δ • I • v) w).im = -δ * (inner ℂ v w).re := by
    rw [← Complex.coe_smul, inner_smul_left, inner_smul_left]
    simp
  have h2 : (inner ℂ v (δ • I • w)).im = δ * (inner ℂ v w).re := by
    rw [← Complex.coe_smul, inner_smul_right, inner_smul_right]
    simp
  rw [h1, h2]
  linarith [hS t v w]

variable (T : ℝ) [hT : Fact (0 < T)] {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] (S : C(AddCircle T, F →L[ℝ] F))

/-- *The asymptotic operator is symmetric.* If every $`S_t` is infinitesimally symplectic for the
standard symplectic form $`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`, then
$`A = J_0 (d/dt - S_t)` is symmetric for the real inner product of $`H^0`:
$`\langle A a, b \rangle = \langle a, A b \rangle` for $`a, b \in H^1`, both regarded in $`H^0`. -/
theorem real_inner_I_smul_loopOperator_comm
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (a b : CircleSobolev 1 F) :
    inner ℝ (I • loopOperator T S a) (inclusion zero_le_one b) =
      inner ℝ (inclusion zero_le_one a) (I • loopOperator T S b) := by
  have := FiniteDimensional.completeSpace ℂ F
  have hmul (c : CircleSobolev 1 F) : I • mulLoop T (by norm_num) S c =
      ofContinuousMap T (I • ContinuousMap.applyContinuousLinearMap S
        (toContinuousMap T (by norm_num) c)) := by
    rw [mulLoop_apply, map_smul]
  have hinc (c : CircleSobolev 1 F) :
      inclusion zero_le_one c = ofContinuousMap T (toContinuousMap T (by norm_num) c) :=
    (ofContinuousMap_toContinuousMap T _ c).symm
  simp only [loopOperator_apply, smul_sub, inner_sub_left, inner_sub_right]
  congr 1
  · -- The derivative term, by integration by parts.
    simp [real_inner_eq_re_inner, inner_smul_left, inner_smul_right, inner_derivative_inclusion]
  · -- The zero-order term, by Parseval's identity and the pointwise symmetry of `J₀ S_t`.
    rw [hmul, hmul, hinc, hinc, real_inner_ofContinuousMap, real_inner_ofContinuousMap]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [smul_apply, ContinuousMap.applyContinuousLinearMap_apply,
      inner_smul_left, inner_smul_right, conj_I, neg_mul, neg_re, mul_re, I_re, I_im, zero_mul,
      one_mul, zero_sub]
    linarith [hS x (toContinuousMap T (by norm_num) a x) (toContinuousMap T (by norm_num) b x)]

omit hT [FiniteDimensional ℂ F] in
/-- Real multiples of an infinitesimally symplectic loop are infinitesimally symplectic. -/
theorem inner_smul_apply_im_add_inner_smul_apply_im_eq_zero
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0) (τ : ℝ) :
    ∀ t v w, (inner ℂ ((τ • S) t v) w).im + (inner ℂ v ((τ • S) t w)).im = 0 := by
  intro t v w
  simp only [smul_apply, smul_apply, ← Complex.coe_smul,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  linear_combination τ * hS t v w

omit hT [FiniteDimensional ℂ F] in
/-- The segment between two infinitesimally symplectic loops consists of infinitesimally
symplectic loops: $`S + \mu (S' - S)` is infinitesimally symplectic for every real {lean}`μ`. -/
theorem im_inner_add_smul_sub_apply_add_eq_zero {S' : C(AddCircle T, F →L[ℝ] F)}
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hS' : ∀ t v w, (inner ℂ (S' t v) w).im + (inner ℂ v (S' t w)).im = 0) (μ : ℝ) :
    ∀ t v w, (inner ℂ ((S + μ • (S' - S)) t v) w).im +
      (inner ℂ v ((S + μ • (S' - S)) t w)).im = 0 := by
  intro t v w
  have h := hS t v w
  have h' := hS' t v w
  simp only [add_apply, smul_apply, sub_apply, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul] at h h' ⊢
  linear_combination (1 - μ) * h + μ * h'

/-- *The orthonormal eigenbasis of the asymptotic operator at a nondegenerate loop.* Let every
$`S_t` be infinitesimally symplectic for
$`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`, and let
$`\zeta \mapsto \zeta' - S \zeta` be invertible from $`H^1` to $`H^0`. Then $`H^0`, with its real
inner product, has a Hilbert basis $`b` of eigenvectors of $`A = J_0 (d/dt - S_t)`: each $`b(i)` is
the image of some $`a i \in H^1` with $`A(a(i)) = \lambda(i) \cdot b(i)`, and the real eigenvalues
satisfy $`c \le |\lambda(i)|` for a constant $`c > 0`. -/
theorem exists_hilbertBasis_I_smul_loopOperator_eq_smul
    (hS : ∀ t v w, (inner ℂ (S t v) w).im + (inner ℂ v (S t w)).im = 0)
    (hL : (loopOperator T S).IsInvertible) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ (CircleSobolev 0 F)) (a : ι → CircleSobolev 1 F)
      (lam : ι → ℝ) (c : ℝ), 0 < c ∧ ∀ i, inclusion zero_le_one (a i) = b i ∧
        c ≤ |lam i| ∧ I • loopOperator T S (a i) = lam i • b i := by
  have := FiniteDimensional.completeSpace ℂ F
  obtain ⟨e, he⟩ := hL
  -- `R x = L_S⁻¹ (-J₀ x)` inverts `A`, and `R` followed by the inclusion is compact and
  -- symmetric.
  set R : CircleSobolev 0 F →L[ℝ] CircleSobolev 1 F :=
    (e.symm : CircleSobolev 0 F →L[ℝ] CircleSobolev 1 F) ∘L
      ((-I) • ContinuousLinearMap.id ℝ (CircleSobolev 0 F)) with hR
  have hLR (x) : I • loopOperator T S (R x) = x := by
    rw [hR, ContinuousLinearMap.comp_apply, ← he]
    simp [smul_smul]
  obtain ⟨s, b, a, lam, c, hc, ha⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_apply_eq_smul_of_isCompactOperator
      ((I • loopOperator T S).restrictScalars ℝ)
      ((inclusion (E := F) zero_le_one).restrictScalars ℝ) R hLR (inclusion_injective zero_le_one)
      ((isCompactOperator_inclusion (E := F) zero_lt_one).comp_clm R) fun x y ↦ by
        have h := real_inner_I_smul_loopOperator_comm T S hS (R x) (R y)
        rw [hLR, hLR] at h
        simpa using h.symm
  exact ⟨s, b, a, lam, c, hc, ha⟩

/-- *The eigenfunctions of the asymptotic operator span a dense subspace of $`H^1`.* Let
$`\zeta \mapsto \zeta' - S \zeta` be invertible from $`H^1` to $`H^0`, let {lean}`b` be a Hilbert
basis of $`H^0`, with its real inner product, and let $`a i \in H^1` satisfy
$`A(a(i)) = \lambda(i) \cdot b(i)` for $`A = J_0 (d/dt - S_t)` and $`\lambda(i) \ne 0`. Then the
$`a(i)` span a dense subspace of $`H^1`: the inverse $`x \mapsto L_S^{-1}(-J_0 x)` of $`A` is a
homeomorphism $`H^0 \to H^1` sending $`b(i)` to $`\lambda(i)^{-1} a(i)`. -/
theorem dense_span_of_I_smul_loopOperator_eq_smul (hL : (loopOperator T S).IsInvertible)
    {ι : Type*} (b : HilbertBasis ι ℝ (CircleSobolev 0 F)) (a : ι → CircleSobolev 1 F)
    (lam : ι → ℝ) (hlam : ∀ i, lam i ≠ 0) (hab : ∀ i, I • loopOperator T S (a i) = lam i • b i) :
    Dense (Submodule.span ℝ (Set.range a) : Set (CircleSobolev 1 F)) := by
  obtain ⟨E, hE⟩ := hL
  set N : CircleSobolev 0 F ≃L[ℝ] CircleSobolev 0 F := .ofContinuousLinearMap
    ((-I) • ContinuousLinearMap.id ℝ (CircleSobolev 0 F))
    (I • ContinuousLinearMap.id ℝ (CircleSobolev 0 F)) (by ext x; simp [smul_smul])
    (by ext x; simp [smul_smul])
  set G : CircleSobolev 0 F ≃L[ℝ] CircleSobolev 1 F := N.trans E.symm
  have hG (i : ι) : G (b i) = (lam i)⁻¹ • a i := by
    have h2 : E (a i) = (-I) • (lam i • b i) := by
      rw [← hab i, smul_smul, ← ContinuousLinearEquiv.coe_coe, hE]
      simp
    rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_eq, map_smul, h2,
      smul_comm (lam i)⁻¹ (-I), inv_smul_smul₀ (hlam i)]
    simp [N]
  refine (G.surjective.denseRange.dense_span_range_comp
    (f := (G : CircleSobolev 0 F →ₗ[ℝ] CircleSobolev 1 F)) G.continuous
    (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span)).mono
    (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  simpa [hG] using Submodule.smul_mem _ (lam i)⁻¹
    (Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := a) i))

/-- *Eigenvectors of the asymptotic operator are classical eigenfunctions.* An element {lean}`a` of
$`H^1` with continuous representative $`\zeta` satisfies $`A a = \lambda a` for
$`A = J_0 (d/dt - S_t)` exactly when $`\zeta' = S_t \zeta - \lambda J_0 \zeta` holds classically,
that is, $`J_0 (\zeta' - S_t \zeta) = \lambda \zeta`. For $`\lambda = 0` this is
{name}`CircleSobolev.loopOperator_eq_zero_iff`. -/
theorem I_smul_loopOperator_eq_smul_iff (a : CircleSobolev 1 F) (lam : ℝ) :
    I • loopOperator T S a = lam • inclusion zero_le_one a ↔ ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ toContinuousMap T (by norm_num) a y)
        (S x (toContinuousMap T (by norm_num) a x) -
          lam • I • toContinuousMap T (by norm_num) a x) x := by
  have := FiniteDimensional.completeSpace ℂ F
  -- `A a = λ a` is `L_{S'} a = 0` for the shifted loop `S' = S - λ J₀`.
  set S' : C(AddCircle T, F →L[ℝ] F) :=
    S - lam • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F) with hS'
  have hL : loopOperator T S' a =
      loopOperator T S a + ((lam : ℂ) * I) • inclusion zero_le_one a := by
    -- `L_S` is linear in the loop, and multiplication by the constant loop `J₀` is `J₀`.
    rw [hS', loopOperator_sub, add_apply, mulLoop_smul, smul_apply, mulLoop_const_smul_id,
      mul_smul, Complex.coe_smul]
  -- Multiplying by `-J₀` turns `J₀ y = λ z` into `y + λ J₀ z = 0`.
  have hiff (y z : CircleSobolev 0 F) (c : ℂ) : I • y = c • z ↔ y + (c * I) • z = 0 := by
    constructor
    · intro h
      have hy : y = (-I) • (I • y) := by rw [smul_smul]; simp
      rw [hy, h, smul_smul, ← add_smul, show -I * c + c * I = 0 by ring, zero_smul]
    · intro h
      rw [eq_neg_of_add_eq_zero_left h, smul_neg, smul_smul, ← neg_smul]
      congr 1
      linear_combination (-c) * I_sq
  rw [← Complex.coe_smul, hiff, ← hL, loopOperator_eq_zero_iff]
  simp [hS']

end CircleSobolev

end TauCeti
