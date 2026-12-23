/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SpectralCoordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The represented operator of a compact form pair in an eigenbasis

Let $`P` be a compact form pair over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`: a compact
injective inclusion $`j : V \to H` of dense range and a bounded Hermitian form $`a` on $`V` whose
energy satisfies a shifted coercivity bound. It represents a partial operator $`A` on $`H`
({name}`ContinuousLinearMap.closedFormOperator` applied to the inclusion of $`P` (P.inclusion), its
injectivity (P.injective), its dense range (P.denseRange) and its form (P.form)), whose graph is the
set of pairs $`(j(w), f)` with $`a(w, v) = \langle f, j(v) \rangle` for every $`v`. Suppose that
$`H` has a Hilbert basis $`b` of images $`b(k) = j(u(k))` of variational eigenvectors,
$`a(u(k), v) = \lambda(k) \langle j(u(k)), j(v) \rangle` for every $`v`, with any index type and in
any order. This file describes $`A` in the coordinates $`\langle b(k), x \rangle` of $`H`.

* *The representative.* If $`a(w, v) = \langle f, j(v) \rangle` for every $`v`, then
  $`\langle b(k), f \rangle = \lambda(k) \langle b(k), j(w) \rangle`
  ({forward}`TauCeti.CompactFormPair.inner_eq_mul_inner_of_forall_form_apply_eq`), so
  $`f = \sum \lambda(k) \langle b(k), j(w) \rangle b(k)` and
  $`\|f\|^2 = \sum \lambda(k)^2 |\langle b(k), j(w) \rangle|^2`
  ({forward}`TauCeti.CompactFormPair.hasSum_of_forall_form_apply_eq`,
  {forward}`TauCeti.CompactFormPair.hasSum_norm_sq_of_forall_form_apply_eq`).
* *$`A` is diagonal.* When $`V` is complete, $`A` is the diagonal operator
  $`\operatorname{diagonalPMap}(b, \lambda)`
  ({name}`TauCeti.CompactFormPair.closedFormOperator_eq_diagonalPMap`, from the spectral coordinates
  file). In particular $`x` lies in the domain of $`A` exactly when
  $`\sum \lambda(k)^2 |\langle b(k), x \rangle|^2` is finite
  ({forward}`TauCeti.CompactFormPair.mem_domain_closedFormOperator_iff_summable`), and $`w : V` lies
  in {name}`TauCeti.CompactFormPair.operatorDomainV` exactly when
  $`\sum \lambda(k)^2 |\langle b(k), j(w) \rangle|^2` is finite
  ({name}`TauCeti.CompactFormPair.mem_operatorDomainV_iff_summable`). The domain of $`A` is in
  general smaller than the range of $`j`, which is described by the weaker condition
  $`\sum \lambda(k) |\langle b(k), x \rangle|^2 < \infty`
  ({name (scope := "TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.EigenExpansion")}`TauCeti.CompactFormPair.mem_range_inclusion_iff_summable`).
* *The spectrum.* When $`V` is complete, $`z - A` has a bounded inverse exactly when $`z` is none of
  the $`\lambda(k)` ({name}`TauCeti.CompactFormPair.mem_continuousResolventSet_iff`), so the
  spectrum of $`A` is exactly the set of the eigenvalues $`\lambda(k)`
  ({name}`TauCeti.CompactFormPair.spectrum_closedFormOperator`). A diagonal operator has the closure
  of its coefficients as spectrum, and here no other point is in that closure, because only finitely
  many $`\lambda(k)` lie below any bound
  ({name}`TauCeti.CompactFormPair.finite_setOf_eigenvalue_le`). Off the eigenvalues the resolvent
  $`(z - A)^{-1}` is the coefficient multiplier
  $`x \mapsto \sum (z - \lambda(k))^{-1} \langle b(k), x \rangle b(k)`
  ({forward}`TauCeti.CompactFormPair.inner_resolvent_closedFormOperator`).
* *The weak equation.* When $`V` is complete, for real $`\mu` and $`g : H` the weak equation
  $`a(w, v) - \mu \langle j(w), j(v) \rangle = \langle g, j(v) \rangle` for all $`v` is solvable
  exactly when $`g` is orthogonal to the $`b(k)` with $`\lambda(k) = \mu`
  ({forward}`TauCeti.CompactFormPair.exists_forall_form_apply_sub_eq_iff`): this is the Fredholm
  alternative, with no condition at all when $`\mu` is not an eigenvalue.

For the Dirichlet form of the Laplacian on $`(0, \pi)`, with $`V = H^1_0`, $`H = L^2` and the
eigenvectors $`\sin((k+1)(x))` of eigenvalue $`(k+1)^2`, these say that the Dirichlet Laplacian acts
on sine coefficients by multiplication by $`(k+1)^2`, that its domain consists of the $`x` with
$`\sum (k+1)^4 |\hat{x}_k|^2 < \infty`, that its spectrum is $`\{(k+1)^2 \mid k \in \mathbb{N}\}`,
and that $`-u'' - (k+1)^2 u = g` has a weak solution $`u \in H^1_0` exactly when $`g` is orthogonal
to $`\sin((k+1)(x))`.

No divergence hypothesis $`\lambda(k) \to \infty` is needed: it follows from the compactness of
$`j`. The coordinate formulas hold without completeness of $`V`, and against any single variational
eigenvector $`u` of eigenvalue $`\lambda`:
$`\langle j(u), f \rangle = \lambda \langle j(u), j(w) \rangle`
({forward}`TauCeti.CompactFormPair.inner_inclusion_eq_mul_inner_of_forall_form_apply_eq`) and
$`\langle j(u), A(x) \rangle = \lambda \langle j(u), x \rangle`
({forward}`TauCeti.CompactFormPair.inner_closedFormOperator_apply`). The results that describe the
whole domain or the spectrum of $`A` assume $`V` complete.

## References

* J. K. Hunter, _Notes on Partial Differential Equations_, Chapter 4, §4.8, Theorem 4.25 and the
  Fredholm alternative following it in §4.10.
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_,
  §VIII.3 (the spectrum of a multiplication operator).
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {P : CompactFormPair 𝕜 V H}

/-! ### Testing against a single eigenvector -/

/-- *The representative against an eigenvector.* If {lean}`u` is a variational eigenvector with
eigenvalue $`\lambda` and $`a(w, v) = \langle f, j(v) \rangle` for every $`v`, then
$`\langle j(u), f \rangle = \lambda \langle j(u), j(w) \rangle`. -/
theorem inner_inclusion_eq_mul_inner_of_forall_form_apply_eq {u w : V} {lam : ℝ} {f : H}
    (hu : u ∈ P.formEigenspace lam) (hf : ∀ v, P.form w v = ⟪f, P.inclusion v⟫_𝕜) :
    ⟪P.inclusion u, f⟫_𝕜 = (lam : 𝕜) * ⟪P.inclusion u, P.inclusion w⟫_𝕜 := by
  rw [← inner_conj_symm, ← hf, P.hermitian, mem_formEigenspace.1 hu, star_def, RCLike.conj_conj]

/-- *The represented operator against an eigenvector.* If {lean}`u` is a variational eigenvector
with eigenvalue $`\lambda`, then the operator $`A` represented by the pair satisfies
$`\langle j(u), A(x) \rangle = \lambda \langle j(u), x \rangle` for every {lean}`x` in its domain.
-/
theorem inner_closedFormOperator_apply {u : V} {lam : ℝ} (hu : u ∈ P.formEigenspace lam)
    (x : (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).domain) :
    ⟪P.inclusion u,
        ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form x⟫_𝕜 =
      (lam : 𝕜) * ⟪P.inclusion u, (x : H)⟫_𝕜 :=
  (ContinuousLinearMap.isFormalAdjoint_closedFormOperator _ _ _ _
    P.hermitian).inner_apply_eq_mul_inner
    (v := ⟨_, inclusion_mem_domain_closedFormOperator_iff.2
      (formEigenspace_le_operatorDomainV _ hu)⟩)
    ((closedFormOperator_apply_eq_smul_iff _).2 ⟨u, hu, rfl⟩) x

variable {ι : Type*} {b : HilbertBasis ι 𝕜 H} {u : ι → V} {lam : ι → ℝ}
  (hb : ∀ k, P.inclusion (u k) = b k) (heq : ∀ k, u k ∈ P.formEigenspace (lam k))
include hb heq

/-! ### The representative in coordinates -/

/-- *Coordinates of the representative.* If the images $`j(u(k))` of variational eigenvectors form a
Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues $`\lambda(k)`, and
$`a(w, v) = \langle f, j(v) \rangle` for every $`v`, then
$`\langle b(k), f \rangle = \lambda(k) \langle b(k), j(w) \rangle`. -/
theorem inner_eq_mul_inner_of_forall_form_apply_eq {w : V} {f : H}
    (hf : ∀ v, P.form w v = ⟪f, P.inclusion v⟫_𝕜) (k : ι) :
    ⟪b k, f⟫_𝕜 = (lam k : 𝕜) * ⟪b k, P.inclusion w⟫_𝕜 := by
  rw [← hb]
  exact inner_inclusion_eq_mul_inner_of_forall_form_apply_eq (heq k) hf

/-- *Expansion of the representative.* If the images $`j(u(k))` of variational eigenvectors form a
Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues $`\lambda(k)`, and
$`a(w, v) = \langle f, j(v) \rangle` for every $`v`, then
$`f = \sum \lambda(k) \langle b(k), j(w) \rangle b(k)`. -/
theorem hasSum_of_forall_form_apply_eq {w : V} {f : H}
    (hf : ∀ v, P.form w v = ⟪f, P.inclusion v⟫_𝕜) :
    HasSum (fun k ↦ ((lam k : 𝕜) * ⟪b k, P.inclusion w⟫_𝕜) • b k) f := by
  simpa only [b.repr_apply_apply, inner_eq_mul_inner_of_forall_form_apply_eq hb heq hf] using
    b.hasSum_repr f

/-- *Parseval's identity for the representative.* If the images $`j(u(k))` of variational
eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues $`\lambda(k)`, and
$`a(w, v) = \langle f, j(v) \rangle` for every $`v`, then
$`\|f\|^2 = \sum \lambda(k)^2 |\langle b(k), j(w) \rangle|^2`. -/
theorem hasSum_norm_sq_of_forall_form_apply_eq {w : V} {f : H}
    (hf : ∀ v, P.form w v = ⟪f, P.inclusion v⟫_𝕜) :
    HasSum (fun k ↦ lam k ^ 2 * ‖⟪b k, P.inclusion w⟫_𝕜‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [inner_eq_mul_inner_of_forall_form_apply_eq hb heq hf, norm_mul, norm_ofReal,
    mul_pow, sq_abs] using b.hasSum_norm_inner_sq f

/-! ### The represented operator is diagonal -/

/-- The eigenvalues $`\lambda(k)` different from a given $`z : \mathbb{k}` stay at a positive
distance from it, since only finitely many of them lie below any bound. -/
private theorem exists_pos_le_norm_sub (z : 𝕜) :
    ∃ δ > 0, ∀ k, (lam k : 𝕜) ≠ z → δ ≤ ‖z - lam k‖ := by
  have : Northcott fun k ↦ ‖z - lam k‖ := ⟨fun t ↦
    (finite_setOf_eigenvalue_le (by simpa only [hb] using b.orthonormal) heq (re z + t)).subset
      fun k (hk : ‖z - lam k‖ ≤ t) ↦ by
        have h := (abs_re_le_norm (z - lam k)).trans hk
        rw [map_sub, ofReal_re] at h
        exact (by linarith [neg_abs_le (re z - lam k)] : lam k ≤ re z + t)⟩
  rcases {k | (lam k : 𝕜) ≠ z}.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun k hk ↦ (Set.eq_empty_iff_forall_notMem.1 h k hk).elim⟩
  · obtain ⟨k₀, hk₀, hmin⟩ := Northcott.exists_min_image (fun k ↦ ‖z - lam k‖) _ h
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hk₀)), hmin⟩

variable [CompleteSpace V]

/-- *The operator domain in coordinates.* If {lean}`V` is complete and the images $`j(u(k))` of
variational eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues
$`\lambda(k)`, then $`x : H` lies in the domain of the represented operator exactly when
$`\sum \lambda(k)^2 |\langle b(k), x \rangle|^2` is finite.
-/
theorem mem_domain_closedFormOperator_iff_summable {x : H} :
    x ∈ (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).domain ↔
      Summable fun k ↦ lam k ^ 2 * ‖⟪b k, x⟫_𝕜‖ ^ 2 := by
  simp only [closedFormOperator_eq_diagonalPMap hb heq, HilbertBasis.mem_diagonalPMap_domain_iff,
    norm_mul, norm_ofReal, mul_pow, sq_abs]

/-! ### The spectrum -/

/-- *The resolvent in coordinates.* If {lean}`V` is complete and the images $`j(u(k))` of
variational eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues
$`\lambda(k)`, then at every {lean}`z` that is none of the $`\lambda(k)` the resolvent
$`(z - A)^{-1}` multiplies the {lean}`k`-th coordinate by $`(z - \lambda(k))^{-1}`. -/
theorem inner_resolvent_closedFormOperator {z : 𝕜} (hz : ∀ k, z ≠ lam k) (x : H) (k : ι) :
    ⟪b k, (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).resolvent z x⟫_𝕜 = (z - lam k)⁻¹ * ⟪b k, x⟫_𝕜 := by
  have hz' := (mem_continuousResolventSet_iff hb heq).2 hz
  rw [closedFormOperator_eq_diagonalPMap hb heq] at hz' ⊢
  exact b.inner_resolvent_diagonalPMap _ hz' x k

/-! ### The weak equation at a real spectral parameter -/

/-- *Solvability of the weak equation.* If {lean}`V` is complete and the images $`j(u(k))` of
variational eigenvectors form a Hilbert basis {lean}`b` of {lean}`H`, with eigenvalues
$`\lambda(k)`, then for every real {lean}`μ` and every $`g : H` the weak equation
$`a(w, v) - \mu \langle j(w), j(v) \rangle = \langle g, j(v) \rangle` for all $`v` has a solution
$`w : V` exactly when {lean}`g` is orthogonal to every $`b(k)` with $`\lambda(k) = \mu`. In
particular it is solvable for every {lean}`g` when {lean}`μ` is none of the $`\lambda(k)`. -/
theorem exists_forall_form_apply_sub_eq_iff (μ : ℝ) (g : H) :
    (∃ w : V, ∀ v, P.form w v - μ * ⟪P.inclusion w, P.inclusion v⟫_𝕜 = ⟪g, P.inclusion v⟫_𝕜) ↔
      ∀ k, lam k = μ → ⟪b k, g⟫_𝕜 = 0 := by
  constructor
  · -- Testing the equation against an eigenvector `u k` with `λ k = μ` gives `⟪g, b k⟫ = 0`.
    rintro ⟨w, hw⟩ k hk
    have h := inner_eq_mul_inner_of_forall_form_apply_eq hb heq (w := w)
      (f := g + (μ : 𝕜) • P.inclusion w) (fun v ↦ by
        rw [inner_add_left, inner_smul_left, conj_ofReal, ← hw, sub_add_cancel]) k
    rw [inner_add_right, inner_smul_right, hk] at h
    exact add_eq_right.1 h
  · -- Divide the coordinates of `g` by `λ k - μ` off the eigenvalue `μ`: this gives `x` with
    -- `(x, g + μ x)` on the graph of the represented operator.
    intro hg
    classical
    obtain ⟨δ, hδ, hgap⟩ := exists_pos_le_norm_sub hb heq (μ : 𝕜)
    set m : ι → 𝕜 := fun k ↦ if lam k = μ then 0 else ((lam k - μ : ℝ) : 𝕜)⁻¹
    have hm (k : ι) : ‖m k‖ ≤ δ⁻¹ := by
      by_cases hk : lam k = μ
      · simp [m, hk, hδ.le]
      · have h := hgap k (ofReal_injective.ne hk)
        rw [← ofReal_sub, norm_ofReal, abs_sub_comm] at h
        simp only [m, hk, ↓reduceIte, norm_inv, norm_ofReal]
        exact inv_anti₀ hδ h
    have hgm : g ∈ (b.diagonalPMap m).domain := by
      rw [b.diagonalPMap_domain_eq_top m hm]
      exact Submodule.mem_top
    set x := b.diagonalPMap m ⟨g, hgm⟩
    have hgraph : (x, g + (μ : 𝕜) • x) ∈ (ContinuousLinearMap.closedFormOperator P.inclusion
        P.injective P.denseRange P.form).graph := by
      rw [closedFormOperator_eq_diagonalPMap hb heq, b.mem_graph_diagonalPMap_iff]
      intro k
      rw [inner_add_right, inner_smul_right, b.inner_diagonalPMap_apply]
      by_cases hk : lam k = μ
      · simp [m, hk, hg k hk]
      · have hne : ((lam k - μ : ℝ) : 𝕜) ≠ 0 := ofReal_ne_zero.2 (sub_ne_zero.2 hk)
        simp only [m, hk, ↓reduceIte]
        field_simp
        push_cast
        ring
    obtain ⟨w, hw, hf⟩ := (ContinuousLinearMap.mem_graph_closedFormOperator_iff _ _ _ _).1 hgraph
    refine ⟨w, fun v ↦ ?_⟩
    rw [hf, hw, inner_add_left, inner_smul_left, conj_ofReal, add_sub_cancel_right]

end CompactFormPair

end TauCeti
