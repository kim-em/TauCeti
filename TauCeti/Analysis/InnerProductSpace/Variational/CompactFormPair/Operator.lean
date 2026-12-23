/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Constructions
public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace
import scripts.DocRoles

set_option doc.verso true

/-!
# The operator represented by a compact form pair

Let $`P` be a compact form pair ({name}`TauCeti.CompactFormPair` 𝕜 V H): a compact injective map
$`j : V \to H` of dense range and a bounded Hermitian form $`a` on $`V` with energy
$`q(u) = \operatorname{re} a(u, u)` and a shifted coercivity bound
$`c \|u\|^2 \le q(u) + \omega \|j(u)\|^2`. The pair represents a partial operator $`A` on $`H`, the
operator of the closed form $`a`
({name}`ContinuousLinearMap.closedFormOperator` applied to the fields
{name (full := TauCeti.CompactFormPair.inclusion)}`inclusion`,
{name (full := TauCeti.CompactFormPair.injective)}`injective`,
{name (full := TauCeti.CompactFormPair.denseRange)}`denseRange` and
{name (full := TauCeti.CompactFormPair.form)}`form` of $`P`): its graph is the set of pairs
$`(j(u), f)` with $`a(u, v) = \langle f, j(v) \rangle` for every $`v`. For the
Dirichlet form of the Laplacian on a bounded open set, $`V = H^1_0`, $`H = L^2` and $`A` is the
Dirichlet Laplacian.

This file specializes the general theory of that operator to compact form pairs, where the pair's
own constants discharge its coercivity hypotheses.

* The *form-domain part of the operator domain* ({forward}`TauCeti.CompactFormPair.operatorDomainV`)
  is the submodule of the $`u : V` with $`a(u, \cdot) = \langle f, j(\cdot) \rangle` for some
  $`f : H`; its image under $`j` is the domain of $`A`
  ({forward}`TauCeti.CompactFormPair.map_operatorDomainV`). It contains every variational eigenspace
  and does not change when the form is shifted.
* $`A` is self-adjoint when $`V` and $`H` are complete
  ({forward}`TauCeti.CompactFormPair.isSelfAdjoint_closedFormOperator`), it has compact resolvent
  when $`V` is complete ({forward}`TauCeti.CompactFormPair.hasCompactResolvent_closedFormOperator`),
  and it is bounded below
  ({forward}`TauCeti.CompactFormPair.exists_neg_mul_norm_sq_le_re_inner_closedFormOperator`).
* *The compact shifted inverse*
  ({forward}`TauCeti.CompactFormPair.exists_compact_selfAdjoint_shifted_inverse`): for every partial
  operator with the graph above and every shift $`\alpha` with
  $`c \|u\|^2 \le q(u) + \alpha \|j(u)\|^2`, $`c > 0`, the operator $`A + \alpha` has a compact,
  self-adjoint, positive two-sided inverse $`S_{\alpha}` on $`H`. It is the $`H`-forcing solution
  operator $`j \circ S` of the shifted form
  $`a_{\alpha}(u, v) = a(u, v) + \alpha \langle j(u), j(v) \rangle`
  ({name}`InnerProductSpace.formSolutionOperator`); in the convention $`R_A(z) = (z - A)^{-1}` it is
  $`-R_A(-\alpha)` ({name}`ContinuousLinearMap.resolvent_closedFormOperator_neg_ofReal`), and at
  $`\mathbb{k} = \mathbb{R}` it is the real solution operator
  {name (scope := "TauCeti.Analysis.InnerProductSpace.Variational.Spectrum")}`IsCoercive.formSolutionOperator`
  of $`a_{\alpha}`
  ({name (scope := "TauCeti.Analysis.InnerProductSpace.Variational.Spectrum")}`IsCoercive.formSolutionOperator_eq`).
  The $`V`-valued solution map of $`a_{\alpha}` has range exactly
  {forward}`TauCeti.CompactFormPair.operatorDomainV`
  ({forward}`TauCeti.CompactFormPair.range_formSolutionMap_shiftedForm`).
* *Eigenvectors.* A vector $`x` of the domain of $`A` satisfies $`A(x) = \lambda x` exactly when
  $`x = j(u)` for a variational eigenvector $`u`, $`a(u, v) = \lambda \langle j(u), j(v) \rangle`
  for all $`v` ({forward}`TauCeti.CompactFormPair.closedFormOperator_apply_eq_smul_iff`), and then
  $`S_{\alpha}(j(u)) = (\lambda + \alpha)^{-1} j(u)`
  ({forward}`TauCeti.CompactFormPair.formSolutionOperator_shiftedForm_inclusion`). Applied to an
  eigenbasis $`(j u_n)` of $`H` made of variational eigenvectors, this identifies it with an
  eigenbasis of $`A` and of its compact shifted inverse.

## References

* J. K. Hunter, _Notes on Partial Differential Equations_, Chapter 4, §4.8 (compactness of the
  resolvent, equation (4.26)) and Theorem 4.25.
* T. Kato, _Perturbation Theory for Linear Operators_, Chapter VI, §2.1, Theorem 2.1.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (P : CompactFormPair 𝕜 V H)

/-! ### The form-domain part of the operator domain -/

/-- The *form-domain part of the operator domain* of a compact form pair: the $`u : V` whose
functional $`v \mapsto a(u, v)` is represented in {lean}`H`, $`a(u, v) = \langle f, j(v) \rangle`
for some $`f : H`. Its image under $`j` is the domain of the operator represented by the pair, which
sends $`j(u)` to $`f`. -/
def operatorDomainV : Submodule 𝕜 V :=
  (ContinuousLinearMap.closedFormDomain P.inclusion P.form).comap (P.inclusion : V →ₗ[𝕜] H)

variable {P} {u : V}

/-- Membership in the form-domain part of the operator domain: $`a(u, \cdot)` has a representative
$`f : H`, $`a(u, v) = \langle f, j(v) \rangle` for every $`v`. -/
@[simp]
theorem mem_operatorDomainV :
    u ∈ P.operatorDomainV ↔ ∃ f : H, ∀ v, P.form u v = ⟪f, P.inclusion v⟫_𝕜 := by
  rw [operatorDomainV, Submodule.mem_comap, ContinuousLinearMap.mem_closedFormDomain_iff]
  refine ⟨fun ⟨w, hw, hf⟩ ↦ P.injective hw ▸ hf, fun hf ↦ ⟨u, rfl, hf⟩⟩

/-- The image $`j(u)` lies in the domain of the represented operator exactly when {lean}`u` lies in
the form-domain part of the operator domain. -/
theorem inclusion_mem_domain_closedFormOperator_iff :
    P.inclusion u ∈ (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).domain ↔ u ∈ P.operatorDomainV := by
  rw [ContinuousLinearMap.domain_closedFormOperator, operatorDomainV, Submodule.mem_comap,
    ContinuousLinearMap.coe_coe]

variable (P) in
/-- The domain of the represented operator is the image of the form-domain part of the operator
domain under $`j`. -/
theorem map_operatorDomainV :
    P.operatorDomainV.map (P.inclusion : V →ₗ[𝕜] H) =
      (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).domain := by
  rw [ContinuousLinearMap.domain_closedFormOperator, operatorDomainV,
    Submodule.map_comap_eq_of_le]
  exact ContinuousLinearMap.closedFormDomain_le_range P.inclusion P.form

variable (P) in
/-- Shifting the form by a real multiple of $`\langle j(\cdot), j(\cdot) \rangle` does not change
the form-domain part of the operator domain. -/
@[simp]
theorem operatorDomainV_shift (α : ℝ) : (P.shift α).operatorDomainV = P.operatorDomainV := by
  rw [operatorDomainV, operatorDomainV, shift_inclusion, shift_form,
    ContinuousLinearMap.closedFormDomain_shiftedForm]

/-- Every variational eigenspace lies in the form-domain part of the operator domain: for
$`u` with $`a(u, v) = \lambda \langle j(u), j(v) \rangle`, the representative is $`\lambda j(u)`. -/
theorem formEigenspace_le_operatorDomainV (lam : ℝ) : P.formEigenspace lam ≤ P.operatorDomainV :=
  fun u hu ↦ mem_operatorDomainV.2 ⟨(lam : 𝕜) • P.inclusion u, fun v ↦ by
    rw [mem_formEigenspace.1 hu v, inner_smul_left, conj_ofReal]⟩

/-- *Eigenvectors of the represented operator.* A vector {lean}`x` of the domain of the operator
$`A` represented by the pair satisfies $`A(x) = \lambda x` exactly when $`x = j(u)` for a
variational eigenvector $`u`, that is $`a(u, v) = \lambda \langle j(u), j(v) \rangle` for every
$`v`. -/
theorem closedFormOperator_apply_eq_smul_iff {lam : ℝ}
    (x : (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).domain) :
    ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form x =
        (lam : 𝕜) • (x : H) ↔
      ∃ u ∈ P.formEigenspace lam, P.inclusion u = x := by
  constructor
  · intro hx
    obtain ⟨u, hux, -⟩ :=
      (ContinuousLinearMap.mem_domain_closedFormOperator_iff _ _ _ _).1 x.property
    refine ⟨u, mem_formEigenspace.2 fun v ↦ ?_, hux⟩
    rw [← ContinuousLinearMap.inner_closedFormOperator _ _ _ _ hux v, hx, ← hux, inner_smul_left,
      conj_ofReal]
  · rintro ⟨u, hu, hux⟩
    refine ContinuousLinearMap.closedFormOperator_apply_eq _ _ _ _ hux fun v ↦ ?_
    rw [← hux, inner_smul_left, conj_ofReal, mem_formEigenspace.1 hu v]

variable (P) in
/-- *The represented operator is bounded below*: for some real $`\omega`,
$`-\omega \|x\|^2 \le \operatorname{re} \langle A(x), x \rangle` on its domain. Any shift $`\omega`
of the coercivity bound of the pair works. -/
theorem exists_neg_mul_norm_sq_le_re_inner_closedFormOperator :
    ∃ ω : ℝ, ∀ x : (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
        P.form).domain,
      -ω * ‖(x : H)‖ ^ 2 ≤
        re ⟪ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form x,
          (x : H)⟫_𝕜 := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_shifted_coercive
  exact ⟨ω, ContinuousLinearMap.neg_mul_norm_sq_le_re_inner_closedFormOperator _ _ _ _ hc.le h⟩

/-! ### The compact shifted inverse -/

section ShiftedInverse

variable [CompleteSpace V]

variable (P) in
/-- Some real shift of the form of a compact form pair has invertible Fréchet–Riesz operator:
any shift $`\omega` of the coercivity bound of the pair works. -/
theorem exists_isUnit_continuousLinearMapOfBilin_shiftedForm :
    ∃ α : ℝ, IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (ContinuousLinearMap.shiftedForm P.inclusion P.form α)) := by
  obtain ⟨c, hc, ω, h⟩ := P.exists_shifted_coercive
  exact ⟨ω, ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm _ hc le_rfl h⟩

variable (P) in
/-- *The represented operator is self-adjoint.* -/
theorem isSelfAdjoint_closedFormOperator [CompleteSpace H] :
    IsSelfAdjoint
      (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange P.form) :=
  have ⟨_, hunit⟩ := P.exists_isUnit_continuousLinearMapOfBilin_shiftedForm
  ContinuousLinearMap.isSelfAdjoint_closedFormOperator _ _ _ _ P.hermitian hunit

variable (P) in
/-- *The represented operator has compact resolvent*, since $`j` is compact. -/
theorem hasCompactResolvent_closedFormOperator :
    (ContinuousLinearMap.closedFormOperator P.inclusion P.injective P.denseRange
      P.form).HasCompactResolvent :=
  have ⟨_, hunit⟩ := P.exists_isUnit_continuousLinearMapOfBilin_shiftedForm
  ContinuousLinearMap.hasCompactResolvent_closedFormOperator _ _ _ P.isCompactOperator _ hunit

variable (P) in
/-- The solution map $`S : H \to V` of the shifted form,
$`a_{\alpha}(S(h), v) = \langle h, j(v) \rangle`, has range exactly the form-domain part of the
operator domain. -/
theorem range_formSolutionMap_shiftedForm {α : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (ContinuousLinearMap.shiftedForm P.inclusion P.form α))) :
    LinearMap.range (InnerProductSpace.formSolutionMap
      (ContinuousLinearMap.shiftedForm P.inclusion P.form α) hunit P.inclusion : H →ₗ[𝕜] V) =
      P.operatorDomainV := by
  have h := ContinuousLinearMap.range_formSolutionOperator_shiftedForm P.inclusion P.form hunit
  rw [InnerProductSpace.formSolutionOperator_eq_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp] at h
  rw [operatorDomainV, ← h, Submodule.comap_map_eq_of_injective P.injective]

/-- *The shifted inverse on eigenvectors.* For a variational eigenvector {lean}`u` with eigenvalue
$`\lambda`, the solution operator $`S_{\alpha}` of the shifted form satisfies
$`S_{\alpha}(j(u)) = (\lambda + \alpha)^{-1} j(u)`. When $`\lambda + \alpha = 0` this reads
$`S_{\alpha}(j(u)) = 0`; invertibility of the shifted form then forces $`u = 0`. -/
theorem formSolutionOperator_shiftedForm_inclusion {α lam : ℝ}
    (hunit : IsUnit (InnerProductSpace.continuousLinearMapOfBilin
      (ContinuousLinearMap.shiftedForm P.inclusion P.form α)))
    (hu : u ∈ P.formEigenspace lam) :
    InnerProductSpace.formSolutionOperator (ContinuousLinearMap.shiftedForm P.inclusion P.form α)
        hunit P.inclusion (P.inclusion u) = ((lam + α : ℝ) : 𝕜)⁻¹ • P.inclusion u := by
  -- On the eigenvector the shifted form is `(λ + α) ⟪j u, j ·⟫`.
  have hα (v : V) : ContinuousLinearMap.shiftedForm P.inclusion P.form α u v =
      ((lam + α : ℝ) : 𝕜) * ⟪P.inclusion u, P.inclusion v⟫_𝕜 := by
    rw [ContinuousLinearMap.shiftedForm_apply, mem_formEigenspace.1 hu v, ofReal_add, add_mul]
  rw [InnerProductSpace.formSolutionOperator_apply, ← map_smul]
  congr 1
  refine (InnerProductSpace.eq_formSolutionMap _ hunit P.inclusion fun v ↦ ?_).symm
  rcases eq_or_ne (lam + α) 0 with h0 | h0
  · -- A solution of the homogeneous shifted equation vanishes.
    have : u = 0 := by
      simpa using InnerProductSpace.eq_formSolutionMap _ hunit P.inclusion (h := 0)
        fun v ↦ by rw [hα v, h0, ofReal_zero, zero_mul, inner_zero_left]
    simp [this]
  · generalize lam + α = c at h0 hα ⊢
    simp [hα v, h0]

/-- *The compact shifted inverse of the represented operator.* Let {lean}`A` be a partial operator
on {lean}`H` whose graph is the representing relation of the pair, the pairs $`(j(u), f)` with
$`a(u, v) = \langle f, j(v) \rangle` for every $`v`, and let {lean}`α` be a shift with
$`c \|u\|^2 \le q(u) + \alpha \|j(u)\|^2` for some $`c > 0` (every {lean}`α` at least the shift
$`\omega` of a coercivity bound of the pair qualifies, with the same {lean}`c`). Then $`A + \alpha`
has a compact, self-adjoint, positive two-sided inverse $`S` on {lean}`H`: $`(A + \alpha) S h = h`
for every $`h : H`, and $`S ((A + \alpha) x) = x` on the domain of {lean}`A`. -/
theorem exists_compact_selfAdjoint_shifted_inverse [CompleteSpace H] {A : H →ₗ.[𝕜] H}
    (hA : ∀ x f : H, (x, f) ∈ A.graph ↔
      ∃ u : V, P.inclusion u = x ∧ ∀ v, P.form u v = ⟪f, P.inclusion v⟫_𝕜)
    {c α : ℝ} (hc : 0 < c) (hcoer : ∀ u, c * ‖u‖ ^ 2 ≤ P.energy u + α * ‖P.inclusion u‖ ^ 2) :
    ∃ S : H →L[𝕜] H, IsCompactOperator S ∧ IsSelfAdjoint S ∧ S.IsPositive ∧
      (∀ h : H, ∃ hS : S h ∈ A.domain, A ⟨S h, hS⟩ + (α : 𝕜) • S h = h) ∧
      ∀ x : A.domain, S (A x + (α : 𝕜) • (x : H)) = x := by
  obtain rfl := ContinuousLinearMap.eq_closedFormOperator_of_mem_graph_iff _ P.injective
    P.denseRange _ hA
  have hunit := ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm P.inclusion hc
    le_rfl fun u ↦ by simpa only [energy_def] using hcoer u
  have hherm := ContinuousLinearMap.shiftedForm_eq_star P.inclusion P.hermitian α
  refine ⟨InnerProductSpace.formSolutionOperator _ hunit P.inclusion,
    InnerProductSpace.isCompactOperator_formSolutionOperator _ hunit P.isCompactOperator,
    InnerProductSpace.isSelfAdjoint_formSolutionOperator _ hunit _ hherm,
    InnerProductSpace.isPositive_formSolutionOperator _ hunit _ hherm fun u ↦ ?_,
    fun h ↦ ⟨ContinuousLinearMap.formSolutionOperator_shiftedForm_mem_domain _ P.injective
      P.denseRange _ hunit h, by simp⟩,
    ContinuousLinearMap.formSolutionOperator_shiftedForm_apply_add_smul _ P.injective
      P.denseRange _ hunit⟩
  rw [ContinuousLinearMap.re_shiftedForm_self, ← energy_def]
  exact (mul_nonneg hc.le (sq_nonneg _)).trans (hcoer u)

end ShiftedInverse

end CompactFormPair

end TauCeti
