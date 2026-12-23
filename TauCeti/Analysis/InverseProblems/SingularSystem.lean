/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Singular systems and the Picard criterion

A _singular system_ $`(\sigma, e, g)` of a bounded operator $`K` from $`X` to $`Y` (a continuous
$`\Bbbk`-linear map) between Hilbert spaces consists of orthonormal families $`e` in $`X` and $`g`
in $`Y` and positive numbers $`\sigma`, indexed by the same type, with $`K e_i = \sigma_i g_i` and
$`K^* g_i = \sigma_i e_i`, which is complete in the sense that a vector orthogonal to every $`e_i`
lies in the kernel of $`K`. The index type is arbitrary and carries no order: a finite index type is
an operator of finite rank, and a singular value of multiplicity $`m` is $`m` indices with the same
$`\sigma`. Every compact operator has a singular system, read off its Schmidt series
({forward}`IsCompactOperator.exists_isSingularSystem`), with singular values tending to zero.

The singular system diagonalizes $`K`: it is the coordinate system in which the equation of the
first kind $`K x = y` is solved, and in which the regularization schemes for that equation act
by filtering the coefficients. All series are {name}`HasSum` statements, never {name}`tsum`, since a
{name}`tsum` of a non-summable family is $`0`.

## Main declarations

* {forward}`TauCeti.IsSingularSystem`: the predicate.
* {forward}`IsCompactOperator.exists_isSingularSystem`: every compact operator has a singular
  system, indexed by a countable set, whose singular values tend to zero along the cofinite filter.
* {forward}`TauCeti.IsSingularSystem.hasSum_apply`: the singular value expansion
  $`K x = \sum_i \sigma_i \langle e_i, x\rangle g_i`, and
  {forward}`TauCeti.IsSingularSystem.hasSum_norm_apply_sq`:
  $`\|K x\|^2 = \sum_i \sigma_i^2 |\langle e_i, x\rangle|^2`.
* {forward}`TauCeti.IsSingularSystem.ker_eq_orthogonal_span`: the kernel of $`K` is the orthogonal
  complement of the $`e_i`, and {forward}`TauCeti.IsSingularSystem.hasSum_inner_smul`: every $`x`
  orthogonal to the kernel is $`\sum_i \langle e_i, x\rangle e_i`.
* {forward}`TauCeti.IsSingularSystem.adjoint`,
  {forward}`TauCeti.IsSingularSystem.adjoint_comp_self`: $`(\sigma, g, e)` is a singular system of
  $`K^*`, and $`(\sigma^2, e, e)` one of $`K^* K`.
* {forward}`TauCeti.IsSingularSystem.finiteDimensional_range_iff`: the range of $`K` is
  finite-dimensional exactly when the index type is finite.
* {forward}`TauCeti.IsSingularSystem.exists_eq_image_iff_picard`: *Picard's criterion*, $`K x = y`
  has a solution exactly when $`y` is orthogonal to the kernel of $`K^*` and
  $`\sum_i |\langle g_i, y\rangle|^2 / \sigma_i^2 < \infty`; and
  {forward}`TauCeti.IsSingularSystem.exists_hasSum_picard`: the Picard series
  $`\sum_i \sigma_i^{-1} \langle g_i, y\rangle e_i` then converges to the solution orthogonal to the
  kernel of $`K`.

## References

* R. Kress, _Linear Integral Equations_, 3rd ed., Springer, 2014: Definition 15.15 and
  Theorem 15.16 (singular systems, their existence for compact operators and the singular value
  expansion), Theorem 15.18 (Picard).
* H. W. Engl, M. Hanke, A. Neubauer, _Regularization of Inverse Problems_, Kluwer, 1996:
  (2.20)–(2.23) and Theorem 2.8.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 X Y ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- A *singular system* $`(\sigma, e, g)` of a bounded operator {lean}`K` between Hilbert spaces:
orthonormal families {lean}`e` in {lean}`X` and {lean}`g` in {lean}`Y` and positive numbers
{lean}`σ` with $`K e_i = \sigma_i g_i` and $`K^* g_i = \sigma_i e_i`, complete in the sense that a
vector orthogonal to every $`e_i` lies in the kernel of {lean}`K`. The index type is arbitrary and
unordered; finite rank is a finite index type. -/
structure IsSingularSystem (K : X →L[𝕜] Y) (σ : ι → ℝ) (e : ι → X) (g : ι → Y) : Prop where
  orthonormal_e : Orthonormal 𝕜 e
  orthonormal_g : Orthonormal 𝕜 g
  pos : ∀ i, 0 < σ i
  apply_e : ∀ i, K (e i) = (σ i : 𝕜) • g i
  adjoint_apply_g : ∀ i, ContinuousLinearMap.adjoint K (g i) = (σ i : 𝕜) • e i
  apply_eq_zero : ∀ x, (∀ i, ⟪e i, x⟫_𝕜 = 0) → K x = 0

namespace IsSingularSystem

variable {K : X →L[𝕜] Y} {σ : ι → ℝ} {e : ι → X} {g : ι → Y}

/-- A singular value is nonzero as a scalar of {lean}`𝕜`. -/
theorem ofReal_ne_zero (h : IsSingularSystem K σ e g) (i : ι) : (σ i : 𝕜) ≠ 0 :=
  RCLike.ofReal_ne_zero.2 (h.pos i).ne'

/-- Scaling by a singular value scales the norm: $`\|\sigma_i c\| = \sigma_i \|c\|`. -/
private theorem norm_ofReal_mul (h : IsSingularSystem K σ e g) (i : ι) (c : 𝕜) :
    ‖(σ i : 𝕜) * c‖ = σ i * ‖c‖ := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (h.pos i)]

/-- The singular relation $`\langle g_i, K x\rangle = \sigma_i \langle e_i, x\rangle`: the
coefficients of {lean}`K x` along {lean}`g` are those of {lean}`x` along {lean}`e`, scaled by the
singular values. -/
theorem inner_g_apply (h : IsSingularSystem K σ e g) (i : ι) (x : X) :
    ⟪g i, K x⟫_𝕜 = (σ i : 𝕜) * ⟪e i, x⟫_𝕜 := by
  rw [← ContinuousLinearMap.adjoint_inner_left, h.adjoint_apply_g, inner_smul_left,
    RCLike.conj_ofReal]

/-- The dual singular relation $`\langle e_i, K^* y\rangle = \sigma_i \langle g_i, y\rangle`. -/
theorem inner_e_adjoint_apply (h : IsSingularSystem K σ e g) (i : ι) (y : Y) :
    ⟪e i, ContinuousLinearMap.adjoint K y⟫_𝕜 = (σ i : 𝕜) * ⟪g i, y⟫_𝕜 := by
  rw [ContinuousLinearMap.adjoint_inner_right, h.apply_e, inner_smul_left, RCLike.conj_ofReal]

/-- Each $`e_i` is orthogonal to the kernel of {lean}`K`, since $`e_i = \sigma_i^{-1} K^* g_i`. -/
theorem e_mem_orthogonal_ker (h : IsSingularSystem K σ e g) (i : ι) :
    e i ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro x hx
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
  have := h.inner_g_apply i x
  rw [hx, inner_zero_right, eq_comm, mul_eq_zero] at this
  rw [← inner_conj_symm, this.resolve_left (h.ofReal_ne_zero i), map_zero]

/-- The kernel of {lean}`K` is the orthogonal complement of the span of the $`e_i`. -/
theorem ker_eq_orthogonal_span (h : IsSingularSystem K σ e g) :
    LinearMap.ker (K : X →ₗ[𝕜] Y) = (Submodule.span 𝕜 (Set.range e))ᗮ := by
  refine le_antisymm ?_ fun x hx ↦ h.apply_eq_zero x fun i ↦
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hx
  refine (Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le ?_)
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact h.e_mem_orthogonal_ker i

/-- The sum of a convergent series $`\sum_i c_i e_i` is orthogonal to the kernel of {lean}`K`, a
closed subspace that contains every $`e_i`. -/
private theorem mem_orthogonal_ker_of_hasSum (h : IsSingularSystem K σ e g) {c : ι → 𝕜} {x : X}
    (hx : HasSum (fun i ↦ c i • e i) x) : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ :=
  Submodule.isClosed_orthogonal _ |>.mem_of_tendsto hx <| .of_forall fun _ ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (h.e_mem_orthogonal_ker i)

/-- The Fourier series of {lean}`x` along {lean}`e` converges to a vector $`s` with $`x - s` in the
kernel of {lean}`K`. -/
private theorem exists_hasSum_inner_smul (h : IsSingularSystem K σ e g) (x : X) :
    ∃ s, HasSum (fun i ↦ ⟪e i, x⟫_𝕜 • e i) s ∧ K (x - s) = 0 := by
  obtain ⟨s, hs⟩ : Summable fun i ↦ ⟪e i, x⟫_𝕜 • e i := by
    simpa using (h.orthonormal_e.orthogonalFamily.summable_iff_norm_sq_summable _).2
      (h.orthonormal_e.inner_products_summable x)
  refine ⟨s, hs, h.apply_eq_zero _ fun i ↦ ?_⟩
  rw [inner_sub_right, h.orthonormal_e.inner_eq_of_hasSum hs, sub_self]

/-- *The singular value expansion* $`K x = \sum_i \sigma_i \langle e_i, x\rangle g_i`. -/
theorem hasSum_apply (h : IsSingularSystem K σ e g) (x : X) :
    HasSum (fun i ↦ ((σ i : 𝕜) * ⟪e i, x⟫_𝕜) • g i) (K x) := by
  obtain ⟨s, hs, hK⟩ := h.exists_hasSum_inner_smul x
  rw [map_sub, sub_eq_zero] at hK
  rw [hK]
  convert hs.mapL K using 2 with i
  rw [map_smul, h.apply_e, smul_smul, mul_comm]

/-- *The norm in the singular value expansion*:
$`\|K x\|^2 = \sum_i \sigma_i^2 |\langle e_i, x\rangle|^2`. -/
theorem hasSum_norm_apply_sq (h : IsSingularSystem K σ e g) (x : X) :
    HasSum (fun i ↦ σ i ^ 2 * ‖⟪e i, x⟫_𝕜‖ ^ 2) (‖K x‖ ^ 2) := by
  -- The terms of the singular value expansion of `K x` are pairwise orthogonal.
  have hv : Pairwise fun i j ↦
      ⟪((σ i : 𝕜) * ⟪e i, x⟫_𝕜) • g i, ((σ j : 𝕜) * ⟪e j, x⟫_𝕜) • g j⟫_𝕜 = 0 :=
    fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, h.orthonormal_g.inner_eq_zero hij]
  simpa only [norm_smul, h.norm_ofReal_mul, h.orthonormal_g.1, mul_one, mul_pow] using
    hasSum_norm_sq_of_pairwise_inner_eq_zero hv (h.hasSum_apply x)

/-- Every vector orthogonal to the kernel of {lean}`K` is the sum
$`\sum_i \langle e_i, x\rangle e_i` of its expansion along {lean}`e`. -/
theorem hasSum_inner_smul (h : IsSingularSystem K σ e g) {x : X}
    (hx : x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ) :
    HasSum (fun i ↦ ⟪e i, x⟫_𝕜 • e i) x := by
  obtain ⟨s, hs, hK⟩ := h.exists_hasSum_inner_smul x
  -- `x - s` lies both in the kernel of `K` and in its orthogonal complement.
  have hxs : x - s ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y)) ⊓ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ :=
    ⟨hK, Submodule.sub_mem _ hx (h.mem_orthogonal_ker_of_hasSum hs)⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hxs
  rw [← hxs] at hs
  exact hs

/-- $`(\sigma, g, e)` is a singular system of the adjoint $`K^*`. -/
protected theorem adjoint (h : IsSingularSystem K σ e g) :
    IsSingularSystem (ContinuousLinearMap.adjoint K) σ g e where
  orthonormal_e := h.orthonormal_g
  orthonormal_g := h.orthonormal_e
  pos := h.pos
  apply_e := h.adjoint_apply_g
  adjoint_apply_g i := by rw [ContinuousLinearMap.adjoint_adjoint, h.apply_e]
  apply_eq_zero y hy := by
    -- `K* y` is orthogonal to the kernel of `K`, so it is the sum of its expansion along `e`,
    -- whose coefficients `σᵢ ⟪gᵢ, y⟫` vanish.
    refine (h.hasSum_inner_smul (K.adjoint_apply_mem_orthogonal_ker y)).unique ?_
    simp [h.inner_e_adjoint_apply, hy]

/-- $`(\sigma^2, e, e)` is a singular system of the Gram operator $`K^* K`. -/
theorem adjoint_comp_self (h : IsSingularSystem K σ e g) :
    IsSingularSystem (ContinuousLinearMap.adjoint K ∘L K) (fun i ↦ σ i ^ 2) e e := by
  have happly (i : ι) :
      (ContinuousLinearMap.adjoint K ∘L K) (e i) = ((σ i ^ 2 : ℝ) : 𝕜) • e i := by
    rw [ContinuousLinearMap.comp_apply, h.apply_e, map_smul, h.adjoint_apply_g, smul_smul,
      RCLike.ofReal_pow, sq]
  exact
    { orthonormal_e := h.orthonormal_e
      orthonormal_g := h.orthonormal_e
      pos i := pow_pos (h.pos i) 2
      apply_e := happly
      adjoint_apply_g i := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, happly]
      apply_eq_zero x hx := by
        rw [ContinuousLinearMap.comp_apply, h.apply_eq_zero x hx, map_zero] }

/-- Each $`g_i` lies in the range of {lean}`K`, as $`K(\sigma_i^{-1} e_i)`. -/
theorem g_mem_range (h : IsSingularSystem K σ e g) (i : ι) :
    g i ∈ LinearMap.range (K : X →ₗ[𝕜] Y) :=
  ⟨(σ i : 𝕜)⁻¹ • e i, by
    rw [ContinuousLinearMap.coe_coe, map_smul, h.apply_e, smul_smul,
      inv_mul_cancel₀ (h.ofReal_ne_zero i), one_smul]⟩

/-- *Finite rank*: the range of {lean}`K` is finite-dimensional exactly when the singular system is
finite. -/
theorem finiteDimensional_range_iff (h : IsSingularSystem K σ e g) :
    FiniteDimensional 𝕜 (LinearMap.range (K : X →ₗ[𝕜] Y)) ↔ Finite ι := by
  constructor
  · intro hfin
    -- The `gᵢ` are linearly independent vectors of the range.
    have hli : LinearIndependent 𝕜 fun i ↦
        (⟨g i, h.g_mem_range i⟩ : LinearMap.range (K : X →ₗ[𝕜] Y)) :=
      LinearIndependent.of_comp (LinearMap.range (K : X →ₗ[𝕜] Y)).subtype
        h.orthonormal_g.linearIndependent
    exact hli.finite
  · intro hι
    have := Fintype.ofFinite ι
    have := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range g)
    -- The range lies in the span of the finitely many `gᵢ`.
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span 𝕜 (Set.range g)) ?_
    rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.coe_coe, (h.hasSum_apply x).unique (hasSum_fintype _)]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The Picard series of {lean}`y` converges to a solution of $`K x = y` orthogonal to the kernel of
{lean}`K`, provided {lean}`y` is orthogonal to the kernel of $`K^*` and its Picard sum
$`\sum_i |\langle g_i, y\rangle|^2 / \sigma_i^2` is finite. -/
private theorem exists_hasSum_picard_of_summable (h : IsSingularSystem K σ e g) {y : Y}
    (hy : y ∈ (LinearMap.ker (ContinuousLinearMap.adjoint K : Y →ₗ[𝕜] X))ᗮ)
    (hsum : Summable fun i ↦ ‖⟪g i, y⟫_𝕜‖ ^ 2 / σ i ^ 2) :
    ∃ x, HasSum (fun i ↦ ((σ i : 𝕜)⁻¹ * ⟪g i, y⟫_𝕜) • e i) x ∧ K x = y ∧
      x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ := by
  obtain ⟨x, hx⟩ : Summable fun i ↦ ((σ i : 𝕜)⁻¹ * ⟪g i, y⟫_𝕜) • e i := by
    refine (h.orthonormal_e.orthogonalFamily.summable_iff_norm_sq_summable
      fun i ↦ (σ i : 𝕜)⁻¹ * ⟪g i, y⟫_𝕜).2 ?_
    simpa [norm_mul, norm_inv, mul_pow, div_eq_inv_mul] using hsum
  refine ⟨x, hx, ?_, h.mem_orthogonal_ker_of_hasSum hx⟩
  -- `K x = ∑ ⟪gᵢ, y⟫ gᵢ`, and `y` minus this sum is in `ker K* ∩ (ker K*)ᗮ = 0`.
  have hKx : HasSum (fun i ↦ ⟪g i, y⟫_𝕜 • g i) (K x) := by
    convert hx.mapL K using 2 with i
    rw [map_smul, h.apply_e, smul_smul, mul_comm, ← mul_assoc, mul_inv_cancel₀ (h.ofReal_ne_zero i),
      one_mul]
  have hdiff : y - K x ∈ LinearMap.ker (ContinuousLinearMap.adjoint K : Y →ₗ[𝕜] X) ⊓
      (LinearMap.ker (ContinuousLinearMap.adjoint K : Y →ₗ[𝕜] X))ᗮ := by
    refine ⟨h.adjoint.apply_eq_zero _ fun i ↦ ?_, Submodule.sub_mem _ hy ?_⟩
    · rw [inner_sub_right, h.orthonormal_g.inner_eq_of_hasSum hKx, sub_self]
    · exact K.apply_mem_orthogonal_ker_adjoint x
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
  exact hdiff.symm

/-- *Picard's criterion*: $`K x = y` has a solution exactly when {lean}`y` is orthogonal to the
kernel of $`K^*` and $`\sum_i |\langle g_i, y\rangle|^2 / \sigma_i^2 < \infty`. -/
theorem exists_eq_image_iff_picard (h : IsSingularSystem K σ e g) (y : Y) :
    (∃ x, K x = y) ↔ y ∈ (LinearMap.ker (ContinuousLinearMap.adjoint K : Y →ₗ[𝕜] X))ᗮ ∧
      Summable fun i ↦ ‖⟪g i, y⟫_𝕜‖ ^ 2 / σ i ^ 2 := by
  refine ⟨?_, fun ⟨hy, hsum⟩ ↦ (h.exists_hasSum_picard_of_summable hy hsum).imp
    fun x hx ↦ hx.2.1⟩
  rintro ⟨x, rfl⟩
  refine ⟨K.apply_mem_orthogonal_ker_adjoint x, ?_⟩
  -- `|⟪gᵢ, K x⟫|² / σᵢ² = |⟪eᵢ, x⟫|²`, which is summable by Bessel's inequality.
  convert h.orthonormal_e.inner_products_summable x using 2 with i
  rw [h.inner_g_apply, h.norm_ofReal_mul, mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 (h.pos i).ne')]

/-- *The Picard series*: if $`K x = y` is solvable, then
$`\sum_i \sigma_i^{-1} \langle g_i, y\rangle e_i` converges to a solution orthogonal to the kernel
of {lean}`K`. -/
theorem exists_hasSum_picard (h : IsSingularSystem K σ e g) {y : Y} (hy : ∃ x, K x = y) :
    ∃ x, HasSum (fun i ↦ ((σ i : 𝕜)⁻¹ * ⟪g i, y⟫_𝕜) • e i) x ∧ K x = y ∧
      x ∈ (LinearMap.ker (K : X →ₗ[𝕜] Y))ᗮ :=
  have ⟨hy, hsum⟩ := (h.exists_eq_image_iff_picard y).1 hy
  h.exists_hasSum_picard_of_summable hy hsum

end IsSingularSystem

/-- A Schmidt basis {lean}`b` of {lean}`K`, a Hilbert basis indexed by its own vectors whose images
are pairwise orthogonal, gives a singular system of {lean}`K` indexed by the basis vectors $`v` with
$`K v \ne 0`, with singular values $`\|K v\|` and $`g(v) = \|K v\|^{-1} K v`. -/
private theorem isSingularSystem_of_pairwise {K : X →L[𝕜] Y} {t : Set X} (b : HilbertBasis t 𝕜 X)
    (hb : ⇑b = ((↑) : t → X)) (hT : Pairwise fun i j ↦ ⟪K (b i), K (b j)⟫_𝕜 = 0) :
    IsSingularSystem K (fun v : {v | v ∈ t ∧ K v ≠ 0} ↦ ‖K v‖) (fun v ↦ (v : X))
      (fun v ↦ (‖K v‖ : 𝕜)⁻¹ • K v) := by
  have hst : {v | v ∈ t ∧ K v ≠ 0} ⊆ t := fun v hv ↦ hv.1
  have hσ (v : {v | v ∈ t ∧ K v ≠ 0}) : (‖K v‖ : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 v.property.2)
  refine
    { orthonormal_e := ?_
      orthonormal_g := ⟨fun v ↦ ?_, fun v w hvw ↦ ?_⟩
      pos v := norm_pos_iff.2 v.property.2
      apply_e v := by rw [smul_smul, mul_inv_cancel₀ (hσ v), one_smul]
      adjoint_apply_g v := ?_
      apply_eq_zero x hx := ?_ }
  · have := b.orthonormal.comp (Set.inclusion hst) (Set.inclusion_injective hst)
    rwa [hb] at this
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 v.property.2)]
  · have : ⟪K v, K w⟫_𝕜 = 0 := by
      simpa [hb] using hT (i := ⟨v, v.property.1⟩) (j := ⟨w, w.property.1⟩) fun h ↦
        hvw (Subtype.ext (Subtype.mk.inj h))
    simp [inner_smul_left, inner_smul_right, this]
  · -- `v` is an eigenvector of `K* K` with eigenvalue `‖K v‖²`.
    have hKK : ContinuousLinearMap.adjoint K (K v) = ((‖K v‖ ^ 2 : ℝ) : 𝕜) • (v : X) := by
      simpa [hb] using b.adjoint_apply_apply hT ⟨v, v.property.1⟩
    rw [map_smul, hKK, smul_smul, RCLike.ofReal_pow, sq, ← mul_assoc, inv_mul_cancel₀ (hσ v),
      one_mul]
  · -- Expand `K x` in the basis: the terms with `K bᵢ ≠ 0` vanish by the hypothesis on `x`.
    refine (b.hasSum_inner_smul_apply K x).unique ?_
    convert hasSum_zero with i
    by_cases hi : K (b i) = 0
    · rw [hi, smul_zero]
    · rw [hb] at hi ⊢
      rw [hx ⟨i, i.property, hi⟩, RingHom.id_apply, zero_smul]

/-- *Every compact operator has a singular system*, indexed by a countable set of vectors of
{lean}`X`, whose singular values tend to zero along the cofinite filter. It is read off the Schmidt
series of {lean}`K`: the indices are the vectors $`v` of a Schmidt basis with $`K v \ne 0`, the
singular values are $`\|K v\|`, and $`g(v) = \|K v\|^{-1} K v`. -/
theorem _root_.IsCompactOperator.exists_isSingularSystem {K : X →L[𝕜] Y}
    (hK : IsCompactOperator K) :
    ∃ (s : Set X) (σ : s → ℝ) (g : s → Y), s.Countable ∧
      IsSingularSystem K σ (fun i ↦ (i : X)) g ∧ Tendsto σ cofinite (𝓝 0) := by
  obtain ⟨t, b, hb, hT⟩ := hK.exists_hilbertBasis_pairwise_inner_eq_zero
  have hsys := isSingularSystem_of_pairwise b hb hT
  have hlim := hsys.orthonormal_e.tendsto_norm_apply_cofinite hK
  refine ⟨_, _, _, ?_, hsys, hlim⟩
  -- All but countably many indices have singular value `0`, and none does.
  have hcount := hlim.countable_compl_preimage_ker
  rw [ker_nhds, Set.preimage_singleton_eq_empty.2 ?_, Set.compl_empty, Set.countable_univ_iff,
    Set.countable_coe_iff] at hcount
  · exact hcount
  · rintro ⟨v, hv⟩
    exact (hsys.pos v).ne' hv

end TauCeti
