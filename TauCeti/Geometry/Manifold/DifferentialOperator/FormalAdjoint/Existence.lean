/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocallyFiniteSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Existence of formal adjoints

Let $`V` and $`W` be smooth real vector bundles of finite rank with smooth fibre metrics over a
boundaryless manifold $`M`, and let $`\mu` be a measure on $`M`. A formal adjoint of a linear
operator $`P : \Gamma(V) \to \Gamma(W)` is an operator $`Q : \Gamma(W) \to \Gamma(V)` with
$`\int \langle P(s), t\rangle \, d\mu = \int \langle s, Q(t)\rangle \, d\mu` whenever $`s` or $`t`
has compact support ({name}`LinearMap.IsFormalAdjoint`). This file proves that every differential
operator of order at most $`m`, in Grothendieck's sense ({name}`TauCeti.differentialOperators`), has
a formal adjoint of order at most $`m`, as soon as differentiation along smooth vector fields has
formal transposes of order at most one with respect to $`\mu`
({forward}`LinearMap.exists_isFormalAdjoint_of_forall_vectorFieldDerivation`). The divergence
theorem supplies these transposes for the Riemannian volume, so with respect to it every
differential operator between such bundles has a formal adjoint, again a differential operator of
the same order
({forward}`LinearMap.isFormalAdjoint_formalAdjoint_riemannianVolume_of_mem_differentialOperators`,
{forward}`LinearMap.formalAdjoint_riemannianVolume_mem_differentialOperators`). The hypothesis on
$`\mu` also holds for weighted densities $`e^{\varphi} \, dV`
({name}`LinearMap.isFormalTranspose_vectorFieldDerivation_withDensity_exp`).

Since these formal adjoints exist and are unique, for every such $`\mu` the formal adjoint
$`P \mapsto P^*` is an additive involution on differential operators that reverses composition
({forward}`LinearMap.formalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation`,
{forward}`LinearMap.formalAdjoint_add_of_forall_vectorFieldDerivation`,
{forward}`LinearMap.formalAdjoint_comp_of_forall_vectorFieldDerivation`). For $`dV` this is
{forward}`LinearMap.formalAdjoint_formalAdjoint_riemannianVolume`,
{forward}`LinearMap.formalAdjoint_riemannianVolume_add`,
{forward}`LinearMap.formalAdjoint_riemannianVolume_sub` and $`(R \circ P)^* = P^* \circ R^*`
({forward}`LinearMap.formalAdjoint_riemannianVolume_comp`).

## The argument

Formal adjoints glue ({forward}`LinearMap.exists_isFormalAdjoint_of_forall_exists_nhds`), exactly as
formal transposes of operators on functions do
({name}`LinearMap.exists_isFormalTranspose_of_forall_exists_nhds`, whose proof the gluing step
follows): if near every point $`x` an operator $`Q_x` of order at most $`m` is a formal adjoint of
$`P` for test sections supported near $`x`, then for a smooth partition of unity $`\rho_i`
subordinate to these neighbourhoods, with compact supports, $`t \mapsto \sum_i Q_i(\rho_i t)` (a
locally finite sum) is a formal adjoint of $`P` of order at most $`m`.

The local adjoints reduce to operators on functions. Near $`x`, orthonormal local frames of $`V` and
$`W`, cut off by a bump function, give global smooth sections $`e_a` of $`V` and $`f_b` of $`W`
which form orthonormal bases of the fibres over a neighbourhood $`N` of $`x`
({name}`TauCeti.exists_nhds_orthonormal_sections`). For $`t` supported in $`N`, since $`P` is local,

$`\langle P(s), t\rangle = \sum_{a, b} D_{a b}(\langle s, e_a\rangle) \cdot \langle t, f_b\rangle`,
$`D_{a b}(g) = \langle P(g \cdot e_a), f_b\rangle`,

and each $`D_{a b}`, built from the pairing {name}`ContMDiffSection.innerSection`, is a differential
operator of order at most $`m` on $`C^{\infty}(M)`. It has a formal transpose $`D'_{a b}`
({name}`LinearMap.exists_isFormalTranspose_of_forall_vectorFieldDerivation`), and
$`t \mapsto \sum_{a, b} D'_{a b}(\langle t, f_b\rangle) \cdot e_a` is a formal adjoint of $`P` for
test sections supported in $`N`.

## References

* R. O. Wells, _Differential Analysis on Complex Manifolds_, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (the adjoint of a differential operator between vector bundles).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (distributions and differential operators on manifolds).
-/

public section

noncomputable section

open Bundle MeasureTheory Filter Set TauCeti
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]

/-! ### Gluing local formal adjoints -/

section Glue

section Partition

variable {ι : Type*} (ρ : SmoothPartitionOfUnity ι I M univ)
  (Q : ι → Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯) (hQ : ∀ i t, (Q i t).tsupport ⊆ t.tsupport)

include hQ in
/-- The pieces $`Q_i(\rho_i \cdot t)` of a glued operator are supported in the supports of the
functions of the partition of unity, so they form a locally finite family. -/
private theorem locallyFinite_glue (t : Cₛ^∞⟮I; F', W⟯) :
    LocallyFinite fun i ↦ {y : M | Q i (ρ i • t) y ≠ 0} :=
  ρ.locallyFinite.closure.subset fun i _ hy ↦
    ((hQ i _).trans ((ContMDiffSection.tsupport_smul_function_subset _ t).trans
      inter_subset_left)) (ContMDiffSection.mem_tsupport_of_ne_zero _ hy)

/-- The operator $`t \mapsto \sum_i Q_i(\rho_i \cdot t)` (a locally finite sum) glued from the
operators $`Q_i` along a smooth partition of unity {lean}`ρ`. -/
private def glue : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
  ContMDiffSection.locallyFiniteSum (fun i ↦ Q i ∘ₗ ContMDiffSection.smulLinearMap (ρ i))
    (locallyFinite_glue ρ Q hQ)

private theorem glue_apply (t : Cₛ^∞⟮I; F', W⟯) (y : M) :
    glue ρ Q hQ t y = ∑ᶠ i, Q i (ρ i • t) y :=
  ContMDiffSection.locallyFiniteSum_apply _ _

/-- Gluing operators of order at most {lean}`m` gives an operator of order at most {lean}`m`: if
$`t` lies in $`I_x^{m + 1} \Gamma(W)`, so does each $`\rho i \cdot t`, and every piece vanishes at
$`x`. -/
private theorem glue_mem_differentialOperators [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I] {m : ℕ}
    (hQm : ∀ i, Q i ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ m) :
    glue ρ Q hQ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ m := by
  refine mem_differentialOperators_section_iff_forall_apply_eq_zero.2 fun x t ht ↦ ?_
  rw [glue_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun i ↦
    mem_differentialOperators_section_iff_forall_apply_eq_zero.1 (hQm i) x _
      (Submodule.smul_mem _ _ ht)

variable [MeasurableSpace M] {μ : Measure M}

/-- The glued operator is a formal adjoint of {lean}`P` as soon as each $`Q_i` is one for test
sections supported in the compact support of $`\rho i`. -/
private theorem isFormalAdjoint_glue [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]
    [IsContinuousRiemannianBundle F V] [IsContinuousRiemannianBundle F' W]
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} (hP : ∀ s, (P s).tsupport ⊆ s.tsupport)
    (hρ : ∀ i, HasCompactSupport (ρ i))
    (hPQ : ∀ i s (t : Cₛ^∞⟮I; F', W⟯), t.tsupport ⊆ tsupport (ρ i) →
      ∫ y, ⟪P s y, t y⟫ ∂μ = ∫ y, ⟪s y, Q i t y⟫ ∂μ) :
    P.IsFormalAdjoint (glue ρ Q hQ) μ := by
  refine isFormalAdjoint_iff.2 fun s t hst ↦ ?_
  -- Only the finitely many pieces whose support meets the compact support `K` of `s` or of `t`
  -- contribute to either integral.
  obtain ⟨K, hK, hstK⟩ : ∃ K, IsCompact K ∧ (s.tsupport ⊆ K ∨ t.tsupport ⊆ K) :=
    hst.elim (fun hs ↦ ⟨_, hs, .inl subset_rfl⟩) fun ht ↦ ⟨_, ht, .inr subset_rfl⟩
  set S := (ρ.locallyFinite.closure.finite_nonempty_inter_compact hK).toFinset
  have hS {i : ι} {y : M} (hρy : y ∈ tsupport (ρ i)) (hs : y ∈ s.tsupport)
      (ht : y ∈ t.tsupport) : i ∈ S := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨y, hρy, hstK.elim (· hs) (· ht)⟩
  have hρt (i : ι) : (ρ i • t).tsupport ⊆ tsupport (ρ i) ∩ t.tsupport :=
    ContMDiffSection.tsupport_smul_function_subset _ t
  have hcs (i : ι) : IsCompact (ρ i • t).tsupport :=
    (hρ i).of_isClosed_subset (ContMDiffSection.isClosed_tsupport _)
      ((hρt i).trans inter_subset_left)
  have hleft (y : M) : ⟪P s y, t y⟫ = ∑ i ∈ S, ⟪P s y, (ρ i • t) y⟫ := by
    by_cases hPs : P s y = 0
    · simp [hPs]
    have hy := hP s (ContMDiffSection.mem_tsupport_of_ne_zero _ hPs)
    have h1 : t y = ∑ i ∈ S, (ρ i • t) y := by
      have h : t y = ∑ᶠ i, (ρ i • t) y := by
        simp_rw [ContMDiffSection.smul_apply]
        rw [← finsum_smul, ρ.sum_eq_one (mem_univ y), one_smul]
      rw [h]
      refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
      rw [Function.mem_support, ContMDiffSection.smul_apply] at hi
      exact hS (subset_tsupport _ (left_ne_zero_of_smul hi)) hy
        (ContMDiffSection.mem_tsupport_of_ne_zero _ (right_ne_zero_of_smul hi))
    rw [h1, inner_sum]
  have hright (y : M) : ⟪s y, glue ρ Q hQ t y⟫ = ∑ i ∈ S, ⟪s y, Q i (ρ i • t) y⟫ := by
    by_cases hs : s y = 0
    · simp [hs]
    rw [glue_apply, finsum_eq_sum_of_support_subset (s := S) _ fun i hi ↦ ?_, inner_sum]
    have hy := (hQ i _).trans (hρt i) (ContMDiffSection.mem_tsupport_of_ne_zero _ hi)
    exact hS hy.1 (ContMDiffSection.mem_tsupport_of_ne_zero _ hs) hy.2
  simp_rw [hleft, hright]
  rw [integral_finsetSum _ fun i _ ↦ integrable_inner_apply_left hP (.inr (hcs i)),
    integral_finsetSum _ fun i _ ↦ integrable_inner_apply_right (hQ i) (.inr (hcs i))]
  exact Finset.sum_congr rfl fun i _ ↦ hPQ i s _ ((hρt i).trans inter_subset_left)

end Partition

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [MeasurableSpace M]
  {μ : Measure M}

/-- *Formal adjoints glue.* Let $`P : \Gamma(V) \to \Gamma(W)` be an operator between smooth
sections of bundles with continuous fibre metrics which does not enlarge supports, with {lean}`V` of
finite rank. If near every point {lean}`P` has a formal adjoint of order at most {lean}`m` for
compactly supported test sections supported in a neighbourhood of that point, then {lean}`P` has a
formal adjoint of order at most {lean}`m` on all of {lean}`M`. It is glued from the local adjoints
along a smooth partition of unity. -/
theorem exists_isFormalAdjoint_of_forall_exists_nhds [SigmaCompactSpace M]
    [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℝ F]
    [ContMDiffVectorBundle ∞ F V I] [IsContinuousRiemannianBundle F V]
    [IsContinuousRiemannianBundle F' W] {m : ℕ}
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} (hP : ∀ s, (P s).tsupport ⊆ s.tsupport)
    (h : ∀ x, ∃ U ∈ 𝓝 x,
      ∃ Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ m,
        ∀ s (t : Cₛ^∞⟮I; F', W⟯), IsCompact t.tsupport → t.tsupport ⊆ U →
          ∫ y, ⟪P s y, t y⟫ ∂μ = ∫ y, ⟪s y, Q t y⟫ ∂μ) :
    ∃ Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ m,
      P.IsFormalAdjoint Q μ := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose U hU Q hQm hPQ using h
  -- Shrink each neighbourhood to a compact one, and take a partition of unity subordinate to
  -- their interiors, so that every function of the partition has compact support.
  choose K hKx hKU hK using fun x ↦ local_compact_nhds (hU x)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun x ↦ interior (K x)) (fun _ ↦ isOpen_interior)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hKx x)⟩)
  have hρK (x : M) : tsupport (ρ x) ⊆ K x := (hρ x).trans interior_subset
  have hQs (x : M) (t : Cₛ^∞⟮I; F', W⟯) : (Q x t).tsupport ⊆ t.tsupport :=
    tsupport_differentialOperators_section_apply_subset (hQm x) t
  refine ⟨glue ρ Q hQs, glue_mem_differentialOperators ρ Q hQs hQm,
    isFormalAdjoint_glue ρ Q hQs hP (fun x ↦ (hK x).of_isClosed_subset (isClosed_tsupport _)
      (hρK x)) fun x s t ht ↦ hPQ x s t ?_ ((ht.trans (hρK x)).trans (hKU x))⟩
  exact (hK x).of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) (ht.trans (hρK x))

end Glue

/-! ### Formal adjoints in orthonormal frames -/

section Frame

/-- Multiplication of smooth functions by a fixed section, $`g \mapsto g \cdot \sigma`, an operator
of order zero from functions to sections. -/
private def smulSection (σ : Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ :=
  (LinearMap.toSpanSingleton C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ σ).restrictScalars ℝ

private theorem smulSection_apply (σ : Cₛ^∞⟮I; F, V⟯) (g : C^∞⟮I, M; ℝ⟯) (y : M) :
    smulSection σ g y = g y • σ y := by
  simp [smulSection]

private theorem smulSection_mem_differentialOperators_zero (σ : Cₛ^∞⟮I; F, V⟯) :
    smulSection σ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ 0 :=
  LinearMap.restrictScalars_mem_differentialOperators_zero _

/-- The scalar coefficient operators $`g \mapsto \langle P(g \cdot \sigma), \tau\rangle` of an
operator {lean}`P` of order at most {lean}`m` have order at most {lean}`m`. -/
private theorem innerSection_comp_comp_smulSection_mem [IsContMDiffRiemannianBundle I ∞ F' W]
    {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (σ : Cₛ^∞⟮I; F, V⟯) (τ : Cₛ^∞⟮I; F', W⟯) :
    τ.innerSection.restrictScalars ℝ ∘ₗ P ∘ₗ smulSection σ ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m := by
  simpa using comp_mem_differentialOperators
    τ.innerSection.restrictScalars_mem_differentialOperators_zero
    (comp_mem_differentialOperators hP (smulSection_mem_differentialOperators_zero σ))

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

variable [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle I ∞ F' W]
  {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {m : ℕ} {N : Set M}
  {e : Fin (Module.finrank ℝ F) → Cₛ^∞⟮I; F, V⟯} {f : Fin (Module.finrank ℝ F') → Cₛ^∞⟮I; F', W⟯}

/-- Let the sections $`e_a` of {lean}`V` and $`f_b` of {lean}`W` form orthonormal bases of the
fibres over an open set {lean}`N`. For a section {lean}`t` supported in {lean}`N`, the pointwise
pairing $`\langle P(s), t\rangle` is
$`\sum_{a, b} D_{a b}(\langle s, e_a\rangle) \cdot \langle t, f_b\rangle` for the scalar operators
$`D_{a b}(g) = \langle P(g \cdot e_a), f_b\rangle`: near a point of {lean}`N`,
$`s = \sum_a \langle s, e_a\rangle \cdot e_a`, and {lean}`P` is local. -/
private theorem inner_apply_eq_sum
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (hN : IsOpen N) (he : ∀ y ∈ N, Orthonormal ℝ (e · y) ∧ ⊤ ≤ Submodule.span ℝ (Set.range (e · y)))
    (hf : ∀ y ∈ N, Orthonormal ℝ (f · y) ∧ ⊤ ≤ Submodule.span ℝ (Set.range (f · y)))
    (s : Cₛ^∞⟮I; F, V⟯) {t : Cₛ^∞⟮I; F', W⟯} (htN : t.tsupport ⊆ N) (y : M) :
    ⟪P s y, t y⟫ = ∑ a, ∑ b,
      ((f b).innerSection.restrictScalars ℝ ∘ₗ P ∘ₗ smulSection (e a)) ((e a).innerSection s) y *
        (f b).innerSection t y := by
  by_cases hy : y ∈ N
  swap
  · have hty : t y = 0 := t.eq_zero_of_notMem_tsupport fun h ↦ hy (htN h)
    simp [hty]
  have hs : ∀ᶠ z in 𝓝 y, (s - ∑ a, smulSection (e a) ((e a).innerSection s)) z = 0 := by
    filter_upwards [hN.mem_nhds hy] with z hz
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero, ContMDiffSection.coe_sum,
      Finset.sum_apply]
    conv_lhs => rw [← (OrthonormalBasis.mk (he z hz).1 (he z hz).2).sum_repr' (s z)]
    simp [smulSection_apply, real_inner_comm]
  have hPs : P s y = ∑ a, P (smulSection (e a) ((e a).innerSection s)) y := by
    have h0 := differentialOperators_section_apply_eq_zero_of_eventuallyEq hP hs
    rwa [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero, map_sum,
      ContMDiffSection.coe_sum, Finset.sum_apply] at h0
  rw [← (OrthonormalBasis.mk (hf y hy).1 (hf y hy).2).sum_inner_mul_inner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_mul, OrthonormalBasis.coe_mk, hPs, sum_inner]
  simp [real_inner_comm]

variable [MeasurableSpace M] {μ : Measure M}

/-- *The local formal adjoint.* Let the sections $`e_a` of {lean}`V` and $`f_b` of {lean}`W` form
orthonormal bases of the fibres over an open set {lean}`N`, and let $`D'_{a b}` be formal transposes
of the scalar operators $`D_{a b}(g) = \langle P(g \cdot e_a), f_b\rangle`. Then
$`t \mapsto \sum_{a, b} D'_{a b}(\langle t, f_b\rangle) \cdot e_a` is a formal adjoint of {lean}`P`
for compactly supported test sections supported in {lean}`N`. -/
private theorem integral_inner_eq_sum [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (hN : IsOpen N) (he : ∀ y ∈ N, Orthonormal ℝ (e · y) ∧ ⊤ ≤ Submodule.span ℝ (Set.range (e · y)))
    (hf : ∀ y ∈ N, Orthonormal ℝ (f · y) ∧ ⊤ ≤ Submodule.span ℝ (Set.range (f · y)))
    {D' : Fin (Module.finrank ℝ F) → Fin (Module.finrank ℝ F') →
      C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD'm : ∀ a b, D' a b ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m)
    (hD'T : ∀ a b, IsFormalTranspose
      ((f b).innerSection.restrictScalars ℝ ∘ₗ P ∘ₗ smulSection (e a)) (D' a b) μ)
    (s : Cₛ^∞⟮I; F, V⟯) {t : Cₛ^∞⟮I; F', W⟯} (ht : IsCompact t.tsupport) (htN : t.tsupport ⊆ N) :
    ∫ y, ⟪P s y, t y⟫ ∂μ =
      ∫ y, ⟪s y,
        (∑ a, ∑ b, smulSection (e a) ∘ₗ D' a b ∘ₗ (f b).innerSection.restrictScalars ℝ) t y⟫
        ∂μ := by
  have hh b : HasCompactSupport ((f b).innerSection t) := by
    rw [show ⇑((f b).innerSection t) = fun y ↦ ⟪t y, f b y⟫ from
      funext (ContMDiffSection.innerSection_apply _ _)]
    exact ContMDiffSection.hasCompactSupport_inner (.inl ht)
  have hright (y : M) :
      ⟪s y,
        (∑ a, ∑ b, smulSection (e a) ∘ₗ D' a b ∘ₗ (f b).innerSection.restrictScalars ℝ) t y⟫ =
        ∑ a, ∑ b, (e a).innerSection s y * D' a b ((f b).innerSection t) y := by
    simp only [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply, inner_sum,
      LinearMap.comp_apply, smulSection_apply, inner_smul_right,
      ContMDiffSection.innerSection_apply]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  have hint₁ a b : Integrable (fun y ↦
      ((f b).innerSection.restrictScalars ℝ ∘ₗ P ∘ₗ smulSection (e a)) ((e a).innerSection s) y *
        (f b).innerSection t y) μ :=
    ContMDiffMap.integrable_apply_mul_of_tsupport_subset
      (tsupport_differentialOperators_apply_subset
        (innerSection_comp_comp_smulSection_mem hP (e a) (f b))) (.inr (hh b))
  have hint₂ a b : Integrable
      (fun y ↦ (e a).innerSection s y * D' a b ((f b).innerSection t) y) μ :=
    ContMDiffMap.integrable_mul_apply_of_tsupport_subset
      (tsupport_differentialOperators_apply_subset (hD'm a b)) (.inr (hh b))
  rw [integral_congr_ae (.of_forall (inner_apply_eq_sum hP hN he hf s htN)),
    integral_congr_ae (.of_forall hright),
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint₁ a b,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint₂ a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint₁ a b, integral_finsetSum _ fun b _ ↦ hint₂ a b]
  exact Finset.sum_congr rfl fun b _ ↦ (hD'T a b).integral_mul_eq (.inr (hh b))

/-- *The local step.* If every differential operator of order at most {lean}`m` on $`C^{\infty}(M)`
has a formal transpose of order at most {lean}`m`, then every differential operator
$`P : \Gamma(V) \to \Gamma(W)` of order at most {lean}`m` between bundles of finite rank has a
formal adjoint of order at most {lean}`m` for test sections supported near any given point. -/
private theorem exists_nhds_integral_inner_eq [OpensMeasurableSpace M]
    [IsFiniteMeasureOnCompacts μ] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
    [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I]
    (hT : ∀ D ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m,
      ∃ D' ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m,
        D.IsFormalTranspose D' μ)
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) (x : M) :
    ∃ U ∈ 𝓝 x,
      ∃ Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ m,
        ∀ s (t : Cₛ^∞⟮I; F', W⟯), IsCompact t.tsupport → t.tsupport ⊆ U →
          ∫ y, ⟪P s y, t y⟫ ∂μ = ∫ y, ⟪s y, Q t y⟫ ∂μ := by
  obtain ⟨N₁, hN₁, hN₁o, e, he⟩ :=
    exists_nhds_orthonormal_sections (I := I) (n := ∞) (F := F) (V := V) x
  obtain ⟨N₂, hN₂, hN₂o, f, hf⟩ :=
    exists_nhds_orthonormal_sections (I := I) (n := ∞) (F := F') (V := W) x
  choose D' hD'm hD'T using fun a b ↦
    hT _ (innerSection_comp_comp_smulSection_mem hP (e a) (f b))
  refine ⟨N₁ ∩ N₂, inter_mem hN₁ hN₂, _, sum_mem fun a _ ↦ sum_mem fun b _ ↦ ?_,
    fun s t ht htN ↦ integral_inner_eq_sum hP (hN₁o.inter hN₂o) (fun y hy ↦ he y hy.1)
      (fun y hy ↦ hf y hy.2) hD'm hD'T s ht htN⟩
  simpa using comp_mem_differentialOperators (smulSection_mem_differentialOperators_zero _)
    (comp_mem_differentialOperators (hD'm a b)
      (f b).innerSection.restrictScalars_mem_differentialOperators_zero)

end Frame

/-! ### Existence -/

section Existence

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] [FiniteDimensional ℝ F']
  [ContMDiffVectorBundle ∞ F' W I] [IsContMDiffRiemannianBundle I ∞ F' W]
  {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {m : ℕ}

/-- *Existence of formal adjoints.* Let {lean}`V` and {lean}`W` be smooth vector bundles of finite
rank with smooth fibre metrics over a boundaryless manifold, and let {lean}`μ` be a measure for
which differentiation along every smooth vector field has a formal transpose of order at most one.
Then every differential operator $`P : \Gamma(V) \to \Gamma(W)` of order at most {lean}`m` has a
formal adjoint of order at most {lean}`m` with respect to {lean}`μ`. -/
theorem exists_isFormalAdjoint_of_forall_vectorFieldDerivation [BoundarylessManifold I M]
    [SigmaCompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ]
    (hX : ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ∃ D' ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ 1,
        (vectorFieldDerivation X : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯).IsFormalTranspose D' μ)
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    ∃ Q ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ m,
      P.IsFormalAdjoint Q μ :=
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F')
    (V := W)
  exists_isFormalAdjoint_of_forall_exists_nhds
    (tsupport_differentialOperators_section_apply_subset hP) (exists_nhds_integral_inner_eq
      (fun _ hD ↦ exists_isFormalTranspose_of_forall_vectorFieldDerivation hX hD) hP)

/-! ### The algebra of formal adjoints -/

section Algebra

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasureOnCompacts μ] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  (hX : ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    ∃ D' ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ 1,
      (vectorFieldDerivation X : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯).IsFormalTranspose D' μ)
  {P₁ P₂ : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {k : ℕ}

include hX

omit [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- If differentiation along every smooth vector field has a formal transpose of order at most one
with respect to {lean}`μ`, then {lean}`LinearMap.formalAdjoint P μ` is a formal adjoint of every
differential operator {lean}`P` between smooth vector bundles of finite rank with smooth fibre
metrics. -/
theorem isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    P.IsFormalAdjoint (P.formalAdjoint μ) μ :=
  let ⟨_, _, h⟩ := exists_isFormalAdjoint_of_forall_vectorFieldDerivation hX hP
  h.isFormalAdjoint_formalAdjoint

/-- If differentiation along every smooth vector field has a formal transpose of order at most one
with respect to {lean}`μ`, then the formal adjoint of a differential operator of order at most
{lean}`m` between smooth vector bundles of finite rank with smooth fibre metrics has order at most
{lean}`m`. -/
theorem formalAdjoint_mem_differentialOperators_of_forall_vectorFieldDerivation
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    P.formalAdjoint μ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ m := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  obtain ⟨Q, hQ, h⟩ := exists_isFormalAdjoint_of_forall_vectorFieldDerivation hX hP
  rwa [h.formalAdjoint_eq]

/-- If differentiation along every smooth vector field has a formal transpose of order at most one
with respect to {lean}`μ`, then taking the formal adjoint of a differential operator twice gives it
back. -/
theorem formalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    (P.formalAdjoint μ).formalAdjoint μ = P := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F')
    (V := W)
  exact (isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation hX
    hP).formalAdjoint_formalAdjoint

/-- If differentiation along every smooth vector field has a formal transpose of order at most one
with respect to {lean}`μ`, then the formal adjoint of a sum of differential operators is the sum of
their formal adjoints. -/
theorem formalAdjoint_add_of_forall_vectorFieldDerivation
    (hP₁ : P₁ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (hP₂ : P₂ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ k) :
    (P₁ + P₂).formalAdjoint μ = P₁.formalAdjoint μ + P₂.formalAdjoint μ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F')
    (V := W)
  exact ((isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation hX hP₁).add
    (isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation hX hP₂)
    (tsupport_differentialOperators_section_apply_subset hP₁)
    (tsupport_differentialOperators_section_apply_subset hP₂)
    (tsupport_differentialOperators_section_apply_subset
      (formalAdjoint_mem_differentialOperators_of_forall_vectorFieldDerivation hX hP₁))
    (tsupport_differentialOperators_section_apply_subset
      (formalAdjoint_mem_differentialOperators_of_forall_vectorFieldDerivation hX
        hP₂))).formalAdjoint_eq

/-- If differentiation along every smooth vector field has a formal transpose of order at most one
with respect to {lean}`μ`, then the formal adjoint of a difference of differential operators is the
difference of their formal adjoints. -/
theorem formalAdjoint_sub_of_forall_vectorFieldDerivation
    (hP₁ : P₁ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (hP₂ : P₂ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ k) :
    (P₁ - P₂).formalAdjoint μ = P₁.formalAdjoint μ - P₂.formalAdjoint μ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F')
    (V := W)
  exact ((isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation hX hP₁).sub
    (isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation hX hP₂)
    (tsupport_differentialOperators_section_apply_subset hP₁)
    (tsupport_differentialOperators_section_apply_subset hP₂)
    (tsupport_differentialOperators_section_apply_subset
      (formalAdjoint_mem_differentialOperators_of_forall_vectorFieldDerivation hX hP₁))
    (tsupport_differentialOperators_section_apply_subset
      (formalAdjoint_mem_differentialOperators_of_forall_vectorFieldDerivation hX
        hP₂))).formalAdjoint_eq

/-- *Formal adjunction reverses composition.* If differentiation along every smooth vector field
has a formal transpose of order at most one with respect to {lean}`μ`, then the formal adjoint of a
composition of differential operators between smooth vector bundles of finite rank with smooth
fibre metrics is the composition of their formal adjoints in the reverse order. -/
theorem formalAdjoint_comp_of_forall_vectorFieldDerivation {F'' : Type*}
    [NormedAddCommGroup F''] [NormedSpace ℝ F''] [FiniteDimensional ℝ F''] {U : M → Type*}
    [TopologicalSpace (TotalSpace F'' U)] [∀ x, NormedAddCommGroup (U x)]
    [∀ x, InnerProductSpace ℝ (U x)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
    [ContMDiffVectorBundle ∞ F'' U I] [IsContMDiffRiemannianBundle I ∞ F'' U]
    {R : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F'', U⟯}
    (hR : R ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F'', U⟯ k)
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    (R ∘ₗ P).formalAdjoint μ = P.formalAdjoint μ ∘ₗ R.formalAdjoint μ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  exact ((isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation hX hR).comp
    (isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation hX hP)
    (tsupport_differentialOperators_section_apply_subset hP)
    (tsupport_differentialOperators_section_apply_subset
      (formalAdjoint_mem_differentialOperators_of_forall_vectorFieldDerivation hX
        hR))).formalAdjoint_eq

end Algebra

/-! ### The Riemannian volume -/

section RiemannianVolume

variable [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- *Formal adjoints of differential operators.* With respect to the Riemannian volume, every
differential operator between smooth Riemannian vector bundles of finite rank has a formal
adjoint. -/
theorem isFormalAdjoint_formalAdjoint_riemannianVolume_of_mem_differentialOperators
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    P.IsFormalAdjoint (P.formalAdjoint (riemannianVolume I M)) (riemannianVolume I M) :=
  isFormalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation
    exists_isFormalTranspose_vectorFieldDerivation_riemannianVolume hP

/-- With respect to the Riemannian volume, the formal adjoint of a differential operator of order at
most {lean}`m` between smooth Riemannian vector bundles of finite rank has order at most {lean}`m`.
-/
theorem formalAdjoint_riemannianVolume_mem_differentialOperators
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    P.formalAdjoint (riemannianVolume I M) ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ m :=
  formalAdjoint_mem_differentialOperators_of_forall_vectorFieldDerivation
    exists_isFormalTranspose_vectorFieldDerivation_riemannianVolume hP

/-! #### The algebra of formal adjoints -/

/-- With respect to the Riemannian volume, taking the formal adjoint of a differential operator
twice gives it back. -/
theorem formalAdjoint_formalAdjoint_riemannianVolume
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    (P.formalAdjoint (riemannianVolume I M)).formalAdjoint (riemannianVolume I M) = P :=
  formalAdjoint_formalAdjoint_of_forall_vectorFieldDerivation
    exists_isFormalTranspose_vectorFieldDerivation_riemannianVolume hP

variable {P₁ P₂ : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯} {k : ℕ}

/-- With respect to the Riemannian volume, the formal adjoint of a sum of differential operators
is the sum of their formal adjoints. -/
theorem formalAdjoint_riemannianVolume_add
    (hP₁ : P₁ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (hP₂ : P₂ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ k) :
    (P₁ + P₂).formalAdjoint (riemannianVolume I M) =
      P₁.formalAdjoint (riemannianVolume I M) + P₂.formalAdjoint (riemannianVolume I M) :=
  formalAdjoint_add_of_forall_vectorFieldDerivation
    exists_isFormalTranspose_vectorFieldDerivation_riemannianVolume hP₁ hP₂

/-- With respect to the Riemannian volume, the formal adjoint of a difference of differential
operators is the difference of their formal adjoints. -/
theorem formalAdjoint_riemannianVolume_sub
    (hP₁ : P₁ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m)
    (hP₂ : P₂ ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ k) :
    (P₁ - P₂).formalAdjoint (riemannianVolume I M) =
      P₁.formalAdjoint (riemannianVolume I M) - P₂.formalAdjoint (riemannianVolume I M) :=
  formalAdjoint_sub_of_forall_vectorFieldDerivation
    exists_isFormalTranspose_vectorFieldDerivation_riemannianVolume hP₁ hP₂

/-- *Formal adjunction reverses composition.* With respect to the Riemannian volume, the formal
adjoint of a composition of differential operators between smooth Riemannian vector bundles of
finite rank is the composition of their formal adjoints in the reverse order. -/
theorem formalAdjoint_riemannianVolume_comp {F'' : Type*} [NormedAddCommGroup F'']
    [NormedSpace ℝ F''] [FiniteDimensional ℝ F''] {U : M → Type*}
    [TopologicalSpace (TotalSpace F'' U)] [∀ x, NormedAddCommGroup (U x)]
    [∀ x, InnerProductSpace ℝ (U x)] [FiberBundle F'' U] [VectorBundle ℝ F'' U]
    [ContMDiffVectorBundle ∞ F'' U I] [IsContMDiffRiemannianBundle I ∞ F'' U]
    {R : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F'', U⟯}
    (hR : R ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F'', U⟯ k)
    (hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) :
    (R ∘ₗ P).formalAdjoint (riemannianVolume I M) =
      P.formalAdjoint (riemannianVolume I M) ∘ₗ R.formalAdjoint (riemannianVolume I M) :=
  formalAdjoint_comp_of_forall_vectorFieldDerivation
    exists_isFormalTranspose_vectorFieldDerivation_riemannianVolume hR hP

end RiemannianVolume

end Existence

end LinearMap
