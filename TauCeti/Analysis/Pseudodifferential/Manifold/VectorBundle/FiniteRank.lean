/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SmoothKernel
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
public import TauCeti.MeasureTheory.Function.LpSection.Dense
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite-rank operators between vector bundles have smooth kernels

Let $`M` be a manifold modelled on $`\mathbb{R}^n` with a measure $`\mu` having a smooth density in
every chart, $`E` a smooth complex vector bundle over $`M` whose fibres carry a smooth Hermitian
metric, and $`F` a smooth complex vector bundle with normed fibres. Finitely many compactly
supported smooth sections $`u_k` of $`E` and $`w_k` of $`F` define the finite-rank operator

$`P(s) = \sum_k \left(\int \langle u_k(y), s(y)\rangle \, d\mu(y)\right) \cdot w_k`

from the smooth sections of $`E` to those of $`F`. It is the integral operator of the kernel

$`K(x, y) = \sum_k w_k(x) \langle u_k(y), \cdot\rangle : E_y \to F_x`,

which is smooth in trivializations and vanishes off the compact set
$`\bigcup_k \operatorname{supp} w_k \times \bigcup_k \operatorname{supp} u_k`. Hence $`P` is an
operator of order $`-\infty`
({forward}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul`),
by the criterion for operators with smooth compactly supported kernels
({name}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral`). For
rank-one operators on functions this is
{name}`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_apply_eq_integral_smul`.

The $`L^2` inner product $`\int \langle u_k, s\rangle \, d\mu` is the one of the Hermitian metric,
so these are the operators $`f \mapsto \sum_k \langle u_k, f\rangle_{L^2} w_k` of elliptic theory,
restricted to smooth sections. They include the orthogonal projections onto spans of finitely many
orthonormal smooth sections, such as the spectral truncations of an elliptic operator, and their
compositions with operators mapping those sections to smooth sections. The metric is assumed smooth
so that $`y \mapsto \langle u_k(y), t_y^{-1} v\rangle` is smooth for every trivialization $`t` of
$`E`, which makes the kernel smooth in $`y`.

## Main results

* {forward}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul`:
  the operator $`s \mapsto \sum_k \left(\int \langle u_k, s\rangle \, d\mu\right) \cdot w_k` has
  order $`-\infty`.
* {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul`:
  on a compact manifold, the operator $`f \mapsto \sum_k \langle u_k, f\rangle_{L^2} w_k` is given
  on smooth sections by an operator of order $`-\infty`.
* {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_starProjection`:
  the orthogonal projection onto a finite-dimensional space of classes of smooth sections is given
  on smooth sections by an operator of order $`-\infty`.
* {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset`:
  for a Hilbert basis $`B` of a Hilbert space $`H`, a bounded operator $`A : L^2(E, \mu) \to H` and
  a finite set $`s` of indices such that the $`A^\dagger(B(i))` and the images $`T(B(i))` under a
  linear map $`T` are classes of smooth sections, $`T \circ \Pi_s \circ A`, with $`\Pi_s` the
  projection {name}`HilbertBasis.projection` of $`B` onto $`s` is given on smooth sections by an
  operator of order $`-\infty`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1 (operators of
  order $`-\infty` and their smooth kernels).
* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9
  (approximation of operators by finite-rank operators built from eigensections).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} {S : Finset ι} {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {w : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

omit [T2Space M] in
/-- For a smooth Hermitian metric on {lean}`E`, the kernel
$`K(x, y) = \sum_k w_k(x) \langle u_k(y), \cdot\rangle` of a finite-rank operator, read in
trivializations {lean}`t` of {lean}`E` and {lean}`t'` of {lean}`F`, is smooth on the product of
their base sets. -/
private theorem contMDiffOn_sum_smulRight_innerSL
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (v : V) :
    ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, W) ∞
      (fun p : M × M ↦ t'.continuousLinearMapAt ℂ p.1
        ((∑ k ∈ S, (innerSL ℂ (u k p.2)).smulRight (w k p.1)) (t.symmL ℂ p.2 v)))
      (t'.baseSet ×ˢ t.baseSet) := by
  have hterm (k : ι) : ContMDiffOn (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n))
      𝓘(ℝ, W) ∞ (fun p : M × M ↦ ⟪u k p.2, t.symmL ℂ p.2 v⟫_ℂ •
        t'.continuousLinearMapAt ℂ p.1 (w k p.1)) (t'.baseSet ×ˢ t.baseSet) := by
    -- Put the real fibre metric `Re ⟪·, ·⟫_ℂ` in scope so that `hE` can be used as an instance.
    let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
    -- The pairing `y ↦ ⟪u k y, t_y⁻¹ v⟫` of `u k` with a frame vector of `t` is smooth on the base
    -- set of `t`, since the frame vector `y ↦ t_y⁻¹ v` is a smooth section there.
    have hu : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, ℂ) ∞
        (fun y ↦ ⟪u k y, t.symmL ℂ y v⟫_ℂ) t.baseSet :=
      ((u k).contMDiff.contMDiffOn.extendRCLike_innerₗ_bundle
        ((t.contMDiffOn_section_symm subset_rfl (contMDiffOn_const (c := v))).congr
          fun y hy ↦ by rw [t.symmL_apply (R := ℂ) hy])).congr fun y _ ↦
        (extendRCLike_innerₗ_eq_inner _ _).symm
    -- The coordinates of `w k` in `t'` are smooth on the base set of `t'`.
    have hw : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, W) ∞
        (fun x ↦ t'.continuousLinearMapAt ℂ x (w k x)) t'.baseSet :=
      ((Trivialization.contMDiffOn_section_iff t' t'.open_baseSet subset_rfl).1
        (w k).contMDiff.contMDiffOn).congr fun x hx ↦ t'.continuousLinearMapAt_apply_of_mem ℂ hx _
    have h₂ : MapsTo Prod.snd (t'.baseSet ×ˢ t.baseSet) t.baseSet := fun _ hp ↦ hp.2
    have h₁ : MapsTo Prod.fst (t'.baseSet ×ˢ t.baseSet) t'.baseSet := fun _ hp ↦ hp.1
    -- Multiplication of a vector by a complex scalar is a real continuous bilinear map.
    exact ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W).contMDiff.comp_contMDiffOn
      (hu.comp contMDiff_snd.contMDiffOn h₂)).clm_apply
      (hw.comp contMDiff_fst.contMDiffOn h₁)
  refine (contMDiffOn_finsetSum (t := S) fun k _ ↦ hterm k).congr fun p _ ↦ ?_
  simp [map_sum, map_smul]

variable [MeasurableSpace M] {μ : Measure M}

section Criterion

variable [OpensMeasurableSpace M] [IsFiniteMeasureOnCompacts μ]

/-- *Finite-rank operators between bundles have order $`-\infty`.* Let {lean}`μ` be a measure on
{lean}`M`, finite on compact sets, with a smooth density $`\rho` in every chart $`e` of the maximal
atlas, and let the Hermitian metric of {lean}`E` be smooth: its real part
$`\operatorname{Re} \langle \cdot, \cdot\rangle_{\mathbb{C}}` is a smooth Riemannian metric. For
finitely many compactly supported smooth sections $`u_k` of {lean}`E` and $`w_k` of {lean}`F`, an
operator {lean}`P` with

$`P(s) = \sum_k \left(\int \langle u_k(y), s(y)\rangle \, d\mu(y)\right) \cdot w_k`

for every smooth section $`s` of {lean}`E` is an operator of order $`-\infty`. Its kernel is
$`K(x, y) = \sum_k w_k(x) \langle u_k(y), \cdot\rangle`, which is smooth and compactly supported. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hu : ∀ k ∈ S, IsCompact (u k).tsupport) (hw : ∀ k ∈ S, IsCompact (w k).tsupport)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : ∀ s, P s = ∑ k ∈ S, (∫ y, ⟪u k y, s y⟫_ℂ ∂μ) • w k) :
    P ∈ sectionSmoothingPseudodifferentialOperators := by
  have hcont : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContinuousRiemannianBundle V E := by
    let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E := hE
    exact IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  refine mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_integral
    (K := fun x y ↦ ∑ k ∈ S, (innerSL ℂ (u k y)).smulRight (w k x)) hμ
    (fun t _ t' _ v ↦ contMDiffOn_sum_smulRight_innerSL hE t t' v) ?_ fun s x φ ↦ ?_
  · -- The kernel vanishes off the product of the supports of the `wₖ` and of the `uₖ`.
    refine ⟨(⋃ k ∈ S, (w k).tsupport) ×ˢ ⋃ k ∈ S, (u k).tsupport,
      (S.isCompact_biUnion hw).prod (S.isCompact_biUnion hu), fun x y hxy ↦ ?_⟩
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases not_and_or.1 (mem_prod.not.1 hxy) with hx | hy
    · simp [(w k).eq_zero_of_notMem_tsupport fun h ↦ hx (mem_biUnion hk h)]
    · simp [(u k).eq_zero_of_notMem_tsupport fun h ↦ hy (mem_biUnion hk h)]
  · -- Both sides are `∑ₖ (∫ ⟪uₖ, s⟫ dμ) φ (wₖ x)`.
    have hint (k : ι) (hk : k ∈ S) : Integrable (fun y ↦ ⟪u k y, s y⟫_ℂ) μ :=
      ContMDiffSection.integrable_inner_complex hcont (.inl (hu k hk))
    have hK (y : M) : φ ((∑ k ∈ S, (innerSL ℂ (u k y)).smulRight (w k x)) (s y)) =
        ∑ k ∈ S, ⟪u k y, s y⟫_ℂ * φ (w k x) := by
      simp [map_sum]
    simp_rw [hK]
    rw [integral_finsetSum S fun k hk ↦ (hint k hk).mul_const _, hP, ContMDiffSection.coe_sum,
      Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_mul_const]
    simp

end Criterion

/-! ### Finite-rank operators on $`L^2` -/

section L2

variable [CompactSpace M] [SecondCountableTopology M] [BorelSpace M] [IsFiniteMeasure μ]
  [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]

variable (S u w) in
/-- *Finite-rank operators on $`L^2` have smooth kernels.* On a compact manifold, let {lean}`μ` be a
finite measure with a smooth density $`\rho` in every chart $`e` of the maximal atlas, and let the
Hermitian metric of {lean}`E` be smooth. For finitely many smooth sections $`u_k` of {lean}`E` and
$`w_k` of {lean}`F`, the operator $`f \mapsto \sum_k \langle u_k, f\rangle_{L^2} w_k` is given on
smooth sections by an operator $`Q` of order $`-\infty`:
$`[Q(s)] = \sum_k \langle [u_k], [s]\rangle [w_k]`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ s,
        ContMDiffSection.toLp 2 μ (Q s) = ∑ k ∈ S,
          ⟪ContMDiffSection.toLp 2 μ (u k), ContMDiffSection.toLp 2 μ s⟫_ℂ •
            ContMDiffSection.toLp 2 μ (w k) := by
  -- The finite-rank operator `s ↦ ∑_{k ∈ S} ⟪uₖ, s⟫_{L²} wₖ` on smooth sections.
  let Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ :=
    ∑ k ∈ S, ((innerₛₗ ℂ (ContMDiffSection.toLp 2 μ (u k))).comp
      (ContMDiffSection.toLp 2 μ)).smulRight (w k)
  have hQ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      Q s = ∑ k ∈ S, (∫ y, ⟪u k y, s y⟫_ℂ ∂μ) • w k := by
    simp [Q, ContMDiffSection.inner_toLp]
  refine ⟨Q, mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul
    hμ hE (fun k _ ↦ (u k).isClosed_tsupport.isCompact)
    (fun k _ ↦ (w k).isClosed_tsupport.isCompact) hQ, fun s ↦ ?_⟩
  simp [Q]

/-- *Projections onto smooth sections have smooth kernels.* On a compact manifold, let {lean}`μ` be
a finite measure with a smooth positive density and let the Hermitian metric of {lean}`E` be smooth.
If a finite-dimensional subspace {lean}`K` of $`L^2(E, \mu)` consists of classes of smooth sections,
the orthogonal projection onto {lean}`K` is given on smooth sections by an operator $`Q` of order
$`-\infty`: $`[Q s] = \Pi_K [s]`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_starProjection
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (K : Submodule ℂ (LpSection ℂ V E 2 μ)) [FiniteDimensional ℂ K]
    (hK : ∀ f ∈ K, ∃ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ContMDiffSection.toLp 2 μ u = f) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ s,
        ContMDiffSection.toLp 2 μ (Q s) = K.starProjection (ContMDiffSection.toLp 2 μ s) := by
  -- An orthonormal basis of `K` consisting of the classes of smooth sections `u k`.
  let B := stdOrthonormalBasis ℂ K
  choose u hu using fun k ↦ hK _ (B k).property
  obtain ⟨Q, hQ, hQs⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul Finset.univ u u
      (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he) hE
  exact ⟨Q, hQ, fun s ↦ by simp [hQs, B.starProjection_eq_sum_rankOne, hu]⟩

/-- *Finite-rank truncations by smooth sections have order $`-\infty`.* On a compact manifold, let
{lean}`μ` be a finite measure with a smooth density $`\rho` in every chart $`e` of the maximal
atlas, let the Hermitian metric of {lean}`E` be smooth, let {lean}`B` be a Hilbert basis of a
Hilbert space {lean}`H`, and let $`A : L^2(E, \mu) \to H` be a bounded operator. For a finite set
{lean}`s` of indices such that every $`A^\dagger(B(i))`, $`i \in s`, is the class of a smooth
section $`u_i`, and a linear map $`T : H \to L^2(F, \mu)` sending every such $`B(i)` to the class of
a smooth section $`w_i`, the operator $`T \circ \Pi_s \circ A`, where
$`\Pi_s = \operatorname{projection}_B(s)`, is given on smooth sections by an operator $`Q` of order
$`-\infty`: $`[Q \sigma] = T (\Pi_s (A [\sigma]))`. For $`H = L^2(E, \mu)` and $`A = 1` this is the
truncation $`T \circ \Pi_s` by a Hilbert basis of $`L^2(E, \mu)` itself. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    [CompleteSpace (LpSection ℂ V E 2 μ)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : HilbertBasis ι ℂ H) (s : Finset ι) (A : LpSection ℂ V E 2 μ →L[ℂ] H)
    (hu : ∀ i ∈ s, ContMDiffSection.toLp 2 μ (u i) = A.adjoint (B i))
    (T : H →ₗ[ℂ] LpSection ℂ W F 2 μ)
    (hw : ∀ i ∈ s, T (B i) = ContMDiffSection.toLp 2 μ (w i)) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 μ (Q σ) = T (B.projection s (A (ContMDiffSection.toLp 2 μ σ))) := by
  obtain ⟨Q, hQ, hQσ⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul s u w hμ hE
  refine ⟨Q, hQ, fun σ ↦ ?_⟩
  rw [hQσ, B.projection_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  -- The coordinate of `A [σ]` along `B i` is that of `[σ]` along `A† (B i) = [uᵢ]`.
  rw [map_smul, hw i hi, hu i hi, ContinuousLinearMap.adjoint_inner_left]

end L2

end TauCeti
