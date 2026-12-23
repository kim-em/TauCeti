/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification.Lp
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-adjoint realizations of real elliptic operators

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density, and $`V` a smooth real vector bundle over $`M` with a smooth Riemannian
metric $`g`. Let $`P : \Gamma(V) \to \Gamma(V)` be a real operator, formally self-adjoint for $`\mu`
and $`g`, whose complexification $`P_{\mathbb{C}}` ({name}`ContMDiffSection.complexifyLinearMap`) is
an elliptic classical pseudodifferential operator of order $`m \ge 0` on the complexified bundle
$`\mathbb{C} \otimes V`. Its realization $`A` in $`L^2(\mathbb{C} \otimes V, \mu)`, for the
Hermitian metric of $`g`, with domain the Sobolev space $`H^m(M; \mathbb{C} \otimes V)`
({forward}`Bundle.ContMDiffRiemannianMetric.complexifiedRealization`, the realization
{name}`TauCeti.sectionChartSobolevRealization` of $`P_{\mathbb{C}}` for these Hermitian fibres) is
self-adjoint ({forward}`Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_complexifiedRealization`) and
agrees with $`P_{\mathbb{C}}` on smooth sections
({forward}`Bundle.ContMDiffRiemannianMetric.complexifiedRealization_toLp`), so with $`P` on real
ones ({forward}`Bundle.ContMDiffRiemannianMetric.complexifiedRealization_oneTmulLp_toLp`).

This file shows that *every self-adjoint operator $`T` on the real space $`L^2(V, \mu)` that agrees
with $`P` on smooth sections is the restriction of $`A` to real sections*: for real
$`u, w \in L^2(V)`,

$`(u, w) \in \operatorname{graph}(T) \leftrightarrow (1 \otimes u, 1 \otimes w) \in \operatorname{graph}(A)`

({forward}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`), where $`u \mapsto 1 \otimes u`
is the inclusion of real sections into complex ones
({name}`Bundle.ContMDiffRiemannianMetric.oneTmulLp`). So the domain of $`T` consists of the $`u`
with $`1 \otimes u \in H^m(M; \mathbb{C} \otimes V)`
({forward}`TauCeti.mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization`,
{forward}`Bundle.ContMDiffRiemannianMetric.mem_domain_complexifiedRealization_iff`), where $`T`
takes the values of $`A` ({forward}`TauCeti.oneTmulLp_apply_eq_complexifiedRealization`).
Self-adjoint operators defined by other means, for instance as Laplacians of Hilbert complexes of
weak derivatives, are thereby identified with the pseudodifferential realization and carry its
Sobolev regularity. The operator $`T` may act on the $`L^2` space of a continuous metric $`G`
presented differently from $`g`, for instance the Gram metric of forms; the statements transport
along $`G = g` ({name}`TauCeti.WithFiberMetric.lpSectionCongr`).

The identification passes to the objects of Hodge theory built from $`T` and $`A`. The kernel of
$`T` is the real part of that of $`A`
({forward}`TauCeti.oneTmulLp_mem_ker_complexifiedRealization_iff`). The orthogonal projection onto
$`\ker A` sends $`1 \otimes u` to $`1 \otimes \Pi u`, where $`\Pi` is the orthogonal projection onto
$`\ker T` ({forward}`TauCeti.starProjection_ker_complexifiedRealization_oneTmulLp`). For $`m > 0`
the realization has compact resolvent
({forward}`Bundle.ContMDiffRiemannianMetric.hasCompactResolvent_complexifiedRealization`), so it has
a Green operator $`G_A` ({name}`LinearPMap.greenOperator`), and $`G_A` sends $`1 \otimes f` to
$`1 \otimes w`, where $`w` is the solution of $`T w = f - \Pi f` orthogonal to $`\ker T`
({forward}`TauCeti.greenOperator_complexifiedRealization_oneTmulLp`). Real sections orthogonal to
$`\ker T` become orthogonal to $`\ker A`
({forward}`TauCeti.oneTmulLp_mem_orthogonal_ker_complexifiedRealization`): such a section is a limit
of sections $`T v`, whose images $`A (1 \otimes v)` lie in the range of the self-adjoint $`A`, and
$`(\ker A)^{\perp}` is closed.

The argument is uniqueness of self-adjoint extensions of an elliptic operator. It follows the
comparison of the rough Laplacian with its pseudodifferential realization
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.H2")}`CovariantDerivative.SobolevH1.mem_graph_roughLaplacian_iff_mem_graph_sectionChartSobolevRealization`,
in the namespace {name}`CovariantDerivative`, in
{module -checked}`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.H2`):

* if $`(u, w)` lies on the graph of $`T`, then $`1 \otimes u` is a weak solution of
  $`P_{\mathbb{C}} (1 \otimes u) = 1 \otimes w`: testing against $`1 \otimes s` this is the symmetry
  of $`T` with the graph point $`(s, P s)`, and testing against $`i \otimes s` it follows by complex
  linearity, since every complex smooth section is $`1 \otimes s + i \otimes s'`. Elliptic
  regularity for weak $`L^2` solutions
  ({name}`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq`)
  puts $`1 \otimes u` in $`H^m(M; \mathbb{C} \otimes V)`, and the symmetry of $`A` gives
  $`A (1 \otimes u) = 1 \otimes w`;
* conversely, if $`(1 \otimes u, 1 \otimes w)` lies on the graph of $`A`, then for every $`z` in the
  domain of $`T` the first step puts $`(1 \otimes z, 1 \otimes T z)` on the graph of the symmetric
  operator $`A`, so $`\langle w, z \rangle = \langle u, T z \rangle`, and $`(u, w)` lies on the
  graph of the self-adjoint $`T`.

## Main definitions

* {forward}`Bundle.ContMDiffRiemannianMetric.complexifiedRealization`: the realization of
  $`P_{\mathbb{C}}` in $`L^2(\mathbb{C} \otimes V, \mu)` with domain
  $`H^m(M; \mathbb{C} \otimes V)`, for the Hermitian metric of $`g`.

## Main results

* {forward}`Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_complexifiedRealization`: the realization
  of $`P_{\mathbb{C}}` is self-adjoint.
* {forward}`Bundle.ContMDiffRiemannianMetric.hasCompactResolvent_complexifiedRealization`: for
  $`m > 0` it has compact resolvent.
* {forward}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`: $`T` is the restriction to
  real sections of the realization of $`P_{\mathbb{C}}`.
* {forward}`TauCeti.mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization`: the domain of $`T`
  is the real part of $`H^m(M; \mathbb{C} \otimes V)`.
* {forward}`TauCeti.oneTmulLp_apply_eq_complexifiedRealization`: on its domain $`T` takes the values
  of the realization.
* {forward}`TauCeti.oneTmulLp_mem_ker_complexifiedRealization_iff`,
  {forward}`TauCeti.starProjection_ker_complexifiedRealization_oneTmulLp`,
  {forward}`TauCeti.greenOperator_complexifiedRealization_oneTmulLp`: the kernel of $`T` is the real
  part of that of the realization, the orthogonal projection onto the kernel of the realization
  sends $`1 \otimes u` to $`1 \otimes \Pi u`, and its Green operator sends $`1 \otimes f` to
  $`1 \otimes w` when $`T w = f - \Pi f` with $`w \bot \ker T`.

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in $`L^2`).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct InnerProductSpace Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ F V)
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x))
  [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ (Complexification F))
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {m : ℝ} (hm : 0 ≤ m)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- Statements here install the Hermitian fibres of `g` on `ℂ ⊗ V` and the real structure they
-- induce with `letI`, as `Bundle.ContMDiffRiemannianMetric.complexifiedRealization` does; these
-- local tactics install the same instances at the start of a proof, the second one together with
-- the smooth structure of `ℂ ⊗ V` for that real structure.
local macro "hermitian_fibres " g:term:max F:term:max V:term:max : tactic => `(tactic| (
    let := fun x ↦ ($g).complexificationNormedAddCommGroup x
    let := fun x ↦ ($g).complexificationInnerProductSpace x
    let := ($g).continuousFiberNorm_complexification
    let : NormedSpace ℝ (Complexification $F) := NormedSpace.complexToReal
    let := fun x ↦ (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] $V x)).toModule
    have : VectorBundle ℝ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) :=
      instVectorBundleRealComplexification $F $V))

local macro "smooth_hermitian_fibres " g:term:max F:term:max V:term:max I:term:max : tactic =>
  `(tactic| (
    hermitian_fibres $g $F $V
    have : ContMDiffVectorBundle ∞ (Complexification $F) (fun x ↦ ℂ ⊗[ℝ] $V x) $I :=
      instContMDiffVectorBundleComplexification))

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] in
/-- *Weak equations from the graph of {lean}`T`.* If {lean}`T` is self-adjoint on $`L^2(V, \mu)` and
agrees with {lean}`P` on smooth sections, then for $`(u, w)` on its graph, $`1 \otimes u` is a weak
solution of $`P_{\mathbb{C}} (1 \otimes u) = 1 \otimes w`:
$`\langle 1 \otimes u, P_{\mathbb{C}} s \rangle = \langle 1 \otimes w, s \rangle` for every smooth
section {lean}`s` of $`\mathbb{C} \otimes V`. -/
private theorem inner_oneTmulLp_toLp_complexifyLinearMap_eq
    {T : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s,
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s)) ∈ T.graph)
    {u w : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    (huw : (u, w) ∈ T.graph) (s : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    ⟪g.oneTmulLp μ 2 u, ContMDiffSection.toLp 2 μ (complexifyLinearMap P s)⟫_ℂ =
      ⟪g.oneTmulLp μ 2 w, ContMDiffSection.toLp 2 μ s⟫_ℂ := by
  hermitian_fibres g F V
  -- Against real test sections `1 ⊗ a` this is the symmetry of `T` with the graph point
  -- `(a, P a)`.
  have hreal (a : Cₛ^∞⟮I₀; F, V⟯) :
      ⟪g.oneTmulLp μ 2 u, ContMDiffSection.toLp 2 μ (oneTmulLinearMap I₀ F ∞ V (P a))⟫_ℂ =
        ⟪g.oneTmulLp μ 2 w, ContMDiffSection.toLp 2 μ (oneTmulLinearMap I₀ F ∞ V a)⟫_ℂ := by
    rw [← g.oneTmulLp_toLp, ← g.oneTmulLp_toLp, g.inner_oneTmulLp, g.inner_oneTmulLp]
    have ha := LinearPMap.mem_domain_of_mem_graph (hTP a)
    have h := (IsSelfAdjoint.mem_graph_iff_forall_inner_eq hT).1 huw ⟨_, ha⟩
    rw [← (LinearPMap.image_iff ha).2 (hTP a)] at h
    exact congrArg _ h.symm
  -- Every complex test section is `1 ⊗ a + i (1 ⊗ a')`.
  rw [← oneTmulLinearMap_realPartLinearMap_add_ITmulLinearMap_imaginaryPartLinearMap s]
  simp only [map_add, complexifyLinearMap_oneTmulLinearMap, ← I_smul_oneTmulLinearMap, map_smul,
    inner_add_right, inner_smul_right, hreal]

/-- *The graph of {lean}`T` lies in the graph of the realization.* If $`(u, w)` lies on the graph of
{lean}`T`, then $`1 \otimes u` lies in $`H^m(M; \mathbb{C} \otimes V)` and the realization of
$`P_{\mathbb{C}}` sends it to $`1 \otimes w`. -/
private theorem mem_graph_sectionChartSobolevRealization_of_mem_graph
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s,
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s)) ∈ T.graph)
    {u w : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    (huw : (u, w) ∈ T.graph) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    (g.oneTmulLp μ 2 u, g.oneTmulLp μ 2 w) ∈
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (complexifyLinearMap P) hm).graph := by
  smooth_hermitian_fibres g F V I₀
  -- The real part of the Hermitian metric of `ℂ ⊗ V` is the smooth complexified metric.
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  -- Formal self-adjointness of `P` is the Hermitian symmetry of `P_ℂ`.
  have hPPℂ := LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPP
  -- `1 ⊗ u` is a weak solution of `P_ℂ (1 ⊗ u) = 1 ⊗ w`, so it lies in `H^m(M; ℂ ⊗ V)`.
  have hweak := inner_oneTmulLp_toLp_complexifyLinearMap_eq g hT hTP huw
  obtain ⟨x, hx⟩ := hPe.exists_sectionChartSobolevToLpSection_eq_of_forall_inner_eq hμ he ψ t ρ
    hρ b hψ hρψ hm hE hP hPPℂ hweak
  have hdom := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ (complexifyLinearMap P) hm).2 ⟨x, hx⟩
  refine (LinearPMap.mem_graph_iff _).2 ⟨⟨_, hdom⟩, rfl, ext_inner_right ℂ fun v ↦ ?_⟩
  -- Both sides have the same inner products with the classes of smooth sections, which are dense.
  refine (ContMDiffSection.denseRange_toLp (I := I₀) 2 μ ENNReal.ofNat_ne_top).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun s ↦ ?_
  have hsymm := isFormalAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
    b hψ hρψ hm hP hP hPPℂ ⟨_, hdom⟩
    ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      _ hm s⟩
  rw [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ _ hm hP s]
    at hsymm
  exact hsymm.trans (hweak s)

/-- *Symmetry against the domain of {lean}`T`.* If $`1 \otimes u` lies in
$`H^m(M; \mathbb{C} \otimes V)`, then for every {lean}`z` in the domain of {lean}`T`,
$`\langle u, T z \rangle = \langle A (1 \otimes u), 1 \otimes z \rangle`, where $`A` is the
realization of $`P_{\mathbb{C}}`: $`(1 \otimes z, 1 \otimes T z)` lies on the graph of the symmetric
operator $`A`. -/
private theorem inner_apply_eq_inner_sectionChartSobolevRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s,
      WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s)) ∈ T.graph)
    {u : LpSection ℝ F (WithFiberMetric g.toContinuousRiemannianMetric) 2 μ} :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    ∀ (hu : g.oneTmulLp μ 2 u ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ
      hρ b hψ hρψ (complexifyLinearMap P) hm).domain) (z : T.domain),
      ((⟪u, T z⟫_ℝ : ℝ) : ℂ) = ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
        b hψ hρψ (complexifyLinearMap P) hm ⟨_, hu⟩, g.oneTmulLp μ 2 z⟫_ℂ := by
  smooth_hermitian_fibres g F V I₀
  -- Formal self-adjointness of `P` is the Hermitian symmetry of `P_ℂ`.
  have hPPℂ := LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPP
  intro hu z
  have hz := mem_graph_sectionChartSobolevRealization_of_mem_graph hμ g he ψ t ρ hρ b hψ hρψ hm hP
    hPe hPP hT hTP (T.mem_graph z)
  have hzd := LinearPMap.mem_domain_of_mem_graph hz
  rw [← g.inner_oneTmulLp, (LinearPMap.image_iff hzd).2 hz]
  exact (isFormalAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
    hρψ hm hP hP hPPℂ ⟨_, hu⟩ ⟨_, hzd⟩).symm

variable (P) in
/-- *The realization of the complexification of a real operator.* For a real operator
$`P : \Gamma(V) \to \Gamma(V)` on a real bundle {lean}`V` with a smooth Riemannian metric {lean}`g`,
the realization {name}`TauCeti.sectionChartSobolevRealization` of its complexification
$`P_{\mathbb{C}}` in the complex space $`L^2(\mathbb{C} \otimes V, \mu)` of the complexified bundle
with the Hermitian metric of {lean}`g`
({name}`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`), with domain the
Sobolev space $`H^m(M; \mathbb{C} \otimes V)` of the given chart and frame data. The definition
installs these Hermitian fibres, and the real structure of $`\mathbb{C} \otimes V` that they induce,
for the realization; its value is the realization
({forward}`Bundle.ContMDiffRiemannianMetric.complexifiedRealization_eq`). -/
def _root_.Bundle.ContMDiffRiemannianMetric.complexifiedRealization :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ →ₗ.[ℂ]
      LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ :=
  letI := fun x ↦ g.complexificationNormedAddCommGroup x
  letI := fun x ↦ g.complexificationInnerProductSpace x
  letI := g.continuousFiberNorm_complexification
  letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
  letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
    (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
  haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
    instVectorBundleRealComplexification F V
  haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
    instContMDiffVectorBundleComplexification
  sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (complexifyLinearMap P) hm

variable (P) in
/-- The realization of the complexification of {lean}`P` is the realization of $`P_{\mathbb{C}}` for
the Hermitian fibres of {lean}`g`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.complexifiedRealization_eq :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm =
      sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (complexifyLinearMap P) hm :=
  (rfl)

variable (P) in
/-- *The domain of the realization of the complexification is $`H^m(M; \mathbb{C} \otimes V)`.* -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.mem_domain_complexifiedRealization_iff :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    ∀ {f : LpSection ℂ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) 2 μ},
      f ∈ (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain ↔
        ∃ x : sectionChartSobolevSpace he ψ t ρ hρ b m,
          sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hm x = f := by
  smooth_hermitian_fibres g F V I₀
  intro f
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    (complexifyLinearMap P) hm

variable (P) in
/-- *Smooth sections lie in the domain of the realization of the complexification.* -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.toLp_mem_domain_complexifiedRealization
    (s : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    ContMDiffSection.toLp 2 μ s ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain := by
  smooth_hermitian_fibres g F V I₀
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ
    hρψ _ hm s

/-- *On smooth sections the realization of the complexification is $`P_{\mathbb{C}}`.* It sends the
class of a smooth section {lean}`s` of $`\mathbb{C} \otimes V` to the class of $`P_{\mathbb{C}} s`.
-/
theorem _root_.Bundle.ContMDiffRiemannianMetric.complexifiedRealization_toLp
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮I₀; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    ∀ hs : ContMDiffSection.toLp 2 μ s ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain,
      g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hs⟩ =
        ContMDiffSection.toLp 2 μ (complexifyLinearMap P s) := by
  smooth_hermitian_fibres g F V I₀
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact fun _ ↦ sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    _ hm hP s

/-- *On real smooth sections the realization of the complexification is {lean}`P`.* It sends
$`1 \otimes s`, for the class of a smooth section {lean}`s` of {lean}`V`, to $`1 \otimes P s`. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.complexifiedRealization_oneTmulLp_toLp
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮I₀; F, V⟯) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    letI : NormedSpace ℝ (Complexification F) := NormedSpace.complexToReal
    letI (x : M) : Module ℝ (ℂ ⊗[ℝ] V x) :=
      (NormedSpace.complexToReal : NormedSpace ℝ (ℂ ⊗[ℝ] V x)).toModule
    haveI : VectorBundle ℝ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) :=
      instVectorBundleRealComplexification F V
    haveI : ContMDiffVectorBundle ∞ (Complexification F) (fun x ↦ ℂ ⊗[ℝ] V x) I₀ :=
      instContMDiffVectorBundleComplexification
    ∀ hs : g.oneTmulLp μ 2 (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric s) ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain,
      g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hs⟩ =
        g.oneTmulLp μ 2 (WithFiberMetric.toLp μ 2 g.toContinuousRiemannianMetric (P s)) := by
  smooth_hermitian_fibres g F V I₀
  rw [g.oneTmulLp_toLp, g.oneTmulLp_toLp, ← complexifyLinearMap_oneTmulLinearMap]
  exact g.complexifiedRealization_toLp hμ he ψ t ρ hρ b hψ hρψ hm hP _

/-- *The realization of the complexification is self-adjoint.* If {lean}`P` is formally self-adjoint
for {lean}`μ` and {lean}`g` and its complexification $`P_{\mathbb{C}}` is an elliptic classical
pseudodifferential operator of order $`m \ge 0`, the realization of $`P_{\mathbb{C}}` in
$`L^2(\mathbb{C} \otimes V, \mu)` with domain $`H^m(M; \mathbb{C} \otimes V)` is self-adjoint. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.isSelfAdjoint_complexifiedRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    IsSelfAdjoint (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm) := by
  smooth_hermitian_fibres g F V I₀
  -- The real part of the Hermitian metric of `ℂ ⊗ V` is the smooth complexified metric.
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact hPe.isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hm hE hP
    (LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPP)

/-- *The realization of the complexification has compact resolvent.* If {lean}`P` is formally
self-adjoint for {lean}`μ` and {lean}`g` and its complexification $`P_{\mathbb{C}}` is an elliptic
classical pseudodifferential operator of order $`m > 0`, the realization of $`P_{\mathbb{C}}` in
$`L^2(\mathbb{C} \otimes V, \mu)` with domain $`H^m(M; \mathbb{C} \otimes V)` has compact resolvent,
so it has a Green operator ({name}`LinearPMap.greenOperator`). -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.hasCompactResolvent_complexifiedRealization
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P)) (hm₀ : 0 < m)
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).HasCompactResolvent := by
  smooth_hermitian_fibres g F V I₀
  have hE := g.isContMDiffRiemannianBundle_rclikeToReal_complexification
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  exact hPe.hasCompactResolvent_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hE hP hm₀
    (LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 hPP)

/-- *A self-adjoint operator agreeing with a real elliptic operator on smooth sections is its
realization.* On a compact manifold modelled on $`\mathbb{R}^n`, with a finite measure {lean}`μ`
with a smooth positive density, let {lean}`V` be a real bundle with a smooth Riemannian metric
{lean}`g`, and $`P : \Gamma(V) \to \Gamma(V)` a real operator, formally self-adjoint for {lean}`μ`
and {lean}`g`, whose complexification $`P_{\mathbb{C}}` is an elliptic classical pseudodifferential
operator of order $`m \ge 0`. Let {lean}`T` be a self-adjoint operator on the real space
$`L^2(V, \mu)` with $`(s, P s)` on its graph for every smooth section $`s`. Then $`(u, w)` lies on
the graph of {lean}`T` exactly when $`(1 \otimes u, 1 \otimes w)` lies on the graph of the
realization of $`P_{\mathbb{C}}` in $`L^2(\mathbb{C} \otimes V, \mu)` with domain
$`H^m(M; \mathbb{C} \otimes V)`. The space $`L^2(V, \mu)` may be taken for any continuous metric
{lean}`G` equal to {lean}`g`. -/
theorem mem_graph_iff_mem_graph_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u w : LpSection ℝ F (WithFiberMetric G) 2 μ} :
    (u, w) ∈ T.graph ↔ (g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u),
      g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG w)) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).graph := by
  subst hG
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq]
  smooth_hermitian_fibres g F V I₀
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  refine ⟨mem_graph_sectionChartSobolevRealization_of_mem_graph hμ g he ψ t ρ hρ b hψ hρψ hm hP
    hPe hPP hT hTP, fun h ↦ (IsSelfAdjoint.mem_graph_iff_forall_inner_eq hT).2 fun z ↦ ?_⟩
  -- Test against `z` in the domain of `T`: `⟪u, T z⟫ = ⟪A (1 ⊗ u), 1 ⊗ z⟫ = ⟪w, z⟫`.
  have hz := inner_apply_eq_inner_sectionChartSobolevRealization hμ g he ψ t ρ hρ b hψ hρψ hm hP
    hPe hPP hT hTP (LinearPMap.mem_domain_of_mem_graph h) z
  rw [← (LinearPMap.image_iff _).2 h, g.inner_oneTmulLp] at hz
  exact_mod_cast hz.symm

/-- *The domain of {lean}`T` is the real part of $`H^m(M; \mathbb{C} \otimes V)`.* Under the
hypotheses of {name}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, a real section
$`u \in L^2(V, \mu)` lies in the domain of {lean}`T` exactly when $`1 \otimes u` lies in
$`H^m(M; \mathbb{C} \otimes V)`. -/
theorem mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u : LpSection ℝ F (WithFiberMetric G) 2 μ} :
    u ∈ T.domain ↔ g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain := by
  subst hG
  simp only [WithFiberMetric.lpSectionCongr_refl, LinearIsometryEquiv.coe_refl, id_eq]
  smooth_hermitian_fibres g F V I₀
  rw [g.complexifiedRealization_eq hμ he ψ t ρ hρ b hψ hρψ P hm]
  refine ⟨fun hu ↦ LinearPMap.mem_domain_of_mem_graph
    (mem_graph_sectionChartSobolevRealization_of_mem_graph hμ g he ψ t ρ hρ b hψ hρψ hm hP hPe hPP
      hT hTP (T.mem_graph ⟨u, hu⟩)), fun hu ↦ ?_⟩
  -- `u` lies in the domain of `T† = T`: `z ↦ ⟪u, T z⟫ = ⟪A (1 ⊗ u), 1 ⊗ z⟫` is bounded, `A` being
  -- the symmetric realization of `P_ℂ`.
  rw [← LinearPMap.isSelfAdjoint_def.1 hT, LinearPMap.mem_adjoint_domain_iff]
  refine AddMonoidHomClass.continuous_of_bound _
    ‖sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (complexifyLinearMap P) hm ⟨_, hu⟩‖ fun z ↦ ?_
  rw [LinearMap.comp_apply, LinearPMap.toFun_eq_coe, innerₛₗ_apply_apply, ← Complex.norm_real,
    inner_apply_eq_inner_sectionChartSobolevRealization hμ g he ψ t ρ hρ b hψ hρψ hm hP hPe hPP hT
      hTP hu z]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [LinearIsometry.norm_map, Submodule.norm_coe]

/-- *On its domain, {lean}`T` takes the values of the realization.* Under the hypotheses of
{name}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, for {lean}`u` in the domain
of {lean}`T`, $`1 \otimes T u` is the realization of $`P_{\mathbb{C}}` at $`1 \otimes u`. -/
theorem oneTmulLp_apply_eq_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    (u : T.domain) :
    ∀ hu : g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain,
      g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG (T u)) =
        g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, hu⟩ :=
  fun hu ↦ (LinearPMap.image_iff hu).2 ((mem_graph_iff_mem_graph_complexifiedRealization hμ g he ψ
    t ρ hρ b hψ hρψ hm hG hP hPe hPP hT hTP).1 (T.mem_graph u))

/-! ### Kernel, kernel projection and Green operator

The identification of $`T` with the realization $`A` of $`P_{\mathbb{C}}` on real sections passes to
the objects of Hodge theory built from them: the kernels, the orthogonal projections onto the
kernels, and the Green operators. Apart from the kernel statement, these are the abstract transfer
lemmas {name}`IsSelfAdjoint.map_mem_orthogonal_ker_of_intertwines`,
{name}`IsSelfAdjoint.starProjection_ker_map_eq_of_intertwines` and
{name}`LinearPMap.greenOperator_map_of_intertwines` applied to $`1 \otimes \cdot`, which intertwines
$`T` with $`A` ({forward}`TauCeti.oneTmulLp_intertwines_complexifiedRealization`). -/

/-- *$`1 \otimes \cdot` intertwines {lean}`T` with the realization.* Under the hypotheses of
{name}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, the real-linear isometry
$`1 \otimes \cdot` (after transport along $`G = g`) sends the domain of {lean}`T` into that of the
realization $`A` of $`P_{\mathbb{C}}`, with $`A (1 \otimes v) = 1 \otimes T v`. This is the
hypothesis of the abstract transfer lemmas
{name}`IsSelfAdjoint.map_mem_orthogonal_ker_of_intertwines`,
{name}`IsSelfAdjoint.starProjection_ker_map_eq_of_intertwines` and
{name}`LinearPMap.greenOperator_map_of_intertwines`. -/
theorem oneTmulLp_intertwines_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    (v : T.domain) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∃ h : (g.oneTmulLp μ 2).comp (WithFiberMetric.lpSectionCongr μ 2 hG).toLinearIsometry v ∈
        (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).domain,
      g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm ⟨_, h⟩ =
        (g.oneTmulLp μ 2).comp (WithFiberMetric.lpSectionCongr μ 2 hG).toLinearIsometry (T v) :=
  ⟨_, (oneTmulLp_apply_eq_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT hTP
    v ((mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG
      hP hPe hPP hT hTP).1 v.property)).symm⟩

/-- *The kernel of {lean}`T` is the real part of the kernel of the realization.* Under the
hypotheses of {name}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, a real section
$`u \in L^2(V, \mu)` lies in the kernel of {lean}`T` exactly when $`1 \otimes u` lies in the kernel
of the realization of $`P_{\mathbb{C}}`. -/
theorem oneTmulLp_mem_ker_complexifiedRealization_iff
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u : LpSection ℝ F (WithFiberMetric G) 2 μ} :
    g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker ↔ u ∈ T.ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph, LinearPMap.mem_ker_iff_mem_graph,
    mem_graph_iff_mem_graph_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT
      hTP, map_zero, map_zero]

/-- *Real sections orthogonal to the kernel.* Under the hypotheses of
{name}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, for a real section
$`u \in L^2(V, \mu)` orthogonal to the kernel of {lean}`T`, $`1 \otimes u` is orthogonal to the
kernel of the realization of $`P_{\mathbb{C}}`. -/
theorem oneTmulLp_mem_orthogonal_ker_complexifiedRealization
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u : LpSection ℝ F (WithFiberMetric G) 2 μ} (hu : u ∈ T.kerᗮ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u) ∈
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).kerᗮ := by
  hermitian_fibres g F V
  exact hT.map_mem_orthogonal_ker_of_intertwines
    (g.isSelfAdjoint_complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ hm hP hPe hPP).isFormalAdjoint
    (map_continuous _)
    (oneTmulLp_intertwines_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT
      hTP) hu

/-- *Kernel projections of real sections are computed on real sections.* Under the hypotheses of
{name}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, if a real section
$`u \in L^2(V, \mu)` splits as $`u = v + (u - v)` with {lean}`v` in the kernel of {lean}`T` and
$`u - v` orthogonal to it, then the orthogonal projection onto the kernel of the realization of
$`P_{\mathbb{C}}` sends $`1 \otimes u` to $`1 \otimes v`. -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_of_mem
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {u v : LpSection ℝ F (WithFiberMetric G) 2 μ} (hv : v ∈ T.ker) (huv : u - v ∈ T.kerᗮ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∀ [(g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker.HasOrthogonalProjection],
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker.starProjection
          (g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u)) =
        g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG v) := by
  hermitian_fibres g F V
  intro _
  exact hT.starProjection_ker_map_eq_of_intertwines
    (g.isSelfAdjoint_complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ hm hP hPe hPP).isFormalAdjoint
    (oneTmulLp_intertwines_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT
      hTP) hv huv

/-- *The kernel projection of a real section is real.* Under the hypotheses of
{name}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, the orthogonal projection onto the
kernel of the realization of $`P_{\mathbb{C}}` sends $`1 \otimes u`, for a real section
$`u \in L^2(V, \mu)`, to $`1 \otimes \Pi u`, where $`\Pi` is the orthogonal projection onto the
kernel of {lean}`T`. -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    [T.ker.HasOrthogonalProjection] (u : LpSection ℝ F (WithFiberMetric G) 2 μ) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∀ [(g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker.HasOrthogonalProjection],
      (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).ker.starProjection
          (g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG u)) =
        g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG (T.ker.starProjection u)) :=
  starProjection_ker_complexifiedRealization_oneTmulLp_of_mem hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe
    hPP hT hTP (T.ker.starProjection_apply_mem u) (T.ker.sub_starProjection_mem_orthogonal u)

/-- *The Green operator of the realization on a real solution.* Under the hypotheses of
{name}`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`, if a real section {lean}`w` in the
domain of {lean}`T`, orthogonal to its kernel, solves {lean}`T w = f` up to an element of the kernel
of {lean}`T`, then the Green operator of the realization of $`P_{\mathbb{C}}`
({name}`LinearPMap.greenOperator`) sends $`1 \otimes f` to $`1 \otimes w`. Since {lean}`T w` is
orthogonal to the kernel of the self-adjoint {lean}`T`, the condition on {lean}`w` says that
$`T w = f - \Pi f`, where $`\Pi` is the orthogonal projection onto the kernel of {lean}`T`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp
    {G : ContinuousRiemannianMetric F V} (hG : G = g.toContinuousRiemannianMetric)
    (hP : complexifyLinearMap P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m (complexifyLinearMap P))
    (hPP : ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).toLinearMap ∘ₗ P ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        g.toContinuousRiemannianMetric).symm.toLinearMap) μ)
    {T : LpSection ℝ F (WithFiberMetric G) 2 μ →ₗ.[ℝ]
      LpSection ℝ F (WithFiberMetric G) 2 μ}
    (hT : IsSelfAdjoint T)
    (hTP : ∀ s, (WithFiberMetric.toLp μ 2 G s,
      WithFiberMetric.toLp μ 2 G (P s)) ∈ T.graph)
    {f : LpSection ℝ F (WithFiberMetric G) 2 μ} (w : T.domain)
    (hw : (w : LpSection ℝ F (WithFiberMetric G) 2 μ) ∈ T.kerᗮ) (hf : f - T w ∈ T.ker) :
    letI := fun x ↦ g.complexificationNormedAddCommGroup x
    letI := fun x ↦ g.complexificationInnerProductSpace x
    letI := g.continuousFiberNorm_complexification
    ∀ (hA : IsSelfAdjoint (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm))
      (hc : (g.complexifiedRealization hμ he ψ t ρ hρ b hψ hρψ P hm).HasCompactResolvent),
      LinearPMap.greenOperator _ hA hc
          (g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG f)) =
        g.oneTmulLp μ 2 (WithFiberMetric.lpSectionCongr μ 2 hG w) := by
  hermitian_fibres g F V
  intro hA hc
  exact LinearPMap.greenOperator_map_of_intertwines hA hc hT
    (oneTmulLp_intertwines_complexifiedRealization hμ g he ψ t ρ hρ b hψ hρψ hm hG hP hPe hPP hT
      hTP) w hw hf

end TauCeti
