/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Existence
public import TauCeti.Geometry.Manifold.DifferentialOperator.Restrict.Section
public import TauCeti.Topology.VectorBundle.Riemannian.Pullback
import TauCeti.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Measure.Subtype
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal adjoints of restricted differential operators between sections

Let $`V` and $`W` be smooth real vector bundles with fibre inner products over a finite-dimensional
Hausdorff smooth manifold $`M`, let $`\mu` be a measure on $`M`, and let $`U \subseteq M` be an open
subset, carrying the restricted measure $`\mu` comapped along {name}`Subtype.val`. The restrictions
$`V|_U` and $`W|_U` carry the fibre inner products of $`V` and $`W`. If the differential operator
$`Q : \Gamma(W) \to \Gamma(V)` is a formal adjoint of the differential operator
$`P : \Gamma(V) \to \Gamma(W)` with respect to $`\mu`, that is

$`\int \langle P s, t\rangle \, d\mu = \int \langle s, Q t\rangle \, d\mu`

whenever $`s` or $`t` has compact support ({name}`LinearMap.IsFormalAdjoint`), then the restriction
$`Q|_U` is a formal adjoint of $`P|_U` with respect to the restricted measure
({forward}`LinearMap.IsFormalAdjoint.restrictSectionDifferentialOperators`). So formal adjunction
commutes with restriction to open subsets, as formal transposition of operators on functions does
({name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Restrict")}`LinearMap.IsFormalTranspose.restrictDifferentialOperators`),
and the formal adjoint of a global operator can be computed on chart domains, in local frames.

For a section $`s` of $`V|_U` with compact support, its extension by zero $`S` is a smooth section
of $`V` with compact support ({name}`ContMDiffSection.extendByZero`). Choose a smooth cutoff
$`\sigma`, equal to $`1` near the support of $`s` and with compact support in $`U`; the extension by
zero $`T` of $`\sigma t` agrees with $`t` near the support of $`s`. Differential operators are
local, so $`P|_U s = P S` on $`U`, and $`Q|_U t = Q T` near the support of $`s`. The two integrals
over $`U` are therefore the integrals over $`M` of $`\langle P S, T\rangle` and
$`\langle S, Q T\rangle`, which agree by integration by parts on $`M`. The case where $`t` has
compact support follows by symmetry.

Formal adjoints are unique when the fibre inner products of $`V` vary continuously and $`\mu` is
locally finite and positive on open sets of a σ-compact manifold
({name}`LinearMap.IsFormalAdjoint.unique`). The restrictions inherit these properties: $`V|_U` is a
continuous Riemannian bundle ({name}`Bundle.Pullback.instIsContinuousRiemannianBundle`), $`\mu`
comapped along {name}`Subtype.val` is locally finite and positive on open sets of $`U`, and $`U` is
again σ-compact. So the formal adjoint of $`P|_U`, as an operator ({name}`LinearMap.formalAdjoint`),
is $`Q|_U`
({forward}`LinearMap.IsFormalAdjoint.formalAdjoint_restrictSectionDifferentialOperators`). In
particular, with respect to the Riemannian volume $`dV`, for which every differential operator
between smooth Riemannian vector bundles of finite rank has a formal adjoint, $`(P|_U)^* = (P^*)|_U`
for the measure $`dV` comapped along {name}`Subtype.val` on $`U`
({forward}`LinearMap.formalAdjoint_riemannianVolume_restrictSectionDifferentialOperators`).

## Main results

* {forward}`LinearMap.IsFormalAdjoint.restrictSectionDifferentialOperators`: the restriction of a
  formal adjoint is a formal adjoint of the restriction.
* {forward}`LinearMap.IsFormalAdjoint.formalAdjoint_restrictSectionDifferentialOperators`: the
  formal adjoint of the restriction is the restriction of a formal adjoint.
* {forward}`LinearMap.formalAdjoint_riemannianVolume_restrictSectionDifferentialOperators`: with
  respect to the Riemannian volume, $`(P|_U)^* = (P^*)|_U`.

## References

* R. O. Wells, _Differential Analysis on Complex Manifolds_, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (differential operators between vector bundles and their adjoints).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §19 (locality of linear differential operators).
-/

public section

noncomputable section

open MeasureTheory Bundle Filter Set TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace LinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} {U : Opens M} {m k : ℕ}

/-- The integration by parts identity for the restrictions to {lean}`U`, when {lean}`s` has compact
support. -/
private theorem integral_inner_restrict_eq_of_isCompact
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m}
    {Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ k}
    (h : (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).IsFormalAdjoint Q μ)
    {s : Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯}
    {t : Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯}
    (hs : IsCompact s.tsupport) :
    ∫ x, ⟪(U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯) s x, t x⟫
        ∂μ.comap Subtype.val =
      ∫ x, ⟪s x, (U.restrictSectionDifferentialOperators k Q :
        Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯) t x⟫
        ∂μ.comap Subtype.val := by
  set P₀ := (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯)
  set Q₀ := (Q : Cₛ^∞⟮I; F', W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
  set PU := (U.restrictSectionDifferentialOperators m P :
    Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯)
  set QU := (U.restrictSectionDifferentialOperators k Q :
    Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯)
  -- `S` is the extension of `s` by zero, and `T` a global section agreeing with `t` near the
  -- support of `s` and supported in `U`.
  set S : Cₛ^∞⟮I; F, V⟯ :=
    ContMDiffSection.extendByZero ⟨s, ContMDiffSection.mem_compactlySupported.2 hs⟩
  obtain ⟨T, -, hTU, hTt⟩ :=
    ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset_of_opens t hs
  have hS (x : U) : S x = s x := ContMDiffSection.extendByZero_apply_of_mem _ x
  have hT (x : U) (hx : x ∈ s.tsupport) := eventually_nhdsSet_iff_forall.1 hTt x hx
  have hSc : IsCompact S.tsupport := ContMDiffSection.mem_compactlySupported.1
    (ContMDiffSection.extendByZero_mem_compactlySupported _)
  -- `P|_U s = P S` on `U`, and `Q|_U t = Q T` near the support of `s`, since `P` and `Q` are local.
  have hP (x : U) : PU s x = P₀ S x :=
    Opens.restrictSectionDifferentialOperators_apply_of_eventuallyEq P (.of_forall hS)
  have hQ (x : U) (hx : x ∈ s.tsupport) : QU t x = Q₀ T x :=
    Opens.restrictSectionDifferentialOperators_apply_of_eventuallyEq Q (hT x hx)
  -- `P|_U s` vanishes off the support of `s`, since `P|_U` is local.
  have hPs (x : U) (hx : x ∉ s.tsupport) : PU s x = 0 :=
    (PU s).eq_zero_of_notMem_tsupport fun h ↦ hx <|
      tsupport_differentialOperators_section_apply_subset
        (U.restrictSectionDifferentialOperators m P).property s h
  have hU := U.isOpen.measurableSet
  -- Both integrands vanish off `U`, so the integrals over `U` are integrals over `M`.
  calc ∫ x, ⟪PU s x, t x⟫ ∂μ.comap Subtype.val
      = ∫ x : U, ⟪P₀ S x, T x⟫ ∂μ.comap Subtype.val := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ s.tsupport
        · exact congrArg₂ (fun a b ↦ ⟪a, b⟫) (hP x) (hT x hx).self_of_nhds.symm
        · dsimp only
          rw [← hP x, hPs x hx]
          -- The zero of the fibre of `W|_U` over `x` is the zero of the fibre of `W`.
          exact (inner_zero_left _).trans (inner_zero_left _).symm
    _ = ∫ x, ⟪P₀ S x, T x⟫ ∂μ :=
        (integral_eq_subtype_comap_of_ae_eq_zero (f := fun x ↦ ⟪P₀ S x, T x⟫) hU
          (ae_restrict_of_forall_mem hU.compl fun x hx ↦ by
            simp [T.eq_zero_of_notMem_tsupport fun h ↦ hx (hTU h)])).symm
    _ = ∫ x, ⟪S x, Q₀ T x⟫ ∂μ := h.integral_inner_eq (.inl hSc)
    _ = ∫ x : U, ⟪S x, Q₀ T x⟫ ∂μ.comap Subtype.val :=
        integral_eq_subtype_comap_of_ae_eq_zero (f := fun x ↦ ⟪S x, Q₀ T x⟫) hU
          (ae_restrict_of_forall_mem hU.compl fun x hx ↦ by
            simp [S, ContMDiffSection.extendByZero_apply_of_notMem _ hx])
    _ = ∫ x, ⟪s x, QU t x⟫ ∂μ.comap Subtype.val := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ s.tsupport
        · exact congrArg₂ (fun a b ↦ ⟪a, b⟫) (hS x) (hQ x hx).symm
        · dsimp only
          rw [hS x, s.eq_zero_of_notMem_tsupport hx]
          -- The zero of the fibre of `V|_U` over `x` is the zero of the fibre of `V`.
          exact (inner_zero_left _).trans (inner_zero_left _).symm

/-- *Formal adjoints commute with restriction to open subsets.* If the differential operator
$`Q : \Gamma(W) \to \Gamma(V)` is a formal adjoint of the differential operator
$`P : \Gamma(V) \to \Gamma(W)` with respect to {lean}`μ`, then on an open subset {lean}`U` the
restriction $`Q|_U` is a formal adjoint of $`P|_U` with respect to the restricted measure
{lean}`μ.comap Subtype.val`, for the fibre inner products of {lean}`V` and {lean}`W`. -/
theorem IsFormalAdjoint.restrictSectionDifferentialOperators
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m}
    {Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ k}
    (h : (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).IsFormalAdjoint Q μ) (U : Opens M) :
    (U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯).IsFormalAdjoint
      (U.restrictSectionDifferentialOperators k Q) (μ.comap Subtype.val) := by
  rw [isFormalAdjoint_iff]
  rintro s t (hs | ht)
  · exact integral_inner_restrict_eq_of_isCompact h hs
  · simpa only [real_inner_comm] using (integral_inner_restrict_eq_of_isCompact h.symm ht).symm

/-- *The formal adjoint of a restriction.* If the differential operator {lean}`Q` is a formal
adjoint of the differential operator {lean}`P` with respect to a locally finite measure {lean}`μ`
that is positive on open sets of a σ-compact manifold, and {lean}`V` is a continuous Riemannian
bundle, then on an open subset {lean}`U` the formal adjoint of $`P|_U` with respect to the
restricted measure {lean}`μ.comap Subtype.val` is $`Q|_U`. -/
theorem IsFormalAdjoint.formalAdjoint_restrictSectionDifferentialOperators [SigmaCompactSpace M]
    [BorelSpace M] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    [IsContinuousRiemannianBundle F V]
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m}
    {Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ k}
    (h : (P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F', W⟯).IsFormalAdjoint Q μ) (U : Opens M) :
    (U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯).formalAdjoint
      (μ.comap Subtype.val) = U.restrictSectionDifferentialOperators k Q := by
  have := Manifold.sigmaCompactSpace_opens I U
  have := Measure.IsOpenPosMeasure.comap μ U.isOpen.isOpenEmbedding_subtypeVal
  exact (h.restrictSectionDifferentialOperators U).formalAdjoint_eq

section RiemannianVolume

variable [I.Boundaryless] [SigmaCompactSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- *Formal adjoints agree with restriction.* With respect to the Riemannian volume $`dV` of a
σ-compact boundaryless manifold and smooth fibre metrics, the formal adjoint of the restriction
$`P|_U` of a differential operator to an open subset {lean}`U`, taken for the restricted measure
$`dV` comapped along {name}`Subtype.val`, is the restriction of the formal adjoint of {lean}`P`. -/
theorem formalAdjoint_riemannianVolume_restrictSectionDifferentialOperators
    [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle I ∞ F' W]
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) (U : Opens M) :
    (U.restrictSectionDifferentialOperators m P :
        Cₛ^∞⟮I; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ V⟯ →ₗ[ℝ]
          Cₛ^∞⟮I; F', (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, M)) *ᵖ W⟯).formalAdjoint
      ((riemannianVolume I M).comap Subtype.val) =
      U.restrictSectionDifferentialOperators m
        ⟨_, formalAdjoint_riemannianVolume_mem_differentialOperators P.property⟩ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := F)
    (V := V)
  exact IsFormalAdjoint.formalAdjoint_restrictSectionDifferentialOperators
    (Q := ⟨_, formalAdjoint_riemannianVolume_mem_differentialOperators P.property⟩)
    (isFormalAdjoint_formalAdjoint_riemannianVolume_of_mem_differentialOperators P.property) U

end RiemannianVolume

end LinearMap
