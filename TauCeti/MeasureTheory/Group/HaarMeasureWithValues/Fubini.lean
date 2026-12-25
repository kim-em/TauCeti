/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Integral
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Prod
public import TauCeti.Topology.LocallyConstant.CompactSupport.Prod
import TauCeti.Topology.LocallyConstant.Algebra
import Mathlib.Algebra.Module.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Fubini's theorem for Haar measures with values in a ring

Let $`G` and $`H` be Hausdorff topological groups, $`A` a commutative semiring, $`\mu` and $`\nu`
$`A`-valued Haar measures on $`G` and $`H`, and $`M` an $`A`-module. For a locally constant function
$`f : G \times H \to M` with compact support, each slice $`h \mapsto f (g, h)` lies in
$`C_c^{\infty}(H, M)` ({name}`LocallyConstant.compactlySupported.sliceRight`), and integrating it
against $`\nu` gives a function of $`g` that again lies in $`C_c^{\infty}(G, M)`
({forward}`TauCeti.HaarMeasureWithValues.integralRight`): for an indicator $`1_K \cdot m` it is
$`g \mapsto \nu(K_g) \cdot m`
({forward}`TauCeti.HaarMeasureWithValues.integralRight_compactOpenIndicator`), and the slices $`K_g`
of a compact open set depend locally constantly on $`g`. Integrating in the other variable gives
{forward}`TauCeti.HaarMeasureWithValues.integralLeft`.

*Fubini's theorem* ({forward}`TauCeti.HaarMeasureWithValues.integral_integralRight` and
{forward}`TauCeti.HaarMeasureWithValues.integral_integralLeft`) says that both iterated integrals
are the integral against the product measure {name}`TauCeti.HaarMeasureWithValues.prod` of μ and ν.
Both sides are $`A`-linear in $`f`, so by the uniqueness of the integral it suffices to treat an
indicator $`1_K \cdot m`, where the first iterated integral is the sum over the slices $`T` of $`K`
of $`\mu(\{g \mid K_g = T\}) \cdot \nu(T) \cdot m`, the product volume of $`K` times $`m`. The
second order follows from the first applied to $`\nu` and $`\mu`, since exchanging the factors
carries {name}`TauCeti.HaarMeasureWithValues.prod` of ν and μ to
{name}`TauCeti.HaarMeasureWithValues.prod` of μ and ν when $`A` is commutative
({name}`TauCeti.HaarMeasureWithValues.prod_apply_swap`).

## Main definitions

* {forward}`TauCeti.HaarMeasureWithValues.integralRight` ν:
  $`C_c^{\infty}(G \times H, M) \to C_c^{\infty}(G, M)`,
  $`f \mapsto \left(g \mapsto \int f(g, h) \, d\nu(h)\right)`.
* {forward}`TauCeti.HaarMeasureWithValues.integralLeft` μ:
  $`C_c^{\infty}(G \times H, M) \to C_c^{\infty}(H, M)`,
  $`f \mapsto \left(h \mapsto \int f(g, h) \, d\mu(g)\right)`.

## Main results

* {forward}`TauCeti.HaarMeasureWithValues.integral_integralRight`:
  $`\int \left(\int f(g, h) \, d\nu(h)\right) d\mu(g) = \int f \, d(\mu \times \nu)`.
* {forward}`TauCeti.HaarMeasureWithValues.integral_integralLeft`:
  $`\int \left(\int f(g, h) \, d\mu(g)\right) d\nu(h) = \int f \, d(\mu \times \nu)`.
* {forward}`TauCeti.HaarMeasureWithValues.isLocallyConstant_integral_sliceRight`,
  {forward}`TauCeti.HaarMeasureWithValues.hasCompactSupport_integral_sliceRight`: the partial
  integral $`g \mapsto \int f(g, h) \, d\nu(h)` is locally constant with compact support.
* {forward}`TauCeti.HaarMeasureWithValues.integralRight_compactOpenIndicator`,
  {forward}`TauCeti.HaarMeasureWithValues.integralLeft_compactOpenIndicator`: the partial integrals
  of an indicator $`1_K \cdot m` are $`g \mapsto \nu(K_g) \cdot m` and
  $`h \mapsto \mu(K^h) \cdot m`.

## References

* C. J. Bushnell and G. Henniart, _The Local Langlands Conjecture for GL(2)_, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §3.2, pp. 28–29.
-/

public section

open Set TopologicalSpace LocallyConstant
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

/-! ### Integration in one variable -/

section Partial

variable {A G H M : Type*} [TopologicalSpace G] [T2Space G] [TopologicalSpace H] [T2Space H]
  [CommSemiring A] [AddCommMonoid M] [Module A M]

section Right

variable [Group H] [ContinuousConstSMul H H]

/-- The function $`g \mapsto \int f(g, h) \, d\nu(h)` is a locally constant function with compact
support. -/
private theorem exists_eq_integral_sliceRight (ν : HaarMeasureWithValues A H)
    (f : compactlySupported A (G × H) M) :
    ∃ F : LocallyConstant G M, HasCompactSupport F ∧
      ⇑F = fun g ↦ ν.integral (compactlySupported.sliceRight A M g f) := by
  obtain ⟨s, K, hf⟩ := exists_eq_sum_compactOpenIndicator (mem_compactlySupported.1 f.property)
  have hfs : f = ∑ m ∈ s, ⟨compactOpenIndicator (K m) m,
      compactOpenIndicator_mem_compactlySupported (K m) m⟩ :=
    Subtype.ext (by rw [hf, Submodule.coe_sum])
  -- Each indicator contributes `g ↦ ν(K_g) • m`, locally constant with support in `fst '' K`.
  have hval (g : G) :
      ν.integral (compactlySupported.sliceRight A M g f) = ∑ m ∈ s, ν ((K m).slice g) • m := by
    rw [hfs, map_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [compactlySupported.sliceRight_compactOpenIndicator,
        CompactOpensAddContent.integral_compactOpenIndicator]
  let F : LocallyConstant G M := ∑ m ∈ s,
    ⟨fun g ↦ ν ((K m).slice g) • m, (K m).isLocallyConstant_slice.comp fun T ↦ ν T • m⟩
  have hFg (g : G) : F g = ∑ m ∈ s, ν ((K m).slice g) • m := by
    rw [LocallyConstant.finsetSum_apply]
    rfl
  refine ⟨F, HasCompactSupport.intro' (K := ⋃ m ∈ s, Prod.fst '' ((K m : Set (G × H))))
      (s.finite_toSet.isCompact_biUnion fun m _ ↦ (K m).isCompact.image continuous_fst)
      (s.finite_toSet.isClosed_biUnion fun m _ ↦
        ((K m).isCompact.image continuous_fst).isClosed) fun g hg ↦ ?_,
    funext fun g ↦ (hFg g).trans (hval g).symm⟩
  rw [hFg]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  simp only [mem_iUnion, not_exists] at hg
  rw [CompactOpens.slice_eq_bot_of_notMem (hg m hm), CompactOpensAddContent.apply_bot, zero_smul]

/-- The partial integral $`g \mapsto \int f(g, h) \, d\nu(h)` of
$`f \in C_c^{\infty}(G \times H, M)` is locally constant. -/
theorem isLocallyConstant_integral_sliceRight (ν : HaarMeasureWithValues A H)
    (f : compactlySupported A (G × H) M) :
    IsLocallyConstant fun g : G ↦ ν.integral (compactlySupported.sliceRight A M g f) := by
  obtain ⟨F, -, hF⟩ := exists_eq_integral_sliceRight ν f
  exact hF ▸ F.isLocallyConstant

/-- The partial integral $`g \mapsto \int f(g, h) \, d\nu(h)` of
$`f \in C_c^{\infty}(G \times H, M)` has compact support. -/
theorem hasCompactSupport_integral_sliceRight (ν : HaarMeasureWithValues A H)
    (f : compactlySupported A (G × H) M) :
    HasCompactSupport fun g : G ↦ ν.integral (compactlySupported.sliceRight A M g f) := by
  obtain ⟨F, hFc, hF⟩ := exists_eq_integral_sliceRight ν f
  exact hF ▸ hFc

variable (M) in
/-- *Integration in the second variable*:
$`f \mapsto \left(g \mapsto \int f(g, h) \, d\nu(h)\right)`, an {lean}`A`-linear map
$`C_c^{\infty}(G \times H, M) \to C_c^{\infty}(G, M)`. -/
noncomputable def integralRight (ν : HaarMeasureWithValues A H) :
    compactlySupported A (G × H) M →ₗ[A] compactlySupported A G M where
  toFun f := ⟨⟨fun g ↦ ν.integral (compactlySupported.sliceRight A M g f),
    isLocallyConstant_integral_sliceRight ν f⟩,
    mem_compactlySupported.2 (hasCompactSupport_integral_sliceRight ν f)⟩
  map_add' f f' := compactlySupported.ext fun g ↦ by simp [map_add]
  map_smul' c f := compactlySupported.ext fun g ↦ by simp [map_smul]

@[simp]
theorem integralRight_apply (ν : HaarMeasureWithValues A H) (f : compactlySupported A (G × H) M)
    (g : G) :
    (integralRight M ν f : LocallyConstant G M) g =
      ν.integral (compactlySupported.sliceRight A M g f) :=
  (rfl)

/-- Integrating an indicator $`1_K \cdot m` in the second variable gives
$`g \mapsto \nu(K_g) \cdot m`. -/
theorem integralRight_compactOpenIndicator (ν : HaarMeasureWithValues A H)
    (K : CompactOpens (G × H)) (m : M) (g : G) :
    (integralRight M ν ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ :
      LocallyConstant G M) g = ν (K.slice g) • m := by
  rw [integralRight_apply, compactlySupported.sliceRight_compactOpenIndicator,
    CompactOpensAddContent.integral_compactOpenIndicator]

end Right

section Left

variable [Group G] [ContinuousConstSMul G G]

variable (M) in
/-- *Integration in the first variable*:
$`f \mapsto \left(h \mapsto \int f(g, h) \, d\mu(g)\right)`, an {lean}`A`-linear map
$`C_c^{\infty}(G \times H, M) \to C_c^{\infty}(H, M)`. -/
noncomputable def integralLeft (μ : HaarMeasureWithValues A G) :
    compactlySupported A (G × H) M →ₗ[A] compactlySupported A H M :=
  integralRight M μ ∘ₗ compactlySupported.swap A M

@[simp]
theorem integralLeft_apply (μ : HaarMeasureWithValues A G) (f : compactlySupported A (G × H) M)
    (h : H) :
    (integralLeft M μ f : LocallyConstant H M) h =
      μ.integral (compactlySupported.sliceLeft A M h f) := by
  rw [integralLeft, LinearMap.comp_apply, integralRight_apply, compactlySupported.sliceRight_swap]

/-- Integrating an indicator $`1_K \cdot m` in the first variable gives
$`h \mapsto \mu(K^h) \cdot m`, where $`K^h = \{g \mid (g, h) \in K\}` is the slice
{lean}`K.swap.slice h`.
-/
theorem integralLeft_compactOpenIndicator (μ : HaarMeasureWithValues A G)
    (K : CompactOpens (G × H)) (m : M) (h : H) :
    (integralLeft M μ ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ :
      LocallyConstant H M) h = μ (K.swap.slice h) • m := by
  rw [integralLeft_apply, compactlySupported.sliceLeft_compactOpenIndicator,
    CompactOpensAddContent.integral_compactOpenIndicator]

end Left

/-! ### Fubini's theorem -/

variable [Group G] [ContinuousMul G] [Group H] [ContinuousMul H]

/-- *Fubini's theorem*, integrating first in the second variable:
$`\int \left(\int f(g, h) \, d\nu(h)\right) d\mu(g) = \int f \, d(\mu \times \nu)`. -/
theorem integral_integralRight (μ : HaarMeasureWithValues A G) (ν : HaarMeasureWithValues A H)
    (f : compactlySupported A (G × H) M) :
    μ.integral (integralRight M ν f) = (μ.prod ν).integral f := by
  classical
  -- Both sides are linear in `f`; compare them on indicators `1_K • m`.
  refine LinearMap.congr_fun ((μ.prod ν).eq_integral_of_apply_compactOpenIndicator
    (μ.integral ∘ₗ integralRight M ν) fun K m ↦ ?_) f
  rw [LinearMap.comp_apply, prod_apply_eq_sum_slices, Finset.sum_smul]
  -- `g ↦ ν(K_g) • m` takes the value `ν(T) • m` on the fibre `{g | K_g = T}`.
  refine (μ.integral_eq_sum _ (s := K.slices) (K := K.sliceFiber) (v := fun T ↦ ν T • m)
    K.pairwiseDisjoint_sliceFiber (fun T _ g hg ↦ ?_) fun g hg ↦ ?_).trans
      (Finset.sum_congr rfl fun T _ ↦ (mul_smul _ _ _).symm)
  · rw [integralRight_compactOpenIndicator, (CompactOpens.mem_sliceFiber.1 hg).1]
  · rw [integralRight_compactOpenIndicator] at hg
    have hK : K.slice g ≠ ⊥ := fun h ↦ hg (by rw [h, CompactOpensAddContent.apply_bot, zero_smul])
    obtain ⟨h, hh⟩ := CompactOpens.coe_nonempty.2 hK
    exact ⟨K.slice g,
      CompactOpens.mem_slices.2 ⟨g, ⟨(g, h), CompactOpens.mem_slice.1 hh, rfl⟩, rfl⟩,
      CompactOpens.mem_sliceFiber.2 ⟨rfl, hK⟩⟩

/-- The integral against {lean}`ν.prod μ` of $`(h, g) \mapsto f (g, h)` is the integral of {lean}`f`
against {lean}`μ.prod ν`. -/
theorem integral_prod_swap (μ : HaarMeasureWithValues A G) (ν : HaarMeasureWithValues A H)
    (f : compactlySupported A (G × H) M) :
    (ν.prod μ).integral (compactlySupported.swap A M f) = (μ.prod ν).integral f := by
  refine LinearMap.congr_fun ((μ.prod ν).eq_integral_of_apply_compactOpenIndicator
    ((ν.prod μ).integral ∘ₗ compactlySupported.swap A M) fun K m ↦ ?_) f
  rw [LinearMap.comp_apply, compactlySupported.swap_compactOpenIndicator,
    CompactOpensAddContent.integral_compactOpenIndicator, prod_apply_swap]

/-- *Fubini's theorem*, integrating first in the first variable:
$`\int \left(\int f(g, h) \, d\mu(g)\right) d\nu(h) = \int f \, d(\mu \times \nu)`. -/
theorem integral_integralLeft (μ : HaarMeasureWithValues A G) (ν : HaarMeasureWithValues A H)
    (f : compactlySupported A (G × H) M) :
    ν.integral (integralLeft M μ f) = (μ.prod ν).integral f := by
  rw [integralLeft, LinearMap.comp_apply, integral_integralRight, integral_prod_swap]

end Partial

end TauCeti.HaarMeasureWithValues
