/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
public import TauCeti.MeasureTheory.Measure.QuasiMeasurePreserving
import scripts.DocRoles

set_option doc.verso true

/-!
# Precomposition on $`L^p` by a map with dominated pushforward

Let $`f : \alpha \to \beta` be almost everywhere measurable for $`\mu` and suppose that it pushes
$`\mu` forward to at most $`C \cdot \nu` for a finite constant $`C`. Then precomposition
$`g \mapsto g \circ f` is well defined on almost-everywhere classes and is a bounded linear operator
$`L^p(\nu) \to L^p(\mu)` of norm at most $`C^{1/p}`
({name}`MeasureTheory.eLpNorm_comp_le_of_map_le_smul`). This generalizes Mathlib's
{name}`MeasureTheory.Lp.compMeasurePreserving`, the case $`\operatorname{map}(f, \mu) = \nu`, to
maps such as diffeomorphisms or maps defined only on a measurable domain, which change measures only
up to a bounded density. When $`\operatorname{map}(f, \mu) = C \cdot \nu` with $`0 < C < \infty`,
such as a finite covering map multiplying volume by its degree, the norm is multiplied by exactly
$`C^{1/p}`, so $`g \mapsto C^{-1/p} \cdot g \circ f` is a linear isometry.

When $`f` and $`g : \beta \to \alpha` are mutually inverse and both have dominated pushforward, the
two precompositions are mutually inverse, giving a continuous linear equivalence
$`L^p(\nu) \simeq L L^p(\mu)`.

On $`L^{\infty}` no bound on the density is needed: precomposition with any quasi-measure-preserving
$`f` is a continuous linear map $`L^{\infty}(\nu) \to L^{\infty}(\mu)` of norm at most $`1`, and it
preserves the essential supremum when $`\operatorname{map}(f, \mu) = C \cdot \nu` with $`C \ne 0`,
also for $`C = \infty`.

## Main declarations

* {forward}`MeasureTheory.AEEqFun.compQuasiMeasurePreserving_mem_Lp`: precomposition with a map of
  dominated pushforward preserves membership in $`L^p`.
* {forward}`MeasureTheory.Lp.compOfMapLeSmul`: precomposition with $`f`, as a continuous linear map
  over $`\Bbbk` from $`L^p(\nu; E)` to $`L^p(\mu; E)`.
* {forward}`MeasureTheory.Lp.coeFn_compOfMapLeSmul` and
  {forward}`MeasureTheory.Lp.norm_compOfMapLeSmul_le`: it is $`g \mapsto g \circ f` almost
  everywhere, with norm at most $`C^{1/p}`.
* {forward}`MeasureTheory.Lp.norm_compOfMapLeSmul`: when
  $`\operatorname{map}(f, \mu) = C \cdot \nu`, the norm is multiplied by exactly $`C^{1/p}`.
* {forward}`MeasureTheory.Lp.mem_range_compOfMapLeSmul_iff`: in that case the range consists of the
  classes of the functions $`u \circ f` with $`u` strongly measurable.
* {forward}`MeasureTheory.Lp.normalizedCompOfMapEqSmul`: when
  $`\operatorname{map}(f, \mu) = C \cdot \nu` with $`0 < C < \infty`, the normalized precomposition
  $`g \mapsto C^{-1/p} \cdot g \circ f`, as a linear isometry over $`\Bbbk` from $`L^p(\nu; E)` to
  $`L^p(\mu; E)`, with the same range
  ({forward}`MeasureTheory.Lp.mem_range_normalizedCompOfMapEqSmul_iff`).
* {forward}`MeasureTheory.Lp.compOfMapLeSmul_comp`: precomposition is contravariant in $`f`.
* {forward}`MeasureTheory.Lp.compEquivOfMapLeSmul`: the continuous linear equivalence attached to a
  pair of mutually inverse maps with dominated pushforwards.
* {forward}`MeasureTheory.AEEqFun.compQuasiMeasurePreserving_mem_Lp_top` and
  {forward}`MeasureTheory.Lp.compQuasiMeasurePreservingTop`: precomposition with a
  quasi-measure-preserving map on $`L^{\infty}`, with
  {forward}`MeasureTheory.Lp.coeFn_compQuasiMeasurePreservingTop`,
  {forward}`MeasureTheory.Lp.norm_compQuasiMeasurePreservingTop_le` and
  {forward}`MeasureTheory.Lp.norm_compQuasiMeasurePreservingTop`.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory

variable {α β γ E : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ρ : Measure γ} [NormedAddCommGroup E] {p : ℝ≥0∞}
  {f : α → β} {C : ℝ≥0∞}

/-- Precomposition with a map whose pushforward is dominated by a finite multiple of {lean}`ν`
preserves membership in $`L^p`, for every exponent {lean}`p`. This generalizes Mathlib's
{name}`MeasureTheory.AEEqFun.compMeasurePreserving_mem_Lp`. -/
theorem AEEqFun.compQuasiMeasurePreserving_mem_Lp {g : β →ₘ[ν] E} (hg : g ∈ Lp E p ν)
    (hf : QuasiMeasurePreserving f μ ν) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν) :
    g.compQuasiMeasurePreserving f hf ∈ Lp E p μ := by
  rw [Lp.mem_Lp_iff_memLp] at hg ⊢
  have h := (memLp_map_measure_iff (hg.aestronglyMeasurable.mono_ac hf.absolutelyContinuous)
    hf.aemeasurable).1 (hg.of_measure_le_smul hC hmap)
  exact h.ae_eq (AEEqFun.coeFn_compQuasiMeasurePreserving g hf).symm

/-- Precomposition with a quasi-measure-preserving map preserves membership in $`L^{\infty}`, with
no bound on the density of the pushforward. -/
theorem AEEqFun.compQuasiMeasurePreserving_mem_Lp_top {g : β →ₘ[ν] E} (hg : g ∈ Lp E ∞ ν)
    (hf : QuasiMeasurePreserving f μ ν) : g.compQuasiMeasurePreserving f hf ∈ Lp E ∞ μ := by
  rw [Lp.mem_Lp_iff_memLp] at hg ⊢
  exact (hg.comp_quasiMeasurePreserving_top hf).ae_eq
    (AEEqFun.coeFn_compQuasiMeasurePreserving g hf).symm

namespace Lp

variable (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- Precomposition with a quasi-measure-preserving map {lean}`f`, as a linear map
$`L^p(\nu) \to L^p(\mu)`, given that it preserves membership in $`L^p`. -/
private def compQuasiMeasurePreservingₗ (hf : QuasiMeasurePreserving f μ ν)
    (hmem : ∀ g : Lp E p ν, (g : β →ₘ[ν] E).compQuasiMeasurePreserving f hf ∈ Lp E p μ) :
    Lp E p ν →ₗ[𝕜] Lp E p μ where
  toFun g := ⟨_, hmem g⟩
  map_add' g h := by
    refine Lp.ext <| (AEEqFun.coeFn_compQuasiMeasurePreserving _ hf).trans <|
      .trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [hf.ae_eq_comp (Lp.coeFn_add g h),
      AEEqFun.coeFn_compQuasiMeasurePreserving (g : β →ₘ[ν] E) hf,
      AEEqFun.coeFn_compQuasiMeasurePreserving (h : β →ₘ[ν] E) hf] with x hx hgx hhx
    exact hx.trans (congr_arg₂ (· + ·) hgx.symm hhx.symm)
  map_smul' c g := by
    refine Lp.ext <| (AEEqFun.coeFn_compQuasiMeasurePreserving _ hf).trans <|
      .trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [hf.ae_eq_comp (Lp.coeFn_smul c g),
      AEEqFun.coeFn_compQuasiMeasurePreserving (g : β →ₘ[ν] E) hf] with x hx hgx
    exact hx.trans (congr_arg (c • ·) hgx.symm)

/-- Precomposition with {lean}`f`, as a linear map $`L^p(\nu) \to L^p(\mu)`, when {lean}`f` pushes
{lean}`μ` forward to at most $`C \cdot \nu` with {lean}`C` finite. -/
private def compOfMapLeSmulₗ (hf : AEMeasurable f μ) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν) :
    Lp E p ν →ₗ[𝕜] Lp E p μ :=
  compQuasiMeasurePreservingₗ 𝕜 (.of_map_le_smul hf hmap) fun g ↦
    AEEqFun.compQuasiMeasurePreserving_mem_Lp g.property _ hC hmap

private theorem coeFn_compOfMapLeSmulₗ (hf : AEMeasurable f μ) (hC : C ≠ ∞)
    (hmap : μ.map f ≤ C • ν) (g : Lp E p ν) :
    compOfMapLeSmulₗ 𝕜 hf hC hmap g =ᵐ[μ] g ∘ f :=
  AEEqFun.coeFn_compQuasiMeasurePreserving (g : β →ₘ[ν] E)
    (QuasiMeasurePreserving.of_map_le_smul hf hmap)

private theorem norm_compOfMapLeSmulₗ_le (hf : AEMeasurable f μ) (hC : C ≠ ∞)
    (hmap : μ.map f ≤ C • ν) (g : Lp E p ν) :
    ‖compOfMapLeSmulₗ 𝕜 hf hC hmap g‖ ≤ (C ^ (1 / p).toReal).toReal * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_compOfMapLeSmulₗ 𝕜 hf hC hmap g),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC)
      (Lp.eLpNorm_ne_top g))
    (eLpNorm_comp_le_of_map_le_smul hf hmap p)

variable [Fact (1 ≤ p)]

/-- *Precomposition with a map of dominated pushforward.* If {lean}`f` is almost everywhere
measurable for {lean}`μ` and {lean}`μ.map f ≤ C • ν` with $`C < \infty`, then $`g \mapsto g \circ f`
is a continuous linear map $`L^p(\nu) \to L^p(\mu)`. -/
def compOfMapLeSmul (hf : AEMeasurable f μ) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν) :
    Lp E p ν →L[𝕜] Lp E p μ :=
  (compOfMapLeSmulₗ 𝕜 hf hC hmap).mkContinuous (C ^ (1 / p).toReal).toReal
    (norm_compOfMapLeSmulₗ_le 𝕜 hf hC hmap)

variable {𝕜}

/-- The almost-everywhere class underlying the precomposition of {lean}`g` with {lean}`f` is
{name}`AEEqFun.compQuasiMeasurePreserving`. -/
@[simp]
theorem compOfMapLeSmul_val (hf : AEMeasurable f μ) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν)
    (g : Lp E p ν) :
    (compOfMapLeSmul 𝕜 hf hC hmap g).val =
      g.val.compQuasiMeasurePreserving f (.of_map_le_smul hf hmap) :=
  (rfl)

/-- Precomposition with {lean}`f` is $`g \mapsto g \circ f` almost everywhere. -/
theorem coeFn_compOfMapLeSmul (hf : AEMeasurable f μ) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν)
    (g : Lp E p ν) : compOfMapLeSmul 𝕜 hf hC hmap g =ᵐ[μ] g ∘ f :=
  coeFn_compOfMapLeSmulₗ 𝕜 hf hC hmap g

/-- If {lean}`μ.map f ≤ C • ν`, then precomposition with {lean}`f` has norm at most $`C^{1/p}`. -/
theorem norm_compOfMapLeSmul_le (hf : AEMeasurable f μ) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν)
    (g : Lp E p ν) :
    ‖compOfMapLeSmul 𝕜 hf hC hmap g‖ ≤ (C ^ (1 / p).toReal).toReal * ‖g‖ :=
  norm_compOfMapLeSmulₗ_le 𝕜 hf hC hmap g

/-- If {lean}`μ.map f = C • ν` with $`C \ne 0`, then precomposition with {lean}`f` multiplies the
norm by exactly $`C^{1/p}`. -/
theorem norm_compOfMapLeSmul (hf : AEMeasurable f μ) (hC₀ : C ≠ 0) (hC : C ≠ ∞)
    (hmap : μ.map f = C • ν) (g : Lp E p ν) :
    ‖compOfMapLeSmul 𝕜 hf hC hmap.le g‖ = (C ^ (1 / p).toReal).toReal * ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_compOfMapLeSmul hf hC hmap.le g),
    ← eLpNorm_map_measure (by rw [hmap]; exact (Lp.aestronglyMeasurable g).smul_measure _)
      hf, hmap, eLpNorm_smul_measure_of_ne_zero hC₀, smul_eq_mul, ENNReal.toReal_mul]

/-- If {lean}`μ.map f = C • ν`, then $`h \in L^p(\mu)` is the precomposition with {lean}`f` of an
element of $`L^p(\nu)` exactly when it agrees almost everywhere with $`u \circ f` for a strongly
measurable $`u`; such a $`u` then automatically lies in $`L^p(\nu)` when $`C \ne 0`. -/
theorem mem_range_compOfMapLeSmul_iff (hf : AEMeasurable f μ) (hC : C ≠ ∞)
    (hmap : μ.map f = C • ν) (h : Lp E p μ) :
    h ∈ Set.range (compOfMapLeSmul 𝕜 hf hC hmap.le) ↔
      ∃ u : β → E, StronglyMeasurable u ∧ h =ᵐ[μ] u ∘ f := by
  refine ⟨?_, fun ⟨u, hu, hh⟩ ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, Lp.stronglyMeasurable g, coeFn_compOfMapLeSmul hf hC hmap.le g⟩
  -- If `C = 0`, then `μ = 0` and every element of `Lᵖ(μ)` is zero.
  rcases eq_or_ne C 0 with rfl | hC₀
  · rw [zero_smul, Measure.map_eq_zero_iff hf] at hmap
    subst hmap
    exact ⟨0, Lp.ext (by simp [Filter.EventuallyEq])⟩
  -- `u ∘ f` is in `Lᵖ(μ)` as a representative of `h`, so `u` is in `Lᵖ(μ.map f) = Lᵖ(C • ν)`.
  have hu' : MemLp u p ν := by
    have h₂ : MemLp u p (C • ν) := by
      rw [← hmap]
      exact (memLp_map_measure_iff (by rw [hmap]; exact hu.aestronglyMeasurable) hf).2
        ((Lp.memLp h).ae_eq hh)
    refine h₂.of_measure_le_smul (c := C⁻¹) (ENNReal.inv_ne_top.2 hC₀) ?_
    rw [smul_smul, ENNReal.inv_mul_cancel hC₀ hC, one_smul]
  refine ⟨hu'.toLp u, Lp.ext ((coeFn_compOfMapLeSmul hf hC hmap.le _).trans ?_)⟩
  exact ((QuasiMeasurePreserving.of_map_le_smul hf hmap.le).ae_eq_comp hu'.coeFn_toLp).trans hh.symm

section Normalized

variable [NormedAlgebra ℝ 𝕜]

variable (𝕜) in
/-- *Normalized precomposition.* If {lean}`f` is almost everywhere measurable for {lean}`μ` and
{lean}`μ.map f = C • ν` with $`0 < C < \infty`, then $`g \mapsto C^{-1/p} \cdot g \circ f` is a
linear isometry $`L^p(\nu) \to L^p(\mu)`
({forward}`MeasureTheory.Lp.coeFn_normalizedCompOfMapEqSmul`). -/
def normalizedCompOfMapEqSmul (hf : AEMeasurable f μ) (hC₀ : C ≠ 0) (hC : C ≠ ∞)
    (hmap : μ.map f = C • ν) : Lp E p ν →ₗᵢ[𝕜] Lp E p μ where
  toLinearMap :=
    algebraMap ℝ 𝕜 (C.toReal ^ (-(1 / p).toReal)) • (compOfMapLeSmul 𝕜 hf hC hmap.le).toLinearMap
  norm_map' g := by
    have hC' : 0 < C.toReal := ENNReal.toReal_pos hC₀ hC
    simp only [LinearMap.smul_apply, norm_smul, norm_algebraMap', ContinuousLinearMap.coe_coe,
      norm_compOfMapLeSmul hf hC₀ hC hmap, ← ENNReal.toReal_rpow, Real.rpow_neg hC'.le, norm_inv,
      Real.norm_of_nonneg (Real.rpow_nonneg hC'.le _)]
    exact inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hC' _).ne' _

/-- Normalized precomposition with {lean}`f` is $`g \mapsto C^{-1/p} \cdot g \circ f` almost
everywhere. -/
theorem coeFn_normalizedCompOfMapEqSmul (hf : AEMeasurable f μ) (hC₀ : C ≠ 0) (hC : C ≠ ∞)
    (hmap : μ.map f = C • ν) (g : Lp E p ν) :
    normalizedCompOfMapEqSmul 𝕜 hf hC₀ hC hmap g =ᵐ[μ]
      fun x ↦ algebraMap ℝ 𝕜 (C.toReal ^ (-(1 / p).toReal)) • g (f x) := by
  filter_upwards [Lp.coeFn_smul (algebraMap ℝ 𝕜 (C.toReal ^ (-(1 / p).toReal)))
      (compOfMapLeSmul 𝕜 hf hC hmap.le g),
    coeFn_compOfMapLeSmul (𝕜 := 𝕜) hf hC hmap.le g] with x hx hx'
  rw [normalizedCompOfMapEqSmul, LinearIsometry.coe_mk, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, hx, Pi.smul_apply, hx', Function.comp_apply]

/-- Normalized precomposition with {lean}`f` is precomposition with {lean}`f` multiplied by
$`C^{-1/p}`. -/
theorem normalizedCompOfMapEqSmul_apply (hf : AEMeasurable f μ) (hC₀ : C ≠ 0) (hC : C ≠ ∞)
    (hmap : μ.map f = C • ν) (g : Lp E p ν) :
    normalizedCompOfMapEqSmul 𝕜 hf hC₀ hC hmap g =
      algebraMap ℝ 𝕜 (C.toReal ^ (-(1 / p).toReal)) • compOfMapLeSmul 𝕜 hf hC hmap.le g :=
  (rfl)

/-- Normalized precomposition with {lean}`f` has the same range as precomposition with {lean}`f`. -/
theorem range_normalizedCompOfMapEqSmul (hf : AEMeasurable f μ) (hC₀ : C ≠ 0) (hC : C ≠ ∞)
    (hmap : μ.map f = C • ν) :
    Set.range (normalizedCompOfMapEqSmul (E := E) (p := p) 𝕜 hf hC₀ hC hmap) =
      Set.range (compOfMapLeSmul (E := E) (p := p) 𝕜 hf hC hmap.le) := by
  have hc : algebraMap ℝ 𝕜 (C.toReal ^ (-(1 / p).toReal)) ≠ 0 :=
    (map_ne_zero _).2 (Real.rpow_pos_of_pos (ENNReal.toReal_pos hC₀ hC) _).ne'
  rw [congrArg Set.range (funext (normalizedCompOfMapEqSmul_apply hf hC₀ hC hmap))]
  have := congrArg SetLike.coe <|
    LinearMap.range_smul (compOfMapLeSmul (E := E) (p := p) 𝕜 hf hC hmap.le).toLinearMap _ hc
  simpa only [LinearMap.coe_range, LinearMap.coe_smul, ContinuousLinearMap.coe_coe, Pi.smul_def]
    using this

/-- If {lean}`μ.map f = C • ν` with $`0 < C < \infty`, then $`h \in L^p(\mu)` lies in the range of
the normalized precomposition with {lean}`f` exactly when it agrees almost everywhere with
$`u \circ f` for a strongly measurable $`u`. -/
theorem mem_range_normalizedCompOfMapEqSmul_iff (hf : AEMeasurable f μ) (hC₀ : C ≠ 0) (hC : C ≠ ∞)
    (hmap : μ.map f = C • ν) (h : Lp E p μ) :
    h ∈ Set.range (normalizedCompOfMapEqSmul 𝕜 hf hC₀ hC hmap) ↔
      ∃ u : β → E, StronglyMeasurable u ∧ h =ᵐ[μ] u ∘ f := by
  rw [range_normalizedCompOfMapEqSmul, mem_range_compOfMapLeSmul_iff hf hC hmap]

end Normalized

/-- Precomposition is contravariant: precomposing with $`g \circ f` is precomposing with {lean}`g`,
then with {lean}`f`. -/
theorem compOfMapLeSmul_comp {g : β → γ} {D : ℝ≥0∞} (hf : AEMeasurable f μ) (hC : C ≠ ∞)
    (hmap : μ.map f ≤ C • ν) (hg : AEMeasurable g ν) (hD : D ≠ ∞) (hmapg : ν.map g ≤ D • ρ)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hmapgf : μ.map (g ∘ f) ≤ B • ρ) :
    (compOfMapLeSmul 𝕜
        ((hg.mono_ac (Measure.absolutelyContinuous_of_le_smul hmap)).comp_aemeasurable hf)
        hB hmapgf : Lp E p ρ →L[𝕜] Lp E p μ) =
      (compOfMapLeSmul 𝕜 hf hC hmap).comp (compOfMapLeSmul 𝕜 hg hD hmapg) := by
  ext1 h
  exact Subtype.ext <| by
    simp [AEEqFun.compQuasiMeasurePreserving_comp _ (.of_map_le_smul hg hmapg)
      (.of_map_le_smul hf hmap)]

/-- Precomposition with the identity is the identity. -/
@[simp]
theorem compOfMapLeSmul_id (hC : C ≠ ∞) (hmap : μ.map id ≤ C • μ) :
    (compOfMapLeSmul 𝕜 aemeasurable_id hC hmap : Lp E p μ →L[𝕜] Lp E p μ) =
      ContinuousLinearMap.id 𝕜 _ := by
  ext1 g
  exact Subtype.ext <| by simp

variable (𝕜) in
/-- *Precomposition with mutually inverse maps.* If $`f : \alpha \to \beta` and
$`g : \beta \to \alpha` are mutually inverse almost everywhere measurable maps whose pushforwards
are dominated by finite multiples of {lean}`ν` and {lean}`μ` respectively, then precomposition with
{lean}`f` is a continuous linear equivalence $`L^p(\nu) \simeq L L^p(\mu)`, with inverse the
precomposition with {lean}`g`. -/
def compEquivOfMapLeSmul {g : β → α} {D : ℝ≥0∞} (hf : AEMeasurable f μ) (hC : C ≠ ∞)
    (hmap : μ.map f ≤ C • ν) (hg : AEMeasurable g ν) (hD : D ≠ ∞) (hmapg : ν.map g ≤ D • μ)
    (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    Lp E p ν ≃L[𝕜] Lp E p μ :=
  ContinuousLinearEquiv.ofContinuousLinearMap (compOfMapLeSmul 𝕜 hf hC hmap)
    (compOfMapLeSmul 𝕜 hg hD hmapg)
    (ContinuousLinearMap.ext fun h ↦ Subtype.ext <| by
      simp [← AEEqFun.compQuasiMeasurePreserving_comp _ (.of_map_le_smul hg hmapg)
        (.of_map_le_smul hf hmap), hgf.comp_eq_id])
    (ContinuousLinearMap.ext fun h ↦ Subtype.ext <| by
      simp [← AEEqFun.compQuasiMeasurePreserving_comp _ (.of_map_le_smul hf hmap)
        (.of_map_le_smul hg hmapg), hfg.comp_eq_id])

section Equiv

variable {g : β → α} {D : ℝ≥0∞} (hf : AEMeasurable f μ) (hC : C ≠ ∞) (hmap : μ.map f ≤ C • ν)
  (hg : AEMeasurable g ν) (hD : D ≠ ∞) (hmapg : ν.map g ≤ D • μ) (hgf : Function.LeftInverse g f)
  (hfg : Function.RightInverse g f)

@[simp]
theorem compEquivOfMapLeSmul_apply (h : Lp E p ν) :
    compEquivOfMapLeSmul 𝕜 hf hC hmap hg hD hmapg hgf hfg h = compOfMapLeSmul 𝕜 hf hC hmap h :=
  (rfl)

@[simp]
theorem compEquivOfMapLeSmul_symm_apply (h : Lp E p μ) :
    (compEquivOfMapLeSmul 𝕜 hf hC hmap hg hD hmapg hgf hfg).symm h =
      compOfMapLeSmul 𝕜 hg hD hmapg h :=
  (rfl)

end Equiv

/-! ### Precomposition on $`L^{\infty}` -/

section Top

variable (𝕜)

/-- Precomposition with a quasi-measure-preserving map, as a linear map
$`L^{\infty}(\nu) \to L^{\infty}(\mu)`. -/
private def compQuasiMeasurePreservingTopₗ (hf : QuasiMeasurePreserving f μ ν) :
    Lp E ∞ ν →ₗ[𝕜] Lp E ∞ μ :=
  compQuasiMeasurePreservingₗ 𝕜 hf fun g ↦
    AEEqFun.compQuasiMeasurePreserving_mem_Lp_top g.property hf

private theorem norm_compQuasiMeasurePreservingTopₗ_le (hf : QuasiMeasurePreserving f μ ν)
    (g : Lp E ∞ ν) : ‖compQuasiMeasurePreservingTopₗ 𝕜 hf g‖ ≤ 1 * ‖g‖ := by
  have h : compQuasiMeasurePreservingTopₗ 𝕜 hf g =ᵐ[μ] g ∘ f :=
    AEEqFun.coeFn_compQuasiMeasurePreserving (g : β →ₘ[ν] E) hf
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
  rw [eLpNorm_exponent_top ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hf),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (hf.ae ae_le_eLpNormEssSup)

/-- *Precomposition on $`L^{\infty}` with a quasi-measure-preserving map.* If {lean}`f` is
quasi-measure-preserving from {lean}`μ` to {lean}`ν`, then $`g \mapsto g \circ f` is a continuous
linear map $`L^{\infty}(\nu) \to L^{\infty}(\mu)` of norm at most $`1`. Unlike
{name}`MeasureTheory.Lp.compOfMapLeSmul`, this needs no finite bound on the density of
{lean}`μ.map f` with respect to {lean}`ν`. -/
def compQuasiMeasurePreservingTop (hf : QuasiMeasurePreserving f μ ν) :
    Lp E ∞ ν →L[𝕜] Lp E ∞ μ :=
  (compQuasiMeasurePreservingTopₗ 𝕜 hf).mkContinuous 1
    (norm_compQuasiMeasurePreservingTopₗ_le 𝕜 hf)

variable {𝕜}

/-- Precomposition on $`L^{\infty}` with {lean}`f` is $`g \mapsto g \circ f` almost everywhere. -/
theorem coeFn_compQuasiMeasurePreservingTop (hf : QuasiMeasurePreserving f μ ν)
    (g : Lp E ∞ ν) : compQuasiMeasurePreservingTop 𝕜 hf g =ᵐ[μ] g ∘ f :=
  AEEqFun.coeFn_compQuasiMeasurePreserving (g : β →ₘ[ν] E) hf

/-- Precomposition on $`L^{\infty}` with a quasi-measure-preserving map does not increase the norm.
-/
theorem norm_compQuasiMeasurePreservingTop_le (hf : QuasiMeasurePreserving f μ ν)
    (g : Lp E ∞ ν) : ‖compQuasiMeasurePreservingTop 𝕜 hf g‖ ≤ ‖g‖ :=
  (norm_compQuasiMeasurePreservingTopₗ_le 𝕜 hf g).trans_eq (one_mul _)

/-- If {lean}`μ.map f = C • ν` with $`C \ne 0`, possibly $`C = \infty`, then precomposition on
$`L^{\infty}` with {lean}`f` preserves the norm. -/
theorem norm_compQuasiMeasurePreservingTop (hf : QuasiMeasurePreserving f μ ν) (hC₀ : C ≠ 0)
    (hmap : μ.map f = C • ν) (g : Lp E ∞ ν) : ‖compQuasiMeasurePreservingTop 𝕜 hf g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_compQuasiMeasurePreservingTop hf g),
    ← eLpNorm_map_measure (by rw [hmap]; exact (Lp.aestronglyMeasurable g).smul_measure _)
      hf.aemeasurable, hmap,
    eLpNorm_exponent_top ((Lp.aestronglyMeasurable g).smul_measure C),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable g), eLpNormEssSup_ennreal_smul_measure hC₀]

end Top

end Lp

end MeasureTheory
