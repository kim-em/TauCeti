/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Product.Cone
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# The wave front set of a product of scalar distributions on a manifold in a fixed cone

Let $`M` be a manifold without boundary modelled on a finite-dimensional real inner product space
$`E`, and let $`\Gamma_1` and $`\Gamma_2` be sets of covectors of $`M`. The product cone

$`\Gamma_1 + \Gamma_2 = \{(x, \xi + \eta) \mid \xi + \eta \neq 0,\ \xi = 0 \text{ or } (x, \xi) \in \Gamma_1,\ \eta = 0 \text{ or } (x, \eta) \in \Gamma_2\}`
({forward}`TauCeti.BundleDistribution.productCone`)

contains the wave front set of the product $`S T` of scalar distributions
({name}`TauCeti.BundleDistribution.product`) whenever $`\operatorname{WF}(S) \subseteq \Gamma_1` and
$`\operatorname{WF}(T) \subseteq \Gamma_2`
({forward}`TauCeti.BundleDistribution.waveFrontSet_product_subset_productCone`, Hörmander I, Theorem
8.2.10). Unlike the bound of {name}`TauCeti.BundleDistribution.waveFrontSet_product_subset`, it
depends only on $`\Gamma_1` and $`\Gamma_2`, so it is the fixed target cone of the product on
Hörmander's spaces $`\mathcal{D}'_{\Gamma}(M)`.

Read in the preferred chart $`c_{\alpha}` at a point $`\alpha`
({name}`TauCeti.BundleDistribution.chartCone`), the cone $`\Gamma_1 + \Gamma_2` is the Euclidean
product cone ({name}`TauCeti.productCone`) of the readings of $`\Gamma_1` and $`\Gamma_2`
({forward}`TauCeti.BundleDistribution.chartCone_productCone`), since at each point of the chart
domain the reading of covectors is a linear bijection onto the covectors of $`E`. For the same
reason, the absence of opposite covectors of $`\Gamma_1` and $`\Gamma_2` passes to their readings
({forward}`TauCeti.BundleDistribution.chartCone_neg_notMem_chartCone`).

If $`\Gamma_1` and $`\Gamma_2` are cones closed in the complement of the zero section, with no
covector of $`\Gamma_1` opposite to a covector of $`\Gamma_2`, then $`\Gamma_1 + \Gamma_2` is again
closed in the complement of the zero section
({forward}`TauCeti.BundleDistribution.isOpen_diff_productCone`). This is read in a chart from the
Euclidean statement {name}`TauCeti.isOpen_diff_productCone`, since a set of covectors whose readings
in the charts are closed is closed
({name}`TauCeti.BundleDistribution.isOpen_diff_of_isOpen_diff_chartCone`). So the spaces
$`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)` are of the same kind as $`\mathcal{D}'_{\Gamma_1}(M)` and
$`\mathcal{D}'_{\Gamma_2}(M)`, and products of several factors can be iterated.

## Main declarations

* {forward}`TauCeti.BundleDistribution.productCone`: the cone $`\Gamma_1 + \Gamma_2`, with
  {forward (full := TauCeti.BundleDistribution.mem_productCone)}`mem_productCone`,
  {forward (full := TauCeti.BundleDistribution.productCone_mono)}`productCone_mono`,
  {forward (full := TauCeti.BundleDistribution.productCone_comm)}`productCone_comm`, and the cone
  properties
  {forward (full := TauCeti.BundleDistribution.ne_zero_of_mem_productCone)}`ne_zero_of_mem_productCone`
  and {forward (full := TauCeti.BundleDistribution.smul_mem_productCone)}`smul_mem_productCone`.
* {forward}`TauCeti.BundleDistribution.chartCone_productCone`: its reading in a chart is the
  Euclidean product cone of the readings.
* {forward}`TauCeti.BundleDistribution.chartCone_neg_notMem_chartCone`: no opposite covectors in
  charts.
* {forward}`TauCeti.BundleDistribution.isOpen_diff_productCone`: closedness of
  $`\Gamma_1 + \Gamma_2`.
* {forward}`TauCeti.BundleDistribution.waveFrontSet_product_subset_productCone`: Hörmander's bound
  for the wave front set of the product, with the fixed cone $`\Gamma_1 + \Gamma_2`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set) and §8.2
  after Theorem 8.2.4 (wave front sets on a manifold).
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace InnerProductSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.BundleDistribution

/-! ### The product cone -/

section Cone

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The cone $`\Gamma_1 + \Gamma_2` of the nonzero covectors $`\xi + \eta` at points $`x` of
{lean}`M`, with $`\xi` either $`0` or a covector of {lean}`Γ₁` at $`x`, and $`\eta` either $`0` or a
covector of {lean}`Γ₂` at $`x`. When {lean}`Γ₁` and {lean}`Γ₂` contain the wave front sets of $`S`
and $`T`, it contains that of the product $`S T`
({forward}`TauCeti.BundleDistribution.waveFrontSet_product_subset_productCone`), and it depends only
on {lean}`Γ₁` and {lean}`Γ₂`. This is the manifold version of {name}`TauCeti.productCone`. -/
def productCone (Γ₁ Γ₂ : Set (CotangentBundle I M)) : Set (CotangentBundle I M) :=
  {p | p.snd ≠ 0 ∧ ∃ ξ η : TangentSpace I p.proj →L[ℝ] ℝ,
    (ξ = 0 ∨ TotalSpace.mk p.proj ξ ∈ Γ₁) ∧ (η = 0 ∨ TotalSpace.mk p.proj η ∈ Γ₂) ∧
      ξ + η = p.snd}

variable {Γ₁ Γ₂ : Set (CotangentBundle I M)}

@[simp]
theorem mem_productCone {p : CotangentBundle I M} :
    p ∈ productCone Γ₁ Γ₂ ↔ p.snd ≠ 0 ∧ ∃ ξ η : TangentSpace I p.proj →L[ℝ] ℝ,
      (ξ = 0 ∨ TotalSpace.mk p.proj ξ ∈ Γ₁) ∧ (η = 0 ∨ TotalSpace.mk p.proj η ∈ Γ₂) ∧
        ξ + η = p.snd :=
  Iff.rfl

/-- {lean}`productCone Γ₁ Γ₂` is monotone in {lean}`Γ₁` and in {lean}`Γ₂`. -/
theorem productCone_mono {Γ₁' Γ₂' : Set (CotangentBundle I M)} (h₁ : Γ₁ ⊆ Γ₁')
    (h₂ : Γ₂ ⊆ Γ₂') : productCone Γ₁ Γ₂ ⊆ productCone Γ₁' Γ₂' :=
  fun _ ⟨h0, ξ, η, hξ, hη, hξη⟩ ↦ ⟨h0, ξ, η, hξ.imp_right (@h₁ _), hη.imp_right (@h₂ _), hξη⟩

/-- {name}`productCone` is symmetric in its two cones. -/
theorem productCone_comm : productCone Γ₂ Γ₁ = productCone Γ₁ Γ₂ := by
  ext p
  simp only [mem_productCone]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩ <;>
    exact fun ⟨ξ, η, hξ, hη, hξη⟩ ↦ ⟨η, ξ, hη, hξ, by rw [add_comm, hξη]⟩

/-- The covectors of {lean}`productCone Γ₁ Γ₂` are nonzero. -/
theorem ne_zero_of_mem_productCone {p : CotangentBundle I M} (hp : p ∈ productCone Γ₁ Γ₂) :
    p.snd ≠ 0 :=
  hp.1

/-- {lean}`productCone Γ₁ Γ₂` is a cone when {lean}`Γ₁` and {lean}`Γ₂` are. -/
theorem smul_mem_productCone
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
    {p : CotangentBundle I M} (hp : p ∈ productCone Γ₁ Γ₂) {t : ℝ} (ht : 0 < t) :
    TotalSpace.mk p.proj (t • p.snd) ∈ productCone Γ₁ Γ₂ := by
  obtain ⟨h0, ξ, η, hξ, hη, hξη⟩ := hp
  exact ⟨smul_ne_zero ht.ne' h0, t • ξ, t • η, smul_eq_zero_or_mem hcone₁ hξ ht,
    smul_eq_zero_or_mem hcone₂ hη ht, by rw [← smul_add, hξη]⟩

end Cone

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {Γ₁ Γ₂ : Set (CotangentBundle I M)}

/-! ### The product cone in charts -/

section Chart

/-- *The product cone in charts.* The reading of $`\Gamma_1 + \Gamma_2` in the preferred chart at
{lean}`α` is the Euclidean product cone of the readings of {lean}`Γ₁` and {lean}`Γ₂`. -/
@[simp]
theorem chartCone_productCone (α : M) :
    chartCone I (productCone Γ₁ Γ₂) α =
      TauCeti.productCone (chartCone I Γ₁ α) (chartCone I Γ₂ α) := by
  ext q
  constructor
  · intro hq
    obtain ⟨p, ⟨hp0, ξ, η, hξ, hη, hξη⟩, hy, rfl⟩ := mem_chartCone_iff.1 hq
    refine TauCeti.mem_productCone.2 ⟨mt (readCovector_eq_zero_iff hy).1 hp0,
      readCovector I α p.proj ξ, readCovector I α p.proj η, (eq_zero_or_mem_chartCone_iff hy).2 hξ,
      (eq_zero_or_mem_chartCone_iff hy).2 hη, ?_⟩
    rw [← readCovector_add, hξη]
  · obtain ⟨z, ζ⟩ := q
    intro hq
    obtain ⟨hζ, a, b, ha, hb, rfl⟩ := TauCeti.mem_productCone.1 hq
    -- One of `a` and `b` is nonzero, so `z` is the image `c_α y` of a point `y` of the chart
    -- domain.
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (scalarDensityChart I α).source, scalarDensityChart I α y = z := by
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact (hζ (add_zero 0)).elim
        · exact exists_mem_source_of_mem_chartCone hb
      · exact exists_mem_source_of_mem_chartCone ha
    -- Write `a` and `b` as the readings of covectors `ξ` and `η` at `y`.
    have hread (b : E) : ∃ η : TangentSpace I y →L[ℝ] ℝ, readCovector I α y η = b :=
      readCovector_surjective hy b
    obtain ⟨ξ, rfl⟩ := hread a
    obtain ⟨η, rfl⟩ := hread b
    rw [← readCovector_add] at hζ ⊢
    exact mem_chartCone_iff.2 ⟨⟨y, ξ + η⟩, ⟨mt (readCovector_eq_zero_iff hy).2 hζ, ξ, η,
      (eq_zero_or_mem_chartCone_iff hy).1 ha, (eq_zero_or_mem_chartCone_iff hy).1 hb, rfl⟩,
      hy, rfl⟩

/-- *No opposite covectors in charts.* If no covector of {lean}`Γ₁` is opposite to a covector of
{lean}`Γ₂`, then no vector of the reading of {lean}`Γ₁` in the preferred chart at {lean}`α` is
opposite to a vector of the reading of {lean}`Γ₂` at the same point. -/
theorem chartCone_neg_notMem_chartCone
    (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂) (α : M) {z a : E}
    (ha : (z, a) ∈ chartCone I Γ₁ α) : (z, -a) ∉ chartCone I Γ₂ α := by
  obtain ⟨y, hy, rfl⟩ := exists_mem_source_of_mem_chartCone ha
  obtain ⟨ξ, hξ, rfl⟩ := exists_of_mem_chartCone_of_mem_source hy ha
  intro hb
  obtain ⟨η, hη, hηξ⟩ := exists_of_mem_chartCone_of_mem_source hy hb
  rw [← readCovector_neg] at hηξ
  exact hopp _ hξ (readCovector_injective hy hηξ ▸ hη)

/-- *The product cone is closed.* If {lean}`Γ₁` and {lean}`Γ₂` are cones of nonzero covectors of
{lean}`M`, closed in the complement of the zero section, with no covector of {lean}`Γ₁` opposite to
a covector of {lean}`Γ₂`, then {lean}`productCone Γ₁ Γ₂` is closed in the complement of the zero
section. -/
theorem isOpen_diff_productCone
    (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
    (hΓ₂ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
    (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂) :
    IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \
      productCone Γ₁ Γ₂) :=
  -- In the preferred chart at `α`, the product cone is the Euclidean product cone of the readings,
  -- which is closed.
  isOpen_diff_of_isOpen_diff_chartCone fun α ↦ by
    rw [chartCone_productCone]
    exact TauCeti.isOpen_diff_productCone (scalarDensityChart I α).open_target
      (isOpen_diff_chartCone hΓ₁ α) (isOpen_diff_chartCone hΓ₂ α)
      (fun _ hq _ ht ↦ smul_mem_chartCone hcone₁ hq ht)
      (fun _ hq _ ht ↦ smul_mem_chartCone hcone₂ hq ht)
      fun z _ a ha ↦ chartCone_neg_notMem_chartCone hopp α ha

end Chart

/-! ### The wave front set of a product -/

variable [T2Space M] [MeasurableSpace E] [BorelSpace E]
  {S T : BundleDistribution I M ℝ (Trivial M ℝ)}

/-- *The wave front set of a product in a fixed cone.* If $`\operatorname{WF}(S) \subseteq \Gamma_1`
and $`\operatorname{WF}(T) \subseteq \Gamma_2`, then the wave front set of the product $`S T` lies
in the cone {lean}`productCone Γ₁ Γ₂`, which does not depend on {lean}`S` and {lean}`T`. -/
theorem waveFrontSet_product_subset_productCone (h : NoOppositeCovectors S T)
    (hS : BundleTest.waveFrontSet I S ⊆ Γ₁) (hT : BundleTest.waveFrontSet I T ⊆ Γ₂) :
    BundleTest.waveFrontSet I (S.product T h) ⊆ productCone Γ₁ Γ₂ := by
  intro p hp
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := waveFrontSet_product_subset h hp
  exact ⟨(BundleTest.mem_waveFrontSet_iff.1 hp).1, ξ, η,
    (mem_insert_iff.1 hξ).imp_right fun h ↦ hS h, (mem_insert_iff.1 hη).imp_right fun h ↦ hT h,
    hξη⟩

end TauCeti.BundleDistribution
