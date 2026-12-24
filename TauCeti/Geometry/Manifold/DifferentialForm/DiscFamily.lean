/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.DiscMollification.Submersion
public import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
public import TauCeti.Geometry.Manifold.Flow.SpanningFamily
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.Prod.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Topology.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairings of two-forms with a submersive family of discs in a manifold

Let $`F : X \times \mathbb{C} \to Y` be a family of discs $`z \mapsto F (p, z)` in a smooth
boundaryless manifold $`Y`, indexed by parameters $`p` in a finite-dimensional real normed space
$`X`, smooth and a submersion on an open set $`\Omega \subseteq X \times \mathbb{C}`. A disc of the
family pairs with a continuous two-form $`\Theta` on $`Y` through its tangent vectors
$`\partial_s F(p, z) = DF(p, z)(0, 1)` and $`\partial_t F(p, z) = DF(p, z)(0, i)`. This file shows
that averaging these pairings against a smooth density $`\varphi` on $`\Omega` is a pairing of
$`\Theta` with finitely many fixed test functions, read in preferred charts of $`Y`, and deduces
that quantized pairings common to the discs of the family stabilize along forms converging as
currents. It is the manifold form of
{module}`TauCeti.Analysis.Calculus.DifferentialForm.DiscMollification.Submersion`, which treats a
family of discs in a vector space.

* *The averaging identity.* Cut the density $`\varphi` by a finite partition of unity on
  $`X \times \mathbb{C}` subordinate to the open sets
  $`\Omega \cap F^{-1}(\text{source of the chart at } y)`. On each piece the family is the
  submersive family $`e_y \circ F` of discs in the model space, its pairings with $`\Theta` are
  those of $`e_y \circ F` with $`\Theta` read in the chart
  ({name}`TauCeti.RoughForm.inChartAt_apply_fderiv_extChartAt_comp`), and the mollified disc of that
  family ({name}`TauCeti.discFamilyMollification`) turns the averaged pairing into a pairing with
  test functions supported in the chart target. So there are finitely many chart centres $`y` and
  smooth compactly supported functions $`\xi_{y, s}` on their chart targets, depending only on $`F`
  and $`\varphi`, with

  $`\int \varphi(x) \Theta(F(x))(\partial_s F(x), \partial_t F(x)) \, d\mu(x) = \sum_y \sum_s \int \xi_{y, s}(v) \Theta_y(v)(b(s(0)), b(s(1))) \, d\nu(v)`

  for every continuous two-form $`\Theta`, where $`\Theta_y` is $`\Theta` read in the chart at $`y`
  and $`b` is a basis of the model space
  ({forward}`TauCeti.exists_forall_integral_mul_apply_mfderiv_eq_sum_integral_mul_inChartAt`).
* *Stabilization.* Let $`\Theta_k` be continuous two-forms whose chart readings converge as
  distributions on every preferred chart target. If, eventually, the smoothed pairings
  $`\int \psi(z) \Theta_k(F(p, z))(\partial_s F, \partial_t F) \, dz` take one value $`c_k` for all
  $`p` in the support of a weight $`\rho` of integral one, and $`c_k` is an integer multiple of a
  fixed $`a`, then $`c_k` is eventually one fixed multiple of $`a`
  ({forward}`TauCeti.exists_int_eventually_eq_mul_of_contMDiffOn_of_surjective_mfderiv`). For a
  $`C^1` family $`F` on all of $`X \times \mathbb{C}` and a continuous compactly supported $`\psi`,
  these smoothed pairings depend continuously on $`p`
  ({forward}`TauCeti.continuous_integral_mul_apply_mfderiv`).
* *Discs moved by flows.* Every smooth disc $`\sigma` in a finite-dimensional boundaryless Hausdorff
  manifold is part of such a family: for a cutoff $`\psi`, the flows of finitely many compactly
  supported vector fields spanning the tangent spaces along $`\sigma(\operatorname{supp}(\psi))`
  move $`\sigma` through a family $`(t, z) \mapsto \varphi^V_t(\sigma(z))` that is a submersion near
  $`\{0\} \times \operatorname{supp}(\psi)`
  ({name}`TauCeti.exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp`). So there are such
  fields for which, for every neighbourhood $`S` of the times $`0`, whenever the smoothed pairings
  of the moved discs $`\varphi^V_t \circ \sigma`, $`t \in S`, eventually take one quantized value
  $`c_k`, these values stabilize
  ({forward}`TauCeti.exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf`).

This is the fibre-integration step in the stabilization of the integer charges
$`(2\pi)^{-1} \int_D \sigma^*\Theta_k` of a disc $`\sigma` in a four-manifold, for the cutoff
currents $`\Theta_k` of a sequence of Seiberg–Witten solutions converging weakly: the moved discs
carry the charge of $`\sigma` as long as their boundary circles stay in the vacuum region, so the
charges take one value on the moved discs, and that value is a pairing of $`\Theta_k` with fixed
test functions.

## Main results

* {forward}`TauCeti.exists_forall_integral_mul_apply_mfderiv_eq_sum_integral_mul_inChartAt`: the
  averaging identity for a submersive family of discs in a manifold.
* {forward}`TauCeti.exists_int_eventually_eq_mul_of_contMDiffOn_of_surjective_mfderiv`:
  stabilization of quantized pairings common to the discs of a submersive family in a manifold.
* {forward}`TauCeti.continuous_integral_mul_apply_mfderiv`: the smoothed pairings of a $`C^1` family
  of discs depend continuously on the parameter.
* {forward}`TauCeti.contMDiff_orderedFlowOf_comp`: a disc moved by the flows of compactly supported
  fields is a smooth family of discs.
* {forward}`TauCeti.exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf`: stabilization of
  quantized pairings common to the discs obtained by flowing a smooth disc.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, §6.1 (pullback of
  distributions by submersions and integration over fibres).
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5 (Proposition 5.6) and §6 (Lemma 6.2).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace TestFunction
open scoped ContDiff Distributions Manifold Topology

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X × ℂ → Y}
  {Ω : Opens (X × ℂ)}

/-- The pairing of a form with the tangent discs of {lean}`F`, read in the chart at {lean}`y`, on
the part of $`\Omega` that {lean}`F` maps into the source of that chart. -/
private theorem apply_mfderiv_eq_inChartAt [IsManifold I 1 Y] (Θ : RoughForm I Y ℝ 2) (y : Y)
    {x : X × ℂ} (hF : ContinuousAt F x) (hx : F x ∈ (extChartAt I y).source) :
    Θ (F x) ![mfderiv 𝓘(ℝ, X × ℂ) I F x (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F x (0, Complex.I)] =
      Θ.inChartAt y (extChartAt I y (F x))
        ![fderiv ℝ (extChartAt I y ∘ F) x (0, 1),
          fderiv ℝ (extChartAt I y ∘ F) x (0, Complex.I)] := by
  have h := RoughForm.inChartAt_apply_fderiv_extChartAt_comp Θ y hF hx
    ![((0 : X), (1 : ℂ)), (0, Complex.I)]
  convert h.symm using 2 <;> funext i <;> fin_cases i <;> rfl

/-- The smoothed pairings $`\int \psi(z) \Theta(F(p, z))(\partial_s F, \partial_t F) \, dz` of a
continuous two-form {lean}`Θ` with the discs of a $`C^1` family {lean}`F` depend continuously on the
parameter $`p`. -/
theorem continuous_integral_mul_apply_mfderiv [IsManifold I 1 Y]
    [FiniteDimensional ℝ X] {Θ : RoughForm I Y ℝ 2} (hΘ : IsSmoothForm I 0 Θ)
    (hF : ContMDiff 𝓘(ℝ, X × ℂ) I 1 F) {ψ : ℂ → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    Continuous fun p ↦ ∫ z : ℂ, ψ z * Θ (F (p, z))
      ![mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, Complex.I)] := by
  have hg : Continuous (uncurry fun (p : X) (z : ℂ) ↦ ψ z * Θ (F (p, z))
      ![mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, Complex.I)]) :=
    (hψ.comp continuous_snd).mul (continuousOn_univ.1
      (hΘ.continuousOn_apply_mfderiv isOpen_univ hF.contMDiffOn (0, 1) (0, Complex.I)))
  refine (continuous_parametric_integral_of_continuous (μ := volume) hg
    hψc.isCompact).congr fun p ↦ ?_
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    simp [image_eq_zero_of_notMem_tsupport hz]

variable [IsManifold I ∞ Y]

variable [I.Boundaryless] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- *The averaging identity for a submersive family of discs in a manifold.* Let {lean}`F` be a
family of discs in a boundaryless manifold {lean}`Y`, smooth and submersive on
$`\Omega \subseteq X \times \mathbb{C}`, and {lean}`φ` a density on {lean}`Ω`. There are finitely
many points $`y` of {lean}`Y` and smooth compactly supported functions $`\xi_{y, s}` on the targets
of the preferred charts at $`y`, depending only on {lean}`F` and {lean}`φ`, such that for every
continuous two-form $`\Theta` on {lean}`Y`, with $`\Theta_y` its reading in the chart at $`y` and
$`b` the basis {lean}`Module.finBasis ℝ E` of the model space,

$`\int \varphi(x) \Theta(F(x))(\partial_s F(x), \partial_t F(x)) \, d\mu(x) = \sum_y \sum_s \int \xi_{y, s}(v) \Theta_y(v)(b(s(0)), b(s(1))) \, d\nu(v)`.
-/
theorem exists_forall_integral_mul_apply_mfderiv_eq_sum_integral_mul_inChartAt
    (μ : Measure (X × ℂ)) [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
    (hF : ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ F Ω)
    (hsurj : ∀ x ∈ Ω, Surjective (mfderiv 𝓘(ℝ, X × ℂ) I F x)) (φ : 𝓓(Ω, ℝ)) :
    ∃ (t : Finset Y) (ξ : t → (Fin 2 → Fin (Module.finrank ℝ E)) → E → ℝ),
      (∀ y s, ContDiff ℝ ∞ (ξ y s) ∧ HasCompactSupport (ξ y s) ∧
        tsupport (ξ y s) ⊆ (extChartAt I (y : Y)).target) ∧
      ∀ Θ : RoughForm I Y ℝ 2, IsSmoothForm I 0 Θ →
        ∫ x, φ x * Θ (F x)
          ![mfderiv 𝓘(ℝ, X × ℂ) I F x (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F x (0, Complex.I)] ∂μ =
          ∑ y, ∑ s, ∫ v, ξ y s v *
            Θ.inChartAt y v (fun i ↦ Module.finBasis ℝ E (s i)) ∂ν := by
  classical
  -- The parts `Ω_y` of `Ω` mapped into chart sources, and the chart targets `Ω'_y`.
  let Ωc (y : Y) : Opens (X × ℂ) :=
    ⟨_, hF.continuousOn.isOpen_inter_preimage Ω.isOpen (isOpen_extChartAt_source (I := I) y)⟩
  let Ω' (y : Y) : Opens E := ⟨(extChartAt I y).target, isOpen_extChartAt_target (I := I) y⟩
  have hG (y : Y) : ContDiffOn ℝ ∞ (extChartAt I y ∘ F) (Ωc y) :=
    (hF.mono inter_subset_left).contDiffOn_extChartAt_comp fun x hx ↦ hx.2
  have hGΩ (y : Y) : MapsTo (extChartAt I y ∘ F) (Ωc y) (Ω' y) :=
    fun x hx ↦ (extChartAt I y).map_source hx.2
  have hGs (y : Y) : ∀ x ∈ Ωc y, Surjective (fderiv ℝ (extChartAt I y ∘ F) x) := fun x hx ↦ by
    have h := (isRegularPoint_iff_surjective_fderiv_extChartAt (x₀ := x)
      ((hF.mdifferentiableOn (by simp)).mdifferentiableAt (Ω.isOpen.mem_nhds hx.1))
      (mem_chart_source _ x) (by rw [← extChartAt_source (I := I)]; exact hx.2)).1
      (isRegularPoint_iff.2 (hsurj x hx.1))
    simpa [extChartAt_model_space_eq_id] using h
  -- Split `φ` subordinately to the cover of its support by the `Ω_y`.
  obtain ⟨t, φs, hφs, hsum, -⟩ := φ.exists_sum_subordinate (fun y ↦ (Ωc y : Set (X × ℂ)))
    (fun y ↦ (Ωc y).isOpen)
    fun x hx ↦ mem_iUnion.2 ⟨F x, φ.tsupport_subset hx, mem_extChartAt_source (F x)⟩
  let φc (y : t) : 𝓓(Ωc y, ℝ) :=
    ⟨φs y, (φs y).contDiff, (φs y).hasCompactSupport, hφs y⟩
  let ξ (y : t) (s : Fin 2 → Fin (Module.finrank ℝ E)) : 𝓓(Ω' y, ℝ) :=
    discFamilyMollification μ ν (extChartAt I (y : Y) ∘ F) (Module.finBasis ℝ E) (hG y) (hGΩ y)
      (hGs y) (φc y) s
  refine ⟨t, fun y s ↦ ξ y s, fun y s ↦ ⟨(ξ y s).contDiff, (ξ y s).hasCompactSupport,
    (ξ y s).tsupport_subset⟩, fun Θ hΘ ↦ ?_⟩
  have hc := hΘ.continuousOn_apply_mfderiv Ω.isOpen (hF.of_le (by simp)) (0, 1) (0, Complex.I)
  -- Each piece is the averaged pairing of the flat family `e_y ∘ F` with `Θ` read in the chart.
  have hpiece (y : t) : ∫ x, φs y x * Θ (F x)
      ![mfderiv 𝓘(ℝ, X × ℂ) I F x (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F x (0, Complex.I)] ∂μ =
      ∑ s, ∫ v, ξ y s v * Θ.inChartAt y v (fun i ↦ Module.finBasis ℝ E (s i)) ∂ν := by
    rw [← integral_mul_comp_eq_sum_integral_discFamilyMollification_mul (hF := hG y)
      (hFΩ := hGΩ y) (hsurj := hGs y) (Module.finBasis ℝ E)
      (hΘ.continuousOn_inChartAt (y : Y)) (φc y)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ωc y
    · simp only [φc, coe_mk]
      rw [apply_mfderiv_eq_inChartAt Θ y (hF.continuousOn.continuousAt (Ω.isOpen.mem_nhds hx.1))
        hx.2]
      rfl
    · have hx' : x ∉ tsupport (φs y) := fun h ↦ hx (hφs y h)
      simp [φc, image_eq_zero_of_notMem_tsupport hx']
  have hint (y : t) : Integrable (fun x ↦ φs y x * Θ (F x)
      ![mfderiv 𝓘(ℝ, X × ℂ) I F x (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F x (0, Complex.I)]) μ := by
    simpa only [smul_eq_mul] using
      (φs y).integrable_smul_of_continuousOn (μ := μ) hc (φs y).tsupport_subset
  rw [← Finset.sum_congr rfl fun y _ ↦ hpiece y, ← integral_finsetSum _ fun y _ ↦ hint y]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [← Finset.sum_mul, ← sum_apply, hsum]

/-- *Stabilization of quantized pairings of a submersive family of discs in a manifold.* Let
{lean}`F` be a family of discs in a boundaryless manifold {lean}`Y`, smooth and submersive on
$`\Omega \subseteq X \times \mathbb{C}`, with a weight {lean}`ρ` of integral one on an open set
{lean}`U` of parameters and a cutoff {lean}`ψ` on an open set $`O \subseteq \mathbb{C}`,
$`U \times O \subseteq \Omega`. Let $`\Theta_k` be continuous two-forms on {lean}`Y` whose readings
in every preferred chart converge as distributions on the chart target. Suppose that eventually
along {lean}`l` the smoothed pairings
$`\int \psi(z) \Theta_k(F(p, z))(\partial_s F, \partial_t F) \, dz` take one value $`c_k` for all
$`p` in the support of {lean}`ρ`, and that $`c_k` is an integer multiple of a fixed {lean}`a`. Then
$`c_k` is eventually one fixed multiple of {lean}`a`. -/
theorem exists_int_eventually_eq_mul_of_contMDiffOn_of_surjective_mfderiv {ι : Type*} {l : Filter ι}
    {μX : Measure X} [μX.IsAddHaarMeasure] {ν : Measure E} [ν.IsAddHaarMeasure]
    (hF : ContMDiffOn 𝓘(ℝ, X × ℂ) I ∞ F Ω)
    (hsurj : ∀ x ∈ Ω, Surjective (mfderiv 𝓘(ℝ, X × ℂ) I F x))
    {Θ : ι → RoughForm I Y ℝ 2} (hΘ : ∀ k, IsSmoothForm I 0 (Θ k))
    (hlim : ∀ (y : Y) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E,
        ∃ L, Tendsto (fun k ↦ ∫ v, φ v * (Θ k).inChartAt y v m ∂ν) l (𝓝 L))
    {U : Opens X} {O : Opens ℂ} (hUO : (U : Set X) ×ˢ (O : Set ℂ) ⊆ Ω) (ρ : 𝓓(U, ℝ))
    (ψ : 𝓓(O, ℝ)) (hρ₁ : ∫ p, ρ p ∂μX = 1) {c : ι → ℝ}
    (hc : ∀ᶠ k in l, ∀ p ∈ tsupport ρ, ∫ z : ℂ, ψ z * Θ k (F (p, z))
      ![mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, 1), mfderiv 𝓘(ℝ, X × ℂ) I F (p, z) (0, Complex.I)] =
        c k)
    {a : ℝ} (hint : ∀ᶠ k in l, ∃ n : ℤ, c k = a * n) :
    ∃ n : ℤ, ∀ᶠ k in l, c k = a * n := by
  obtain ⟨t, ξ, hξ, hav⟩ := exists_forall_integral_mul_apply_mfderiv_eq_sum_integral_mul_inChartAt
    (μX.prod volume) ν hF hsurj (prodSMulCLM ψ hUO ρ)
  -- Eventually `cₖ` is the averaged pairing, hence a pairing of `Θₖ` with the fixed `ξ`.
  have hck : ∀ᶠ k in l, ∑ y, ∑ s, ∫ v, ξ y s v *
      (Θ k).inChartAt y v (fun i ↦ Module.finBasis ℝ E (s i)) ∂ν = c k := by
    filter_upwards [hc] with k hk
    rw [← hav (Θ k) (hΘ k)]
    exact integral_prodSMulCLM_mul_eq_of_forall_eq ((hΘ k).continuousOn_apply_mfderiv Ω.isOpen
      (hF.of_le (by simp)) (0, 1) (0, Complex.I)) hUO ρ ψ hρ₁ hk
  have hconv : Tendsto c l (𝓝 (∑ y : t, ∑ s, limUnder l fun k ↦ ∫ v, ξ y s v *
      (Θ k).inChartAt y v (fun i ↦ Module.finBasis ℝ E (s i)) ∂ν)) :=
    (tendsto_finsetSum _ fun y _ ↦ tendsto_finsetSum _ fun s _ ↦ tendsto_nhds_limUnder
      (hlim y.val (ξ y s) (hξ y s).1 (hξ y s).2.1 (hξ y s).2.2 _)).congr' hck
  exact hconv.exists_eventually_eq_mul_intCast hint

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E]
  [BorelSpace E] in
/-- *Discs moved by flows form a smooth family.* Flowing a smooth disc {lean}`σ` in a
finite-dimensional boundaryless Hausdorff manifold {lean}`Y` along finitely many smooth vector
fields {lean}`V`, all vanishing outside one compact set, gives a smooth family of discs
$`(t, z) \mapsto \varphi^V_t(\sigma(z))` ({name}`TauCeti.orderedFlowOf`). -/
theorem contMDiff_orderedFlowOf_comp [T2Space Y] {σ : ℂ → Y} (hσ : ContMDiff 𝓘(ℝ, ℂ) I ∞ σ)
    {d : ℕ} {V : Fin d → (y : Y) → TangentSpace I y} {C : Set Y} (hC : IsCompact C)
    (hV : ∀ i, ContMDiff I I.tangent ∞ fun y ↦ (⟨y, V i y⟩ : TangentBundle I Y))
    (hVC : ∀ i, ∀ y ∉ C, V i y = 0) :
    ContMDiff 𝓘(ℝ, (Fin d → ℝ) × ℂ) I ∞ fun p : (Fin d → ℝ) × ℂ ↦ orderedFlowOf V p.1 (σ p.2) := by
  have hc : ∀ i, IsCompleteVectorField (V i) := fun i ↦
    isCompleteVectorField_of_isCompact_of_eq_zero_off ((hV i).of_le (by simp)) hC (hVC i)
  have h : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) I ∞
      fun p : (Fin d → ℝ) × ℂ ↦ orderedFlowOf V p.1 (σ p.2) :=
    (contMDiff_orderedFlowOf_uncurry le_top hV hc).comp
      (contMDiff_fst.prodMk (hσ.comp contMDiff_snd))
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- *Stabilization of quantized pairings of a disc moved by flows.* Let {lean}`σ` be a smooth disc
in a finite-dimensional boundaryless Hausdorff manifold {lean}`Y` and {lean}`ψ` a smooth compactly
supported cutoff on $`\mathbb{C}`. There are finitely many smooth vector fields $`V`, all vanishing
outside one compact set, such that for every neighbourhood $`S` of $`0` in their times, the discs
$`\sigma_t = \varphi^V_t \circ \sigma` obtained by flowing {lean}`σ` along them
({name}`TauCeti.orderedFlowOf`), $`t \in S`, have the following property. Let $`\Theta_k` be
continuous two-forms on {lean}`Y` whose readings in every preferred chart converge as distributions
on the chart target. If, eventually along $`l`, the smoothed pairings
$`\int \psi(z) \Theta_k(\sigma_t(z))(\partial_s \sigma_t, \partial_t \sigma_t) \, dz` take one value
$`c_k` for all $`t \in S`, and $`c_k` is an integer multiple of a fixed $`a`, then $`c_k` is
eventually one fixed multiple of $`a`. Here $`\partial_s \sigma_t(z)` and $`\partial_t \sigma_t(z)`
are the derivatives of the family $`(t, z) \mapsto \sigma_t z` at $`(t, z)` along $`(0, 1)` and
$`(0, i)`. -/
theorem exists_forall_exists_int_eventually_eq_mul_of_orderedFlowOf [T2Space Y] {σ : ℂ → Y}
    (hσ : ContMDiff 𝓘(ℝ, ℂ) I ∞ σ) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ (d : ℕ) (V : Fin d → (y : Y) → TangentSpace I y) (C : Set Y),
      IsCompact C ∧ (∀ i, ContMDiff I I.tangent ∞ fun y ↦ (⟨y, V i y⟩ : TangentBundle I Y)) ∧
      (∀ i, ∀ y ∉ C, V i y = 0) ∧
      ∀ {S : Set (Fin d → ℝ)}, S ∈ 𝓝 0 →
        ∀ {ι : Type*} {l : Filter ι} {ν : Measure E} [ν.IsAddHaarMeasure]
        {Θ : ι → RoughForm I Y ℝ 2}, (∀ k, IsSmoothForm I 0 (Θ k)) →
        (∀ (y : Y) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ (extChartAt I y).target → ∀ m : Fin 2 → E,
            ∃ L, Tendsto (fun k ↦ ∫ v, φ v * (Θ k).inChartAt y v m ∂ν) l (𝓝 L)) →
        ∀ {c : ι → ℝ} {a : ℝ}, (∀ᶠ k in l, ∀ t ∈ S, ∫ z : ℂ, ψ z * Θ k (orderedFlowOf V t (σ z))
          ![mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I (fun p ↦ orderedFlowOf V p.1 (σ p.2)) (t, z) (0, 1),
            mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I (fun p ↦ orderedFlowOf V p.1 (σ p.2)) (t, z)
              (0, Complex.I)] = c k) →
        (∀ᶠ k in l, ∃ n : ℤ, c k = a * n) → ∃ n : ℤ, ∀ᶠ k in l, c k = a * n := by
  -- Fields spanning the tangent spaces along `σ (supp ψ)` give a family submersive there.
  obtain ⟨d, V, C, hC, -, hV, hVC, hsub⟩ :=
    exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp (I := I)
      (hψc.isCompact.image hσ.continuous) isOpen_univ (subset_univ _) hσ
  set F : (Fin d → ℝ) × ℂ → Y := fun p ↦ orderedFlowOf V p.1 (σ p.2)
  have hF : ContMDiff 𝓘(ℝ, (Fin d → ℝ) × ℂ) I ∞ F := contMDiff_orderedFlowOf_comp hσ hC hV hVC
  -- The open set where the family is a submersion contains `{0} × supp ψ`.
  let Ω : Opens ((Fin d → ℝ) × ℂ) :=
    ⟨interior {p | Manifold.IsSubmersionAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) I ∞ F p}, isOpen_interior⟩
  have hΩ : ({0} : Set (Fin d → ℝ)) ×ˢ tsupport ψ ⊆ Ω := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    obtain rfl : t = 0 := ht
    exact mem_interior_iff_mem_nhds.2 (hsub z (mem_image_of_mem σ hz))
  have hsurj : ∀ x ∈ Ω, Surjective (mfderiv 𝓘(ℝ, (Fin d → ℝ) × ℂ) I F x) := by
    intro x hx
    have h := (interior_subset hx : Manifold.IsSubmersionAt (𝓘(ℝ, Fin d → ℝ).prod 𝓘(ℝ, ℂ)) I ∞ F x)
      |>.surjective_mfderiv (by simp)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  obtain ⟨U, O, hU, hO, h0U, hψO, hUO⟩ :=
    generalized_tube_lemma isCompact_singleton hψc.isCompact Ω.isOpen hΩ
  let ψ' : 𝓓(⟨O, hO⟩, ℝ) := ⟨ψ, hψ, hψc, hψO⟩
  refine ⟨d, V, C, hC, hV, hVC, ?_⟩
  intro S hS ι l ν _ Θ hΘ hlim c a hcS hint
  -- A weight of integral one supported in `U ∩ S`.
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (hU.mem_nhds (h0U (mem_singleton 0))) hS)
  let β : ContDiffBump (0 : Fin d → ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ : 𝓓(⟨U, hU⟩, ℝ) := ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed,
    by rw [β.tsupport_normed_eq]; exact hrU.trans inter_subset_left⟩
  have hρS : ∀ p ∈ tsupport ρ, p ∈ S := fun p hp ↦
    (hrU ((β.tsupport_normed_eq (μ := volume)).subset hp)).2
  exact exists_int_eventually_eq_mul_of_contMDiffOn_of_surjective_mfderiv (μX := volume) (ν := ν)
    (hF.contMDiffOn (s := Ω)) hsurj hΘ hlim hUO ρ ψ' β.integral_normed
    (hcS.mono fun k hk p hp ↦ hk p (hρS p hp)) hint

end TauCeti
