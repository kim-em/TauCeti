/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Homotopy
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.LevelFlow
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomology transport between reduced spaces does not depend on the level homotopy

Let a compact Lie group $`G` act smoothly on a manifold $`M` with a $`G`-invariant moment map
$`\mu : M \to \mathfrak{g}^*` for the fundamental vector fields of a two-form $`\sigma`,
$`\iota_{\xi_M} \sigma = d \mu_{\xi}`, proper when read in a basis of $`\mathfrak{g}`, and let
$`c_0, c_1 \in \mathfrak{g}^*` be joined by a segment of regular values. Let $`G` act freely and
properly on manifolds $`P_0` and $`P_1`, where $`P_1` presents the level $`\mu^{-1}(c_1)` through a
$`G`-equivariant smooth embedding $`i_1 : P_1 \to M`.

The Duistermaat–Heckman comparison of the reduced spaces $`P_0 / G` and $`P_1 / G`
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.DuistermaatHeckman.ReducedSpace")}`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_mk_eq_add_of_isConnectionForm`)
runs through a _level transport_: a $`G`-equivariant diffeomorphism $`e : P_0 \simeq P_1` together
with a smooth $`G`-equivariant homotopy $`\Phi : P_0 \times [0, 1] \to M` from a map $`P_0 \to M` to
$`i_1 \circ e`, along which $`\mu` moves linearly from $`c_0` to $`c_1`,
$`\mu (\Phi (p, t)) = c_0 + t (c_1 - c_0)`. Such a transport exists
({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`) but is a
choice. This file proves that the induced identification in cohomology is not: two level transports
$`(e, \Phi)` and $`(e', \Phi')` whose homotopies start at the same map induce the same isomorphism

$`\Theta_e^* = \Theta_{e'}^* : H^k(P_1 / G) \simeq H^k(P_0 / G)`

in every degree $`k`, where $`\Theta_e : P_0 / G \simeq P_1 / G` is the diffeomorphism of reduced
spaces induced by $`e`
({forward}`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq`). So
the real cohomology transport between the reduced spaces over a segment of regular values, the
Gauss–Manin transport of the Duistermaat–Heckman theorem, is well defined, and the variation
$`\Theta^* [\omega_1] = [\omega_0] + [F]` holds for it whichever level transport computes it.

The proof pushes every level homotopy into the level $`\mu^{-1}(c_1)`. Let $`\psi` be a smooth
$`G`-equivariant flow moving the levels over the segment along it at unit speed
({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_flow_apply_eq_add_smul`). Since
$`\Phi (p, t)` lies over $`c_0 + t (c_1 - c_0)`, the point $`\psi_{1 - t} (\Phi (p, t))` lies over
$`c_1`, so it is $`i_1 (L (p, t))` for a unique $`L (p, t) \in P_1`. The map
$`L : P_0 \times [0, 1] \to P_1` is smooth, because $`i_1` is a smooth embedding, and
$`G`-equivariant, and it joins the map $`p \mapsto i_1^{-1} (\psi_1 (\Phi (p, 0)))`, which depends
only on the starting map of $`\Phi`, to $`e`. A diffeomorphism of orbit spaces induced by an
equivariant diffeomorphism acts on de Rham cohomology as the map induced by any equivariant map
equivariantly homotopic to it
({name}`ProperSMul.deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy`),
so $`\Theta_e^*` and $`\Theta_{e'}^*` both equal the map induced by this common starting map.

Neither closedness nor nondegeneracy of $`\sigma`, nor compactness of $`M`, is used, and the
presentation of the level $`\mu^{-1}(c_0)` plays no role beyond the common starting map of the two
homotopies.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq`:
  two level transports with the same starting map induce the same isomorphism between the de Rham
  cohomology groups of the reduced spaces.

## References

* J. J. Duistermaat and G. J. Heckman, *On the variation in the cohomology of the symplectic form
  of the reduced phase space*, Inventiones Mathematicae 69 (1982), 259–268, Section 2.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30.3.
-/

public section

open Set Function ProperSMul
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothTwoForm

namespace IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]
  {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)} {c₀ c₁ : Module.Dual ℝ (GroupLieAlgebra I G)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {P₀ : Type*} [TopologicalSpace P₀] [ChartedSpace H' P₀] [MulAction G P₀]
  {P₁ : Type*} [TopologicalSpace P₁] [ChartedSpace H' P₁] [MulAction G P₁]

/-- Pushing a level homotopy {lean}`Ψ` into the level over {lean}`c₁` by a flow {lean}`ψ` that moves
the levels over the segment at unit speed, $`(p, t) \mapsto \psi_{1 - t} (\Psi (p, t))`, and lifting
the result through the embedding {lean}`i₁` gives a smooth equivariant homotopy in {lean}`P₁` from
the lift of $`\psi_1 \circ \Psi (\cdot, 0)` to the end map {lean}`f`. -/
private theorem exists_lift_flow_comp_homotopy {ψ : Flow ℝ M}
    (hψ : ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M ↦ ψ p.1 p.2))
    (hψμ : ∀ x {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → μ x = c₀ + s • (c₁ - c₀) →
      μ (ψ (t - s) x) = c₀ + t • (c₁ - c₀))
    (hψG : ∀ (g : G) t x, ψ t (g • x) = g • ψ t x) {i₁ : P₁ → M}
    (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁) (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p)
    (hi₁μ : μ ⁻¹' {c₁} ⊆ range i₁) {f : P₀ → P₁} {Ψ : P₀ × Icc (0 : ℝ) 1 → M}
    (hΨ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Ψ)
    (hΨμ : ∀ p t, μ (Ψ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΨG : ∀ (g : G) p t, Ψ (g • p, t) = g • Ψ (p, t)) (hΨ₁ : ∀ p, Ψ (p, 1) = i₁ (f p)) :
    ∃ L : P₀ × Icc (0 : ℝ) 1 → P₁, ContMDiff (I'.prod (𝓡∂ 1)) I' ∞ L ∧
      (∀ (g : G) p t, L (g • p, t) = g • L (p, t)) ∧
      (∀ p, i₁ (L (p, 0)) = ψ 1 (Ψ (p, 0))) ∧ ∀ p, L (p, 1) = f p := by
  have hmem (q : P₀ × Icc (0 : ℝ) 1) : ψ (1 - q.2) (Ψ q) ∈ range i₁ := by
    refine hi₁μ ?_
    rw [mem_preimage, mem_singleton_iff]
    simpa using hψμ (Ψ q) q.2.property (t := 1) (by simp) (hΨμ q.1 q.2)
  choose L hL using hmem
  have hL' : i₁ ∘ L = fun q ↦ ψ (1 - q.2) (Ψ q) := funext hL
  refine ⟨L, ?_, fun g p t ↦ hi₁.isEmbedding.injective ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [hi₁.contMDiff_iff_comp, hL']
    exact hψ.comp ((contMDiff_const.sub (contMDiff_subtypeVal_Icc.comp contMDiff_snd)).prodMk hΨ)
  · rw [hL, hi₁G, hL, hΨG, hψG]
  · simp [hL]
  · refine hi₁.isEmbedding.injective ?_
    simp [hL, hΨ₁]

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G] [CompactSpace G] [T2Space G]
  [FiniteDimensional ℝ F] [IsManifold J ∞ M] [T2Space M] [BoundarylessManifold J M]
  [SigmaCompactSpace M] [ContMDiffSMul I J ∞ G M] {σ : SmoothTwoForm J M}
  [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [IsManifold I' ∞ P₀] [ContMDiffSMul I I' ∞ G P₀] [ProperSMul G P₀] [IsCancelSMul G P₀]
  [IsManifold I' ∞ P₁] [ContMDiffSMul I I' ∞ G P₁] [ProperSMul G P₁] [IsCancelSMul G P₁]

/-- *The Gauss–Manin transport between reduced spaces is well defined.* Let a compact Lie group
{lean}`G` act smoothly on {lean}`M` with a {lean}`G`-invariant moment map {lean}`μ`, proper when
read in a basis {lean}`b` of $`\mathfrak{g}`, and let $`d\mu_x` be surjective wherever $`\mu x` lies
on the segment from {lean}`c₀` to {lean}`c₁`. Let {lean}`G` act freely and properly on {lean}`P₀`
and {lean}`P₁`, and let $`i_1 : P_1 \to M` be a {lean}`G`-equivariant smooth embedding whose image
contains the level $`\mu^{-1}(c_1)`.

Let $`e, e' : P_0 \simeq P_1` be {lean}`G`-equivariant diffeomorphisms, and let
$`\Phi, \Phi' : P_0 \times [0, 1] \to M` be smooth {lean}`G`-equivariant homotopies along which
{lean}`μ` moves linearly from {lean}`c₀` to {lean}`c₁`, starting at the same map,
$`\Phi (p, 0) = \Phi' (p, 0)`, and ending at $`\Phi (p, 1) = i_1 (e p)` and
$`\Phi' (p, 1) = i_1 (e' p)`, as given by
{name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_equivariant_diffeomorph_and_homotopy`. Then the
diffeomorphisms $`P_0 / G \simeq P_1 / G` of reduced spaces induced by {lean}`e` and {lean}`e'`
induce the same isomorphism on de Rham cohomology in every degree. -/
theorem equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G J M) μ)
    (hμG : ∀ (g : G) x, μ (g • x) = μ x) {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (hμp : IsProperMap fun x i ↦ μ x (b i))
    (hreg : ∀ x, μ x ∈ segment ℝ c₀ c₁ → Surjective (h.differential x))
    {i₁ : P₁ → M} (hi₁ : Manifold.IsSmoothEmbedding I' J ∞ i₁)
    (hi₁G : ∀ (g : G) p, i₁ (g • p) = g • i₁ p) (hi₁μ : μ ⁻¹' {c₁} ⊆ range i₁)
    (e e' : P₀ ≃ₘ⟮I', I'⟯ P₁) (he : ∀ (g : G) p, e (g • p) = g • e p)
    (he' : ∀ (g : G) p, e' (g • p) = g • e' p) {Φ Φ' : P₀ × Icc (0 : ℝ) 1 → M}
    (hΦ : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ) (hΦ' : ContMDiff (I'.prod (𝓡∂ 1)) J ∞ Φ')
    (hΦμ : ∀ p t, μ (Φ (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦ'μ : ∀ p t, μ (Φ' (p, t)) = c₀ + (t : ℝ) • (c₁ - c₀))
    (hΦG : ∀ (g : G) p t, Φ (g • p, t) = g • Φ (p, t))
    (hΦ'G : ∀ (g : G) p t, Φ' (g • p, t) = g • Φ' (p, t)) (hΦ₀ : ∀ p, Φ' (p, 0) = Φ (p, 0))
    (hΦ₁ : ∀ p, Φ (p, 1) = i₁ (e p)) (hΦ'₁ : ∀ p, Φ' (p, 1) = i₁ (e' p)) (k : ℕ) :
    letI := orbitRelQuotientChartedSpace I G I' P₀
    letI := orbitRelQuotientChartedSpace I G I' P₁
    deRhamCohomology.equivOfDiffeomorph
        (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e he) k =
      deRhamCohomology.equivOfDiffeomorph
        (orbitRelQuotientDiffeomorph I I le_rfl (MulEquiv.refl G) e' he') k := by
  let _ := orbitRelQuotientChartedSpace I G I' P₀
  let _ := orbitRelQuotientChartedSpace I G I' P₁
  obtain ⟨ψ, hψ, hψμ, hψG⟩ := h.exists_equivariant_flow_apply_eq_add_smul hμG b hμp hreg
  obtain ⟨L, hL, hLG, hL₀, hL₁⟩ :=
    exists_lift_flow_comp_homotopy hψ hψμ hψG hi₁ hi₁G hi₁μ hΦ hΦμ hΦG hΦ₁
  obtain ⟨L', hL', hL'G, hL'₀, hL'₁⟩ :=
    exists_lift_flow_comp_homotopy hψ hψμ hψG hi₁ hi₁G hi₁μ hΦ' hΦ'μ hΦ'G hΦ'₁
  -- Both homotopies start at `f₀ := L (·, 0)`: `L' (·, 0)` agrees with it because `i₁` is
  -- injective and `Φ`, `Φ'` start at the same map.
  let f₀ : P₀ →ₑ[MulEquiv.refl G] P₁ := ⟨fun p ↦ L (p, 0), fun g p ↦ hLG g p 0⟩
  have hf₀ : ContMDiff I' I' ∞ f₀ := hL.comp (contMDiff_id.prodMk contMDiff_const)
  have hL'L (p : P₀) : L' (p, 0) = L (p, 0) :=
    hi₁.isEmbedding.injective (by rw [hL'₀, hΦ₀, hL₀])
  refine LinearEquiv.toLinearMap_injective ?_
  rw [deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy
      (I := I) (I₂ := I) _ e he hf₀ hL hLG (fun _ ↦ rfl) hL₁ k,
    deRhamCohomology_equivOfDiffeomorph_orbitRelQuotientDiffeomorph_eq_map_of_homotopy
      (I := I) (I₂ := I) _ e' he' hf₀ hL' hL'G hL'L hL'₁ k]

end IsMomentMap

end SmoothTwoForm

end TauCeti
