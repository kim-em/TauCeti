/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.LinearEstimate
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.PhysicalScale
import TauCeti.Analysis.PDE.Vortex.FramedGauge.WindowBound
import scripts.DocRoles

set_option doc.verso true

/-!
# The physical section at moving vortex families

Near a pseudoholomorphic curve, Taubes's approximate Seiberg–Witten solutions in a flat chart
$`V = \mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}` are moving families of plane
vortices: for a family $`\Phi : \mathbb{C} \times \mathbb{C} \to \mathbb{R}^4` of plane fields over
the base, the pair at scale $`h = (2r)^{-1/2}`
({name}`TauCeti.SeibergWitten.scaledFamilyConnection`,
{name}`TauCeti.SeibergWitten.scaledFamilySpinor`) has at $`y` the connection
$`h^{-1} (\Phi_0 e^2 + \Phi_1 e^3)` and the spinor $`\alpha_{\Phi} u_0`, read at the vortex
coordinates $`(w(y), z(y) / h)`. The linear estimate and the mapping property of Taubes's physical
section in the rescaled norms
({name}`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDeformation_le`,
{name}`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_le`) hold at
every pair $`(b, \chi)` that varies on the scale $`h`:

$`h^{i+1} \|D^i b\| \le M`, $`h^i \|D^i \chi\| \le M` for $`i \le k`.

The pair at scale $`h \in (0, 1]` of a family with derivatives bounded by $`B` through order $`k`
varies on the scale $`h`, with $`M` depending only on $`B`, $`u_0` and the frame
({name}`TauCeti.SeibergWitten.exists_pow_mul_norm_iteratedFDeriv_scaledFamily_le`, next to the
definitions of the pair). This file supplies these estimates at moving vortex families.

*The physical section at a moving family.* Consequently the linear part of the physical section at
the pair of $`\Phi` is bounded from $`E_{r,k+1}` to $`F_{r,k}`, and the section maps $`E_{r,k+1}`
into $`F_{r,k}` with linear and quadratic bounds, with constants depending only on $`k`, $`B`,
$`u_0` and the frame
({forward}`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDeformation_scaledFamily_le`,
{forward}`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_sub_le`).
For the moving normalized vortices $`(w, z) \mapsto y_{\sigma w}(z)`, whose divisor coefficients
$`\sigma` stay in a bounded set and have bounded derivatives, the family has bounded derivatives
({name}`TauCeti.Vortex.exists_norm_iteratedFDeriv_normalizedVortex_comp_le`), so the mapping
property holds there uniformly in $`h` (
{forward (full := TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_normalizedVortex_sub_le)}`exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_normalizedVortex_sub_le`).

The statements are in a flat chart; the curvature of the normal tube, the background connection
and the cutoffs, which enter the section on a four-manifold, are not treated here.

## Main results

* {forward}`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatDeformation_scaledFamily_le`:
  the linear estimate of the physical section at a moving family.
* {forward}`TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_sub_le`,
  
  {forward (full := TauCeti.SeibergWitten.exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_normalizedVortex_sub_le)}`exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_normalizedVortex_sub_le`:
  the mapping property of the physical section at a moving family and at moving normalized vortices.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower MeasureTheory CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} (e : OrthonormalBasis (Fin 4) ℝ V)

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### The physical section at a moving family -/

section PhysicalSection

variable [FiniteDimensional ℂ W] [Fact (finrank ℝ V = 4)] [MeasurableSpace V] [BorelSpace V]
  (hkl : 2 + 2 = finrank ℝ V)

variable (o ρ) in
/-- *The linear estimate at a moving family.* Let $`\Phi` be a family of plane fields over the base
with derivatives bounded by {lean}`B` through order {lean}`k`, and $`(b, \chi)` its pair at scale
$`h \in (0, 1]`. For increments $`(b', \zeta)` of class $`C^{k+1}` with square-integrable
derivatives through order $`k + 1`, the linear part of Taubes's physical section at $`(b, \chi)`
satisfies

$`\|(d_0^*(h^2 b', \zeta), F'_\chi(h^2 b', \zeta), h D'_{(b, \chi)}(b', \zeta))\|_{F_{r,k}} \le C \|(b', \zeta)\|_{E_{r,k+1}}`,

with $`C` depending on {lean}`k`, {lean}`B`, {lean}`u₀` and the frame, but not on $`h`, $`\Phi` or
the increments. -/
theorem exists_sqrt_rescaledTargetNormSq_flatDeformation_scaledFamily_le
    (u₀ : positiveHalfSpinors o ρ) (k : ℕ) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ k Φ → (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) →
      ∀ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦
        (flatDeformationGauge e (h ^ 2 • b') (scaledFamilySpinor e u₀ h Φ) ζ y,
          flatDeformationCurvature o ρ hkl (h ^ 2 • b') (scaledFamilySpinor e u₀ h Φ) ζ y,
          (h : ℂ) • flatDeformationDirac e (scaledFamilyConnection e h Φ) b'
            (scaledFamilySpinor e u₀ h Φ) ζ y)) 2) ∧
        √(rescaledTargetNormSq (k + 1) h fun y ↦
            (flatDeformationGauge e (h ^ 2 • b') (scaledFamilySpinor e u₀ h Φ) ζ y,
              flatDeformationCurvature o ρ hkl (h ^ 2 • b') (scaledFamilySpinor e u₀ h Φ) ζ y,
              (h : ℂ) • flatDeformationDirac e (scaledFamilyConnection e h Φ) b'
                (scaledFamilySpinor e u₀ h Φ) ζ y)) ≤
          C * √(rescaledFieldNormSq (k + 1) h b' ζ) := by
  obtain ⟨M, hM⟩ := exists_pow_mul_norm_iteratedFDeriv_scaledFamily_le e u₀ k B
  obtain ⟨C, hC, hL⟩ := exists_sqrt_rescaledTargetNormSq_flatDeformation_le o ρ e hkl k M
  exact ⟨C, hC, fun h hh hh₁ Φ hΦ hB b' ζ ↦ hL h hh _ b' _ ζ (contDiff_scaledFamilyConnection e hΦ)
    (contDiff_scaledFamilySpinor e hh.ne' u₀ hΦ) (hM h hh hh₁ Φ hΦ hB).1 (hM h hh hh₁ Φ hΦ hB).2⟩

variable (o ρ) in
/-- *The physical section at a moving family maps $`E_{r,k+1}` into $`F_{r,k}`.* Let $`k \ge 3`, let
$`\Phi` be a family of plane fields over the base with derivatives bounded by {lean}`B` through
order {lean}`k`, and $`(b, \chi)` its pair at scale $`h \in (0, 1]`. For increments $`(b', \zeta)`
of class $`C^{k+1}` with square-integrable derivatives through order $`k + 1`, Taubes's physical
section $`S` at $`(b, \chi)` satisfies

$`\|S(b', \zeta) - S(0, 0)\|_{F_{r,k}} \le C \|(b', \zeta)\|_{E_{r,k+1}} + (C / h^2) \|(b', \zeta)\|^2_{E_{r,k+1}}`,

with $`C` depending on {lean}`k`, {lean}`B`, {lean}`u₀` and the frame, but not on $`h`, $`\Phi`, the
forms $`\omega`, $`\eta` or the increments, and the derivatives of $`S(b', \zeta) - S(0, 0)` through
order {lean}`k` are square integrable. -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_sub_le
    (u₀ : positiveHalfSpinors o ρ) {k : ℕ} (hk : 2 < k) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (ω η : ⋀[ℝ]^2 V)
      (Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)), ContDiff ℝ k Φ →
      (∀ i ≤ k, ∀ p, ‖iteratedFDeriv ℝ i Φ p‖ ≤ B) →
      ∀ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦
        flatPhysicalSection o ρ e hkl h ω η (scaledFamilyConnection e h Φ)
            (scaledFamilySpinor e u₀ h Φ) b' ζ y -
          flatPhysicalSection o ρ e hkl h ω η (scaledFamilyConnection e h Φ)
            (scaledFamilySpinor e u₀ h Φ) 0 0 y) 2) ∧
        √(rescaledTargetNormSq (k + 1) h fun y ↦
            flatPhysicalSection o ρ e hkl h ω η (scaledFamilyConnection e h Φ)
                (scaledFamilySpinor e u₀ h Φ) b' ζ y -
              flatPhysicalSection o ρ e hkl h ω η (scaledFamilyConnection e h Φ)
                (scaledFamilySpinor e u₀ h Φ) 0 0 y) ≤
          C * √(rescaledFieldNormSq (k + 1) h b' ζ) +
            C / h ^ 2 * rescaledFieldNormSq (k + 1) h b' ζ := by
  obtain ⟨M, hM⟩ := exists_pow_mul_norm_iteratedFDeriv_scaledFamily_le e u₀ k B
  obtain ⟨C, hC, hS⟩ := exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_sub_le o ρ e hkl hk M
  exact ⟨C, hC, fun h hh hh₁ ω η Φ hΦ hB b' ζ ↦ hS h hh ω η _ b' _ ζ
    (contDiff_scaledFamilyConnection e hΦ) (contDiff_scaledFamilySpinor e hh.ne' u₀ hΦ)
    (hM h hh hh₁ Φ hΦ hB).1 (hM h hh hh₁ Φ hΦ hB).2⟩

variable (o ρ) in
/-- *The physical section at moving normalized vortices maps $`E_{r,k+1}` into $`F_{r,k}`.* Let
$`m \ge 1` and $`k \ge 3`, let {lean}`S` be a bounded set of divisor coefficients, and let
$`\sigma : \mathbb{C} \to \mathbb{C}^m` be a $`C^k` family of divisor coefficients over the base
with values in {lean}`S` and derivatives of orders $`1` through {lean}`k` bounded by {lean}`B`. Let
$`(b, \chi)` be the pair at scale $`h \in (0, 1]` of the moving normalized vortices
$`(w, z) \mapsto y_{\sigma w}(z)`. For increments $`(b', \zeta)` of class $`C^{k+1}` with
square-integrable derivatives through order $`k + 1`, Taubes's physical section {lean}`S` at
$`(b, \chi)` satisfies

$`\|S(b', \zeta) - S(0, 0)\|_{F_{r,k}} \le C \|(b', \zeta)\|_{E_{r,k+1}} + (C / h^2) \|(b', \zeta)\|^2_{E_{r,k+1}}`,

with $`C` depending on {lean}`m`, {lean}`S`, {lean}`k`, {lean}`B`, {lean}`u₀` and the frame, but not
on $`h`, $`\sigma`, the forms $`\omega`, $`\eta` or the increments, and the derivatives of
$`S(b', \zeta) - S(0, 0)` through order {lean}`k` are square integrable. -/
theorem exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_normalizedVortex_sub_le
    (u₀ : positiveHalfSpinors o ρ) {m : ℕ} (hm : 0 < m) {S : Set (Fin m → ℂ)}
    (hS : Bornology.IsBounded S) {k : ℕ} (hk : 2 < k) (B : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (ω η : ⋀[ℝ]^2 V) (σ : ℂ → Fin m → ℂ),
      ContDiff ℝ k σ → (∀ w, σ w ∈ S) →
      (∀ i, 1 ≤ i → i ≤ k → ∀ w, ‖iteratedFDeriv ℝ i σ w‖ ≤ B) →
      ∀ (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ζ : V → positiveHalfSpinors o ρ),
      ContDiff ℝ (k + 1) b' → ContDiff ℝ (k + 1) ζ →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i b') 2) →
      (∀ i ≤ k + 1, MemLp (iteratedFDeriv ℝ i ζ) 2) →
      (∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦
        flatPhysicalSection o ρ e hkl h ω η
            (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
            (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) b' ζ y -
          flatPhysicalSection o ρ e hkl h ω η
            (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
            (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) 0 0 y) 2) ∧
        √(rescaledTargetNormSq (k + 1) h fun y ↦
            flatPhysicalSection o ρ e hkl h ω η
                (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
                (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) b' ζ y -
              flatPhysicalSection o ρ e hkl h ω η
                (scaledFamilyConnection e h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2)
                (scaledFamilySpinor e u₀ h fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) 0 0 y) ≤
          C * √(rescaledFieldNormSq (k + 1) h b' ζ) +
            C / h ^ 2 * rescaledFieldNormSq (k + 1) h b' ζ := by
  obtain ⟨B', hB'⟩ := Vortex.exists_norm_iteratedFDeriv_normalizedVortex_comp_le hm hS k B
  obtain ⟨C, hC, hS'⟩ :=
    exists_sqrt_rescaledTargetNormSq_flatPhysicalSection_scaledFamily_sub_le o ρ e hkl u₀ hk B'
  exact ⟨C, hC, fun h hh hh₁ ω η σ hσ hσS hσB ↦ hS' h hh hh₁ ω η _
    ((Vortex.contDiff_normalizedVortex_uncurry.of_le (by exact_mod_cast le_top)).comp
      ((hσ.comp contDiff_fst).prodMk contDiff_snd)) (hB' σ hσ hσS hσB)⟩

end PhysicalSection

end TauCeti.SeibergWitten
