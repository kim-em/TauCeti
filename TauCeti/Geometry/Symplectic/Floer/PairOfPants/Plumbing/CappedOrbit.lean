/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Asymptotic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.GluedDisc
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of a plumbed four-punctured sphere at its capped asymptotic orbits

Plumb the output end at $`\infty` of a pair of pants $`S'`, with Hamiltonians $`H_a`, into the input
end $`q \ne \infty` of a pair of pants $`S`, with Hamiltonians $`H_b`, $`Hb(q) = Ha(\infty)`, along
a neck of length $`L > 4`, through the plumbing map $`\psi`, with the plumbed perturbation $`K`
({name}`TauCeti.Floer.plumbedPerturbation`). For a map $`u` of the four-punctured sphere
$`\Sigma_L = \mathbb{C} \setminus \{0, 1, \psi(1)\}` into a manifold $`M` with a nondegenerate
two-form $`\omega`, the energy identity
$`\int E = \int u^*\omega + (\text{Hamiltonian terms at the asymptotic loops}) - \int R_K(u)`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation`)
keeps the area $`\int u^*\omega` as a separate term, which on a target that is not symplectically
aspherical depends on the homotopy class of $`u`. This file writes it through capped actions of the
four asymptotic orbits, as
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedOrbit` does for one pair of
pants.

Cap the inputs of the inserted pair of pants by discs $`D_0`, $`D_1` and the other input $`r` of the
receiving one by a disc $`D`, and the output by the cap glued from them along $`u`
({name}`TauCeti.Floer.plumbedGluedDisc`), whose area is computed in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.GluedDisc`. Then

$`\int E = A(x'_0, D_0 \star u|_0) + A(x'_1, D_1 \star u|_1) + A(x_r, D \star u|_r) - A(x_\infty, \text{output cap} \star u|_\infty) - \int R_K(u)`

for the asymptotic capped actions $`A` ({name}`TauCeti.Floer.asymptoticCappedAction`), each capped
by its cap followed by $`u` along its end
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction)}`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction`
in {name}`TauCeti.SmoothTwoForm`). The output cap is the cap glued from the input caps along $`u`,
so relative to these caps the class of $`u` vanishes. With the curvature bound of the plumbed
perturbation, uniform in $`L`, the energy is at most this combination of capped actions plus
$`\sum Ba + \sum Bb`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_le_asymptoticCappedAction_add)}`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_le_asymptoticCappedAction_add`),
and for a Floer solution with tame almost complex structures the combination is at least
$`-(\sum Ba + \sum Bb)`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_sum_add_sum_le_asymptoticCappedAction_of_plumbedPerturbation)}`IsNondegenerate.neg_sum_add_sum_le_asymptoticCappedAction_of_plumbedPerturbation`,
both in {name}`TauCeti.SmoothTwoForm`): the action of the output, capped by the cap glued from the
caps of the inputs, is at most the sum of the capped actions of the three inputs plus a constant
independent of the neck length. These are the energy cutoff and the action bound behind the support
of the counts of the broken compositions of the pair-of-pants product.

## Main results

* {forward}`TauCeti.Floer.setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc`:
  the symplectic area plus the Hamiltonian terms at the loops of the four ends is the combination of
  the capped actions, with no Floer equation involved.

In the namespace {name}`TauCeti.SmoothTwoForm`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction)}`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction`:
  the energy identity at the capped asymptotic orbits.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_le_asymptoticCappedAction_add)}`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_le_asymptoticCappedAction_add`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_sum_add_sum_le_asymptoticCappedAction_of_plumbedPerturbation)}`IsNondegenerate.neg_sum_add_sum_le_asymptoticCappedAction_of_plumbedPerturbation`:
  the energy cutoff and the action bound, uniform in the neck length.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the energy estimates for compositions of pair-of-pants products.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on the
  energy identity of perturbed pseudoholomorphic curves.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart contDiff_realChart equivRealProdCLM_symm_realChart)
open scoped Topology

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {q : Puncture} {L : ℝ}

/-- *The topological energy of a plumbed sphere through the caps of its ends.* The symplectic area
of a map {lean}`u` of the plumbed four-punctured sphere, plus the Hamiltonian terms at any loops
{lean}`xa`, {lean}`xb` of its four outer ends, with the sign $`+` on the inputs and $`-` on the
output, is the asymptotic capped actions of the three inputs at these loops minus that of the
output, for the caps of
{name}`TauCeti.Floer.setIntegral_plumbedSphere_eq_rectangleIntegral_plumbedGluedDisc`: the inputs
capped by {lean}`D₀`, {lean}`D₁` and {lean}`D` followed by {lean}`u` along their ends, the output by
the cap glued from them along {lean}`u` ({name}`TauCeti.Floer.plumbedGluedDisc`) followed by
{lean}`u` along the output end. -/
theorem setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc
    [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (hq : q ≠ inf)
    {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf) (hL : 4 < L) {Ha Hb : Puncture → ℝ → M → ℝ}
    {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) (xa xb : Puncture → ℝ → M) :
    (∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∑ p ∈ Finset.univ.erase inf, ∫ t in (0 : ℝ)..1, Ha p t (xa p t)) +
          ∑ p ∈ Finset.univ.erase q, p.endSign * ∫ t in (0 : ℝ)..1, Hb p t (xb p t)) =
      asymptoticCappedAction ω.val (Ha zero) (u ∘ realChart (q.plumbingMap L)) zero D₀
          (xa zero) +
        asymptoticCappedAction ω.val (Ha one) (u ∘ realChart (q.plumbingMap L)) one D₁
          (xa one) +
        asymptoticCappedAction ω.val (Hb r) u r D (xb r) -
        asymptoticCappedAction ω.val (Hb inf) u inf (plumbedGluedDisc q L D₀ D₁ D u)
          (xb inf) := by
  have hA' : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1} := by
    simpa only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag] using hA
  simp only [SmoothBundleForm.eval₂_apply, stdComplexLineReal, stdComplexLineImag]
  rw [setIntegral_plumbedSphere_eq_rectangleIntegral_plumbedGluedDisc ω hq hrq hr hL hu hA' hD₀
    hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Finset.sum_erase_eq_sub (Finset.mem_univ _), Puncture.sum_univ, Puncture.sum_univ]
  simp only [asymptoticCappedAction_def, endSign_zero, endSign_one, endSign_inf,
    endSign_eq_one hr]
  rcases eq_zero_and_eq_one_or_eq_one_and_eq_zero hq hrq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [endSign_zero, endSign_one] <;> ring

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {Ha Hb : Puncture → ℝ → M → ℝ}
  {q : Puncture} {L : ℝ}

/-- *The energy identity on a plumbed four-punctured sphere at its capped asymptotic orbits.* Plumb
the output end of a pair of pants with bounded period-one $`C^1` Hamiltonians {lean}`Ha` into the
input end $`q \ne \infty` of one with bounded period-one $`C^1` Hamiltonians {lean}`Hb`, with
{lean}`Hb q = Ha inf`, along a neck of length $`L > 4`, through the plumbing map $`\psi`, for
Hamiltonians on a finite-dimensional manifold with a nondegenerate two-form {lean}`ω`. Let {lean}`u`
be a map of the plumbed sphere, under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation`, with
asymptotic loops {lean}`xa` along the inputs of the inserted pair of pants and {lean}`xb` along the
remaining input {lean}`r` and the output of the receiving one. Cap the inputs of the inserted pair
of pants by $`C^1` maps {lean}`D₀`, {lean}`D₁` sharing their seam, and the input {lean}`r` by a
$`C^1` map {lean}`D` sharing its seam with the cap of the receiving input carried through the neck.
Then the energy of {lean}`u` is the asymptotic capped actions of the three inputs, each capped by
its cap followed by {lean}`u` along its end, minus that of the output, capped by the cap glued from
them along {lean}`u` ({name}`TauCeti.Floer.plumbedGluedDisc`) followed by {lean}`u` along the output
end, minus the integrated curvature. -/
theorem IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ p t x, |Ha p t x| ≤ Ba p) (hBb : ∀ p t x, |Hb p t x| ≤ Bb p) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {xa xb : Puncture → ℝ → M}
    (hxa : ∀ p, p ≠ inf → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.plumbingMap L (p.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (xa p t)))
    (hxb : ∀ p, p ≠ q → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (xb p t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      asymptoticCappedAction ω.val (Ha zero) (u ∘ realChart (q.plumbingMap L)) zero D₀
          (xa zero) +
        asymptoticCappedAction ω.val (Ha one) (u ∘ realChart (q.plumbingMap L)) one D₁
          (xa one) +
        asymptoticCappedAction ω.val (Hb r) u r D (xb r) -
        asymptoticCappedAction ω.val (Hb inf) u inf (plumbedGluedDisc q L D₀ D₁ D u)
          (xb inf) -
        ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, ω.hamiltonianCurvature
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  rw [hω.integral_floerEnergyDensity_plumbedPerturbation hq hHa hHb hHas hHbs hab hL hBa hBb hu hxa
    hxb hE hA, setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω hq hrq hr
      hL hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ xa xb]

/-- *The energy cutoff on a plumbed four-punctured sphere.* Under the hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction`,
the energy of {lean}`u` is at most the asymptotic capped actions of the three inputs minus that of
the output, plus {lean}`∑ p, Ba p + ∑ p, Bb p`, whatever the neck length $`L > 4`. So an upper bound
on the capped actions bounds the energy. -/
theorem
    IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_le_asymptoticCappedAction_add
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ p t x, |Ha p t x| ≤ Ba p) (hBb : ∀ p t x, |Hb p t x| ≤ Bb p) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {xa xb : Puncture → ℝ → M}
    (hxa : ∀ p, p ≠ inf → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.plumbingMap L (p.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (xa p t)))
    (hxb : ∀ p, p ≠ q → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (xb p t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}, ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤
      asymptoticCappedAction ω.val (Ha zero) (u ∘ realChart (q.plumbingMap L)) zero D₀
          (xa zero) +
        asymptoticCappedAction ω.val (Ha one) (u ∘ realChart (q.plumbingMap L)) one D₁
          (xa one) +
        asymptoticCappedAction ω.val (Hb r) u r D (xb r) -
        asymptoticCappedAction ω.val (Hb inf) u inf (plumbedGluedDisc q L D₀ D₁ D u)
          (xb inf) + (∑ p, Ba p + ∑ p, Bb p) := by
  have h := (abs_le.1 (hω.abs_integral_floerEnergyDensity_plumbedPerturbation_sub_le hq hHa hHb
    hHas hHbs hab hL hBa hBb hu hxa hxb hE hA)).2
  have heq := setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω hq hrq hr
    hL hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ xa xb (Ha := Ha) (Hb := Hb)
  linarith

/-- *The capped asymptotic actions of a Floer solution on a plumbed sphere are bounded below.* Under
the hypotheses of
{name}`IsNondegenerate.integral_floerEnergyDensity_plumbedPerturbation_eq_asymptoticCappedAction`,
other than the integrability of the energy density, let {lean}`u` solve the Floer equation
$`(du - X_K)^{0,1} = 0` for almost complex structures $`J(z)` on the tangent spaces $`T_{u(z)} M`
tamed by the two-form. Then the asymptotic capped actions of the three inputs minus that of the
output, capped by the cap glued from the input caps along {lean}`u`, is at least
{lean}`-(∑ p, Ba p + ∑ p, Bb p)`, whatever the neck length $`L > 4`: the action of the output, so
capped, is at most the sum of the capped actions of the inputs plus that constant. -/
theorem IsNondegenerate.neg_sum_add_sum_le_asymptoticCappedAction_of_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hHa : ∀ p, Periodic (Ha p) 1) (hHb : ∀ p, Periodic (Hb p) 1)
    (hHas : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Ha p)))
    (hHbs : ∀ p, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb p)))
    (hab : Hb q = Ha inf) (hL : 4 < L) {Ba Bb : Puncture → ℝ}
    (hBa : ∀ p t x, |Ha p t x| ≤ Ba p) (hBb : ∀ p t x, |Hb p t x| ≤ Bb p) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {xa xb : Puncture → ℝ → M}
    (hxa : ∀ p, p ≠ inf → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (q.plumbingMap L (p.cylindricalEndLift (↑R + ↑t * Complex.I))))) atTop (𝓝 (xa p t)))
    (hxb : ∀ p, p ≠ q → ∀ t, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (xb p t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (q.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (q.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart r (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap q L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap q L D₀ D₁ u (s, 0))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q L (Complex.equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) :
    -(∑ p, Ba p + ∑ p, Bb p) ≤
      asymptoticCappedAction ω.val (Ha zero) (u ∘ realChart (q.plumbingMap L)) zero D₀
          (xa zero) +
        asymptoticCappedAction ω.val (Ha one) (u ∘ realChart (q.plumbingMap L)) one D₁
          (xa one) +
        asymptoticCappedAction ω.val (Hb r) u r D (xb r) -
        asymptoticCappedAction ω.val (Hb inf) u inf (plumbedGluedDisc q L D₀ D₁ D u)
          (xb inf) := by
  have h := hω.neg_sum_add_sum_le_integral_add_sum_add_sum_of_plumbedPerturbation hq hHa hHb hHas
    hHbs hab hL hBa hBb hu hxa hxb hA hJ hfloer
  rwa [setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω hq hrq hr hL hu hA
    hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ xa xb] at h

end TauCeti.SmoothTwoForm
