/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.CappedOrbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.CompactCore
import TauCeti.Topology.Separation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of the core-perturbed plumbed members of the associativity family at capped orbits

The associativity of the pair-of-pants product on homology compares $`(x_1 x_2) x_3` with
$`x_1 (x_2 x_3)` through the family $`K_{\tau}`, given by
{name}`TauCeti.Floer.associativityPerturbation` applied to $`H`, $`\mathit{Hout}`, $`G`, $`G'`, $`L`
and $`\tau`, $`\tau \in \mathbb{R}`, of Floer data on spheres with three moving input ends. Its
moduli spaces are made regular by perturbing $`K_{\tau}` on the core of the sphere, where it
vanishes, by Hamiltonian one-forms $`\delta = \delta_s ds + \delta_t dt` supported in a compact set
$`D`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Transversality")}`TauCeti.SymplecticForm.exists_surjective_floerConformalSobolevOperator_coprod_associativityPerturbation`,
in the namespace {name}`TauCeti.SymplecticForm`). The chain homotopy that the family produces counts
the solutions of the perturbed problems, and its coefficients are supported by an action bound for
capped orbits, uniform over the perturbations used. This file writes the energy of the perturbed
members $`\tau \le 0` and $`\tau \ge 1` through the asymptotic capped actions of the four asymptotic
orbits ({name}`TauCeti.Floer.asymptoticCappedAction`), combining the energy identity of the
perturbed family
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.CompactCore`) with the
area of its plumbed members through the caps
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.CappedOrbit`), as
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CompactCore.CappedOrbit` does
for the pair of pants.

For $`\tau \le 0` the member $`K_{\tau}` is the plumbed datum of $`(x_1 x_2) x_3` with the neck
Hamiltonian scaled by $`\beta(-\tau)`, which does not depend on the intermediate Hamiltonian $`G'`
of $`x_1 (x_2 x_3)` ({name}`TauCeti.Floer.associativityPerturbation_congr_right_of_le_one`). Cap the
inputs $`x_1`, $`x_2` of the inserted pair of pants by discs $`D_0`, $`D_1` read through the
plumbing map $`\psi` of the input $`0`, the input $`x_3` by a disc $`\mathit{Dr}`, and the output by
the cap glued from them along $`u` ({name}`TauCeti.Floer.plumbedGluedDisc`). Write $`A` for the
asymptotic capped action, each cap followed by $`u` along its end. Then:

* *The energy identity.* For a map $`u` with integrable energy density for $`K_{\tau} + \delta` and
  integrable area density, whose loops along the ends converge to loops $`x_i` and $`\mathit{xout}`,

  $`\int E_{K_{\tau} + \delta}(u) = A(x_1) + A(x_2) + A(x_3) - A(\mathit{xout}) - \int R_{K_{\tau}}(u) - \int R_{\delta}(u)`

  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_add_eq_asymptoticCappedAction_of_nonpos)}`integral_floerEnergyDensity_associativityPerturbation_add_eq_asymptoticCappedAction_of_nonpos`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`).
* *The energy cutoff, uniformly.* For a jointly $`C^1` family $`\delta_p` of core perturbations,
  $`p` in a compact set $`A`, supported in a common compact set $`D`, and a compact target window
  $`Q`, there is a constant $`C \ge 0` such that

  $`\int E_{K_{\tau} + \delta_p}(u) \le A(x_1) + A(x_2) + A(x_3) - A(\mathit{xout}) + (\sum_i B(i) + \mathit{Bout} + 2\,\mathit{BG} + C)`

  for every $`p \in A`, every $`\tau \le 0`, every neck length $`L > 4` and every map $`u` sending
  $`D` into $`Q` as above, where $`B(i)`, $`\mathit{Bout}` and $`\mathit{BG}` bound the Hamiltonians
  $`H(i)`, $`\mathit{Hout}` and $`G`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_nonpos)}`exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_nonpos`,
  in the same namespace).
* *The action bound, uniformly.* With the same constant, every solution $`u` of the perturbed Floer
  equation, for almost complex structures tamed by the two-form, satisfies
  $`-(\sum_i B(i) + \mathit{Bout} + 2\,\mathit{BG} + C) \le A(x_1) + A(x_2) + A(x_3) - A(\mathit{xout})`:
  the action of the output, capped by the cap glued from the caps of the inputs along $`u`, is at
  most the sum of the capped actions of the inputs plus the constant
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_add_of_nonpos)}`exists_neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_add_of_nonpos`,
  in the same namespace).

The members $`\tau \ge 1` are treated in the same way, with the inputs of the plumbed sphere of
$`x_1 (x_2 x_3)` relabelled as in
{name}`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le`.
They do not depend on the intermediate Hamiltonian $`G` of $`(x_1 x_2) x_3`, and the constant is
$`\sum_i B(i) + \mathit{Bout} + 2\,\mathit{BG}' + C`.

The members $`0 < \tau < 1`, spheres with three moving input ends that are not plumbed, have their
cap of the output glued from the caps of the inputs in
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Associativity")}`TauCeti.Floer.SphericalCapClass.associativityGlue`;
the energy identity of these members at that cap is not stated in this file.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_add_eq_asymptoticCappedAction_of_nonpos)}`integral_floerEnergyDensity_associativityPerturbation_add_eq_asymptoticCappedAction_of_nonpos`
  and its counterpart
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_add_eq_asymptoticCappedAction_of_one_le)}`integral_floerEnergyDensity_associativityPerturbation_add_eq_asymptoticCappedAction_of_one_le`:
  the energy identity of a core-perturbed plumbed member at its capped
  asymptotic orbits.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_nonpos)}`exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_nonpos`
  and its counterpart
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_one_le)}`exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_one_le`:
  the energy cutoff, uniform over a compact family of core perturbations,
  the members and the neck length.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_add_of_nonpos)}`exists_neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_add_of_nonpos`
  and its counterpart
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_add_of_one_le)}`exists_neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_add_of_one_le`:
  the action bound, with the same uniformity.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over its families.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on
  Hamiltonian perturbations, their curvature and the energy identity.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Topology Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace E'] {I : ModelWithCorners ℝ E E'} [TopologicalSpace M] [ChartedSpace E' M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {H : Fin 3 → ℝ → M → ℝ} {Hout G G' : ℝ → M → ℝ}

/-! ### The members $`\tau \le 0` -/

/-- *The energy identity of a core-perturbed member $`\tau \le 0` of the associativity family at its
capped asymptotic orbits.* Let $`K_{\tau}`, $`\tau \le 0`, be a member of the associativity family
of bounded period-one $`C^1` Hamiltonians on a finite-dimensional manifold with a nondegenerate
two-form, with neck length $`L > 4`, and let $`\delta = \delta_s ds + \delta_t dt` be a core
perturbation and {lean}`u` a map under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_add`,
with asymptotic loops $`x_i` of the inputs and {lean}`xout` of the output. Cap the inputs $`x_1`,
$`x_2` and $`x_3` as in
{name}`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos`.
Then the energy of {lean}`u` for $`K_{\tau} + \delta` is the asymptotic capped actions of the inputs
minus that of the output, capped by the cap glued from them along {lean}`u`, minus the integrated
curvatures of $`K_{\tau}` and of $`\delta`. The member does not depend on the intermediate
Hamiltonian {lean}`G'` of $`x_1 (x_2 x_3)`, on which nothing is assumed. -/
theorem
    integral_floerEnergyDensity_associativityPerturbation_add_eq_asymptoticCappedAction_of_nonpos
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) {L : ℝ} (hL : 4 < L) {τ : ℝ}
    (hτ : τ ≤ 0) {B : Fin 3 → ℝ} {Bout BG : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG) {δs δt : ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) {D U : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U,
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) = 0)
    (hDc : ∀ z ∈ D, ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ Dr : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hDr : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 Dr)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hr : ∀ t, Dr (1, t) = u (endChart one (0, t)))
    (hs₀ : ∀ s, Dr (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, Dr (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) u z =
      asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) u one Dr (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ Dr u) xout -
        (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z)) -
        ∫ z, ω.hamiltonianCurvature δs δt z (u z) := by
  -- The member does not see `G'`; take it to be `0`, bounded by `0`.
  rw [associativityPerturbation_congr_right_of_le_one (hτ.trans zero_le_one) G' 0] at hcore hE ⊢
  rw [hω.integral_floerEnergyDensity_associativityPerturbation_add hH hHs hHout hHouts hG hGs
      (fun _ ↦ rfl) contMDiff_const hL τ hB hBout hBG (BG' := 0) (fun _ _ ↦ by simp) hδs hδt hD
      hU hDU hcore hDc hs ht hu hx hxout hE hA,
    setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos ω hL hτ H Hout hu hA
      hD₀ hD₁ hDr h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁ x xout]

variable {E'' G'' N : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace G'']
  {IN : ModelWithCorners ℝ E'' G''} [TopologicalSpace N] [ChartedSpace G'' N] [IsManifold IN 1 N]

/-- *The energy cutoff of the core-perturbed members $`\tau \le 0` of the associativity family at
their capped asymptotic orbits, uniform over a compact family of perturbations.* Let the
Hamiltonians be bounded, period-one and $`C^1`, $`|H i| \le B i`,
$`|\mathit{Hout}| \le \mathit{Bout}`, $`|G| \le \mathit{BG}`, on a finite-dimensional manifold with
a nondegenerate two-form, let $`\delta_p = \delta_s(p) ds + \delta_t(p) dt` be a jointly $`C^1`
family of Hamiltonian one-forms, for parameters $`p` in a compact set {lean}`A`, supported in a
common compact set {lean}`D` inside an open set {lean}`U`, and let {lean}`Q` be a compact target
window. Then there is a constant $`C \ge 0` with the following property. Let $`p \in A`, $`L > 4`
and $`\tau \le 0` be such that $`K_{\tau}` vanishes on {lean}`U` and {lean}`D` avoids the centers of
its input ends, and let $`u` be a map sending {lean}`D` into {lean}`Q`, with integrable energy
density for $`K_{\tau} + \delta_p` and integrable area density, whose loops along the ends converge
to loops $`x_i` and $`\mathit{xout}`. Cap the inputs $`x_1`, $`x_2` and $`x_3` as in
{name}`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos`.
Then the energy of $`u` for $`K_{\tau} + \delta_p` is at most the asymptotic capped actions of the
inputs minus that of the output, capped by the cap glued from them along $`u`, plus
$`\sum_i B(i) + \mathit{Bout} + 2\,\mathit{BG} + C`. The intermediate Hamiltonian {lean}`G'` of
$`x_1 (x_2 x_3)` is arbitrary.
-/
theorem exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_nonpos
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) {B : Fin 3 → ℝ} {Bout BG : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG : ∀ t x, |G t x| ≤ BG) {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M} (hA : IsCompact A) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hQ : IsCompact Q) (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0)
    (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ L : ℝ, 4 < L → ∀ τ : ℝ, τ ≤ 0 →
      (∀ z ∈ U,
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) = 0) →
      (∀ z ∈ D, ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ∀ u : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      (∀ z ∈ D, u z ∈ Q) →
      ∀ (x : Fin 3 → ℝ → M) (xout : ℝ → M),
      (∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1 + δs p z x)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt p z x) u)
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      ∀ D₀ D₁ Dr : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀ → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁ →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 Dr →
      (∀ s, D₀ (s, 1) = D₁ (s, 0)) → (∀ s, D₁ (s, 1) = D₀ (s, 0)) →
      (∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t)))) →
      (∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t)))) →
      (∀ t, Dr (1, t) = u (endChart one (0, t))) →
      (∀ s, Dr (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1)) →
      (∀ s, Dr (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0)) →
      ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1 + δs p z x)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt p z x) u z ≤
        asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
          asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
          asymptoticCappedAction ω.val (H 2) u one Dr (x 2) -
          asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ Dr u) xout +
          (∑ i, B i + Bout + 2 * BG + C) := by
  -- The curvature allowance of the perturbations, for the members with `G' = 0`, bounded by `0`.
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_abs_integral_floerEnergyDensity_associativityPerturbation_add_sub_le hH hHs hHout
      hHouts hG hGs (G' := 0) (fun _ ↦ rfl) contMDiff_const hB hBout hBG (BG' := 0)
      (fun _ _ ↦ by simp) hδs hδt hA hD hU hDU hQ hs ht
  refine ⟨C, hC, fun p hp L hL τ hτ hcore hDc u hu huQ x xout hx hxout hE harea D₀ D₁ Dr hD₀ hD₁
    hDr h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁ ↦ ?_⟩
  rw [associativityPerturbation_congr_right_of_le_one (hτ.trans zero_le_one) G' 0] at hcore hE ⊢
  have h := (abs_le.1 (hbound p hp L hL τ hcore hDc u hu huQ x xout hx hxout hE harea)).2
  -- The area plus the Hamiltonian terms at the asymptotic loops is that of the caps.
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos ω hL hτ H
    Hout hu harea hD₀ hD₁ hDr h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁ x xout
  linarith

/-- *The action bound of the core-perturbed members $`\tau \le 0` of the associativity family,
uniform over a compact family of perturbations.* Under the hypotheses of
{name}`exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_nonpos`
there is a constant $`C \ge 0` with the following property. Let $`u` be as there, and let it solve
the Floer equation $`(du - X_{K_{\tau} + \delta_p})^{0,1} = 0` on the sphere minus its punctures,
for almost complex structures $`J(z)` on the tangent spaces $`T_{u(z)} M` tamed by the two-form.
Then the asymptotic capped actions of the three inputs minus that of the output, capped by the cap
glued from the input caps along $`u`, is at least
$`-(\sum_i B(i) + \mathit{Bout} + 2\,\mathit{BG} + C)`, whatever $`p \in A`, $`\tau \le 0` and the
neck length $`L > 4`: the capped action of the output is at most that of the inputs plus the
constant. -/
theorem exists_neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_add_of_nonpos
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) {B : Fin 3 → ℝ} {Bout BG : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG : ∀ t x, |G t x| ≤ BG) {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M} (hA : IsCompact A) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hQ : IsCompact Q) (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0)
    (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ L : ℝ, 4 < L → ∀ τ : ℝ, τ ≤ 0 →
      (∀ z ∈ U,
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) = 0) →
      (∀ z ∈ D, ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ∀ u : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      (∀ z ∈ D, u z ∈ Q) →
      ∀ (x : Fin 3 → ℝ → M) (xout : ℝ → M),
      (∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1 + δs p z x)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt p z x) u)
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      ∀ J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)),
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (hω.symplecticFormAt (u z)).Tames (J z)) →
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              x 1 + δs p z x)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              x Complex.I + δt p z x) u z).toLinearMap) →
      ∀ D₀ D₁ Dr : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀ → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁ →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 Dr →
      (∀ s, D₀ (s, 1) = D₁ (s, 0)) → (∀ s, D₁ (s, 1) = D₀ (s, 0)) →
      (∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t)))) →
      (∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t)))) →
      (∀ t, Dr (1, t) = u (endChart one (0, t))) →
      (∀ s, Dr (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1)) →
      (∀ s, Dr (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0)) →
      -(∑ i, B i + Bout + 2 * BG + C) ≤
        asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
          asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
          asymptoticCappedAction ω.val (H 2) u one Dr (x 2) -
          asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ Dr u) xout := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_nonpos
      (G' := G') hH hHs hHout hHouts hG hGs hB hBout hBG hδs hδt hA hD hU hDU hQ hs ht
  refine ⟨C, hC, fun p hp L hL τ hτ hcore hDc u hu huQ x xout hx hxout hE harea J hJ hfloer D₀ D₁
    Dr hD₀ hD₁ hDr h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁ ↦ ?_⟩
  -- The energy of a solution for tame structures is nonnegative.
  have hE₀ := setIntegral_nonneg (μ := volume)
    (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).measurableSet fun z hz ↦
    floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  linarith [hbound p hp L hL τ hτ hcore hDc u hu huQ x xout hx hxout hE harea D₀ D₁ Dr hD₀ hD₁ hDr
    h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁]

/-! ### The members $`\tau \ge 1` -/

/-- *The energy identity of a core-perturbed member $`\tau \ge 1` of the associativity family at its
capped asymptotic orbits.* Let $`K_{\tau}`, $`\tau \ge 1`, be a member of the associativity family
of bounded period-one $`C^1` Hamiltonians on a finite-dimensional manifold with a nondegenerate
two-form, with neck length $`L > 4`, and let $`\delta = \delta_s ds + \delta_t dt` be a core
perturbation and {lean}`u` a map under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_add`,
with asymptotic loops $`x_i` of the inputs and {lean}`xout` of the output. Cap the inputs $`x_1`,
$`x_2` and $`x_3` as in
{name}`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le`.
Then the energy of {lean}`u` for $`K_{\tau} + \delta` is the asymptotic capped actions of the inputs
minus that of the output, capped by the cap glued from them along {lean}`u`, minus the integrated
curvatures of $`K_{\tau}` and of $`\delta`. The member does not depend on the intermediate
Hamiltonian {lean}`G` of $`(x_1 x_2) x_3`, on which nothing is assumed. -/
theorem
    integral_floerEnergyDensity_associativityPerturbation_add_eq_asymptoticCappedAction_of_one_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) {L : ℝ} (hL : 4 < L) {τ : ℝ}
    (hτ : 1 ≤ τ) {B : Fin 3 → ℝ} {Bout BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG' : ∀ t x, |G' t x| ≤ BG') {δs δt : ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δs))
    (hδt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry δt)) {D U : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hU : IsOpen U) (hDU : D ⊆ U)
    (hcore : ∀ z ∈ U,
      associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) = 0)
    (hDc : ∀ z ∈ D, ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
    (hs : ∀ z ∉ D, δs z = 0) (ht : ∀ z ∉ D, δt z = 0) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hE : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ Dr : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hDr : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 Dr)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t))))
    (hr : ∀ t, Dr (1, t) = u (endChart zero (0, t)))
    (hs₀ : ∀ s, Dr (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, Dr (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1 +
          δs z x)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I + δt z x) u z =
      asymptoticCappedAction ω.val (H 0) u zero Dr (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ Dr u) xout -
        (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z)) -
        ∫ z, ω.hamiltonianCurvature δs δt z (u z) := by
  -- The member does not see `G`; take it to be `0`, bounded by `0`.
  rw [associativityPerturbation_congr_left_of_nonneg (zero_le_one.trans hτ) G 0] at hcore hE ⊢
  rw [hω.integral_floerEnergyDensity_associativityPerturbation_add hH hHs hHout hHouts
      (fun _ ↦ rfl) contMDiff_const hG' hG's hL τ hB hBout (BG := 0) (fun _ _ ↦ by simp) hBG' hδs
      hδt hD hU hDU hcore hDc hs ht hu hx hxout hE hA,
    setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le ω hL hτ H Hout hu hA
      hD₀ hD₁ hDr h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁ x xout]

/-- *The energy cutoff of the core-perturbed members $`\tau \ge 1` of the associativity family at
their capped asymptotic orbits, uniform over a compact family of perturbations.* Let the
Hamiltonians be bounded, period-one and $`C^1`, $`|H i| \le B i`,
$`|\mathit{Hout}| \le \mathit{Bout}`, $`|G'| \le \mathit{BG}'`, on a finite-dimensional manifold
with a nondegenerate two-form, let $`\delta_p = \delta_s(p) ds + \delta_t(p) dt` be a jointly $`C^1`
family of Hamiltonian one-forms, for parameters $`p` in a compact set {lean}`A`, supported in a
common compact set {lean}`D` inside an open set {lean}`U`, and let {lean}`Q` be a compact target
window. Then there is a constant $`C \ge 0` with the following property. Let $`p \in A`, $`L > 4`
and $`\tau \ge 1` be such that $`K_{\tau}` vanishes on {lean}`U` and {lean}`D` avoids the centers of
its input ends, and let $`u` be a map sending {lean}`D` into {lean}`Q`, with integrable energy
density for $`K_{\tau} + \delta_p` and integrable area density, whose loops along the ends converge
to loops $`x_i` and $`\mathit{xout}`. Cap the inputs $`x_1`, $`x_2` and $`x_3` as in
{name}`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le`.
Then the energy of $`u` for $`K_{\tau} + \delta_p` is at most the asymptotic capped actions of the
inputs minus that of the output, capped by the cap glued from them along $`u`, plus
$`\sum_i B(i) + \mathit{Bout} + 2\,\mathit{BG}' + C`. The intermediate Hamiltonian {lean}`G` of
$`(x_1 x_2) x_3` is arbitrary. -/
theorem exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_one_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) {B : Fin 3 → ℝ} {Bout BG' : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M} (hA : IsCompact A) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hQ : IsCompact Q) (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0)
    (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ L : ℝ, 4 < L → ∀ τ : ℝ, 1 ≤ τ →
      (∀ z ∈ U,
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) = 0) →
      (∀ z ∈ D, ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ∀ u : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      (∀ z ∈ D, u z ∈ Q) →
      ∀ (x : Fin 3 → ℝ → M) (xout : ℝ → M),
      (∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1 + δs p z x)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt p z x) u)
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      ∀ D₀ D₁ Dr : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀ → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁ →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 Dr →
      (∀ s, D₀ (s, 1) = D₁ (s, 0)) → (∀ s, D₁ (s, 1) = D₀ (s, 0)) →
      (∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t)))) →
      (∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t)))) →
      (∀ t, Dr (1, t) = u (endChart zero (0, t))) →
      (∀ s, Dr (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1)) →
      (∀ s, Dr (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0)) →
      ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1 + δs p z x)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt p z x) u z ≤
        asymptoticCappedAction ω.val (H 0) u zero Dr (x 0) +
          asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
          asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
          asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ Dr u) xout +
          (∑ i, B i + Bout + 2 * BG' + C) := by
  -- The curvature allowance of the perturbations, for the members with `G = 0`, bounded by `0`.
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_abs_integral_floerEnergyDensity_associativityPerturbation_add_sub_le hH hHs hHout
      hHouts (G := 0) (fun _ ↦ rfl) contMDiff_const hG' hG's hB hBout (BG := 0)
      (fun _ _ ↦ by simp) hBG' hδs hδt hA hD hU hDU hQ hs ht
  refine ⟨C, hC, fun p hp L hL τ hτ hcore hDc u hu huQ x xout hx hxout hE harea D₀ D₁ Dr hD₀ hD₁
    hDr h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁ ↦ ?_⟩
  rw [associativityPerturbation_congr_left_of_nonneg (zero_le_one.trans hτ) G 0] at hcore hE ⊢
  have h := (abs_le.1 (hbound p hp L hL τ hcore hDc u hu huQ x xout hx hxout hE harea)).2
  -- The area plus the Hamiltonian terms at the asymptotic loops is that of the caps.
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le ω hL hτ H
    Hout hu harea hD₀ hD₁ hDr h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁ x xout
  linarith

/-- *The action bound of the core-perturbed members $`\tau \ge 1` of the associativity family,
uniform over a compact family of perturbations.* Under the hypotheses of
{name}`exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_one_le`
there is a constant $`C \ge 0` with the following property. Let $`u` be as there, and let it solve
the Floer equation $`(du - X_{K_{\tau} + \delta_p})^{0,1} = 0` on the sphere minus its punctures,
for almost complex structures $`J(z)` on the tangent spaces $`T_{u(z)} M` tamed by the two-form.
Then the asymptotic capped actions of the three inputs minus that of the output, capped by the cap
glued from the input caps along $`u`, is at least
$`-(\sum_i B(i) + \mathit{Bout} + 2\,\mathit{BG}' + C)`, whatever $`p \in A`, $`\tau \ge 1` and the
neck length $`L > 4`: the capped action of the output is at most that of the inputs plus the
constant. -/
theorem exists_neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_add_of_one_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) {B : Fin 3 → ℝ} {Bout BG' : ℝ}
    (hB : ∀ i t x, |H i t x| ≤ B i) (hBout : ∀ t x, |Hout t x| ≤ Bout)
    (hBG' : ∀ t x, |G' t x| ≤ BG') {δs δt : N → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (N × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set N} {D U : Set (ℝ × ℝ)} {Q : Set M} (hA : IsCompact A) (hD : IsCompact D)
    (hU : IsOpen U) (hDU : D ⊆ U) (hQ : IsCompact Q) (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0)
    (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ L : ℝ, 4 < L → ∀ τ : ℝ, 1 ≤ τ →
      (∀ z ∈ U,
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) = 0) →
      (∀ z ∈ D, ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ∀ u : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      (∀ z ∈ D, u z ∈ Q) →
      ∀ (x : Fin 3 → ℝ → M) (xout : ℝ → M),
      (∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
            zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t))) →
      (∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
        (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t))) →
      IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1 + δs p z x)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I + δt p z x) u)
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      ∀ J : ∀ z, AlmostComplexStructure (TangentSpace I (u z)),
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (hω.symplecticFormAt (u z)).Tames (J z)) →
      (∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
          (ω.perturbedMFDeriv
            (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              x 1 + δs p z x)
            (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z)
              x Complex.I + δt p z x) u z).toLinearMap) →
      ∀ D₀ D₁ Dr : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀ → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁ →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 Dr →
      (∀ s, D₀ (s, 1) = D₁ (s, 0)) → (∀ s, D₁ (s, 1) = D₀ (s, 0)) →
      (∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t)))) →
      (∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t)))) →
      (∀ t, Dr (1, t) = u (endChart zero (0, t))) →
      (∀ s, Dr (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1)) →
      (∀ s, Dr (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0)) →
      -(∑ i, B i + Bout + 2 * BG' + C) ≤
        asymptoticCappedAction ω.val (H 0) u zero Dr (x 0) +
          asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
          asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
          asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ Dr u) xout := by
  obtain ⟨C, hC, hbound⟩ :=
    hω.exists_setIntegral_le_asymptoticCappedAction_add_of_associativityPerturbation_add_of_one_le
      (G := G) hH hHs hHout hHouts hG' hG's hB hBout hBG' hδs hδt hA hD hU hDU hQ hs ht
  refine ⟨C, hC, fun p hp L hL τ hτ hcore hDc u hu huQ x xout hx hxout hE harea J hJ hfloer D₀ D₁
    Dr hD₀ hD₁ hDr h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁ ↦ ?_⟩
  -- The energy of a solution for tame structures is nonnegative.
  have hE₀ := setIntegral_nonneg (μ := volume)
    (isOpen_forall_ne Complex.equivRealProdCLM.symm.continuous).measurableSet fun z hz ↦
    floerEnergyDensity_nonneg hω (hJ z hz) (hfloer z hz)
  linarith [hbound p hp L hL τ hτ hcore hDc u hu huQ x xout hx hxout hE harea D₀ D₁ Dr hD₀ hD₁ hDr
    h₀₁ h₁₀ h₀ h₁ hr hs₀ hs₁]

end TauCeti.SmoothTwoForm.IsNondegenerate
