/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.CappedOrbit
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy of the plumbed members of the associativity family at their capped orbits

The associativity of the pair-of-pants product on homology compares $`(x_1 x_2) x_3` with
$`x_1 (x_2 x_3)` through the family $`K_{\tau}`, the member
{name}`TauCeti.Floer.associativityPerturbation` at $`H`, $`\mathrm{Hout}`, $`G`, $`G'`, $`L`,
$`\tau`, $`\tau \in \mathbb{R}`, of Floer data on spheres with three moving input ends. Its energy
identity
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation)}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`)
keeps the symplectic area $`\int u^*\omega` as a separate term, which on a target that is not
symplectically aspherical depends on the homotopy class of $`u`. The chain homotopy that the family
produces needs supported coefficients, and on a closed symplectic manifold this support is an action
bound for capped orbits. This file writes the energy of the members $`\tau \le 0` and $`\tau \ge 1`
through capped actions of the four asymptotic orbits, as
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.CappedOrbit` does for one plumbed
four-punctured sphere.

For $`\tau \le 0` the member $`K_{\tau}` is the plumbed datum of $`(x_1 x_2) x_3` with the neck
Hamiltonian scaled by $`\beta(-\tau)` ({name}`TauCeti.Floer.associativityPerturbation_of_nonpos`),
on the sphere $`\mathbb{C} \setminus \{0, \psi(1), 1\}` for the plumbing map $`\psi` of the input
$`0`, and for $`\tau \ge 1` that of $`x_1 (x_2 x_3)` with the neck Hamiltonian scaled by
$`\beta(\tau - 1)` ({name}`TauCeti.Floer.associativityPerturbation_of_one_le`), on the sphere
$`\mathbb{C} \setminus \{0, 1, \psi(1)\}` for the plumbing map $`\psi` of the input $`1`. On the
sphere of $`(x_1 x_2) x_3`, cap the inputs $`x_1`, $`x_2` of the inserted pair of pants by discs
$`D_0`, $`D_1` read through $`\psi`, the input $`x_3` by a disc $`D`, and the output by the cap
glued from them along $`u` ({name}`TauCeti.Floer.plumbedGluedDisc`). Then:

* *The area through the caps.* The symplectic area of $`u` plus the Hamiltonian terms at any loops
  of the four ends is the asymptotic capped actions of the three inputs minus that of the output
  ({forward}`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos`).
  This is topology, from
  {name}`TauCeti.Floer.setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc`, and
  involves no Floer equation.
* *The energy identity at the capped asymptotic orbits.*

  $`\int E = A(x_1, D_0 \star u) + A(x_2, D_1 \star u) + A(x_3, D \star u) - A(x_{\mathrm{out}}, \text{output cap} \star u) - \int R_{K_{\tau}}(u)`

  where $`A` is the asymptotic capped action ({name}`TauCeti.Floer.asymptoticCappedAction`) and each
  cap is followed by $`u` along its end. The output cap is glued from the input caps along $`u`, so
  relative to these caps the class of $`u` vanishes.
* *The energy cutoff and the action bound.* For $`\tau \le 0` the member does not depend on the
  intermediate Hamiltonian $`G'` of $`x_1 (x_2 x_3)`
  ({name}`TauCeti.Floer.associativityPerturbation_congr_right_of_le_one`), so the curvature bound of
  the family
  ({name (full := TauCeti.SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_associativityPerturbation_le)}`SmoothTwoForm.abs_setIntegral_hamiltonianCurvature_associativityPerturbation_le`),
  taken with $`G' = 0`, bounds its integrated curvature by
  $`\sum_i B_i + \mathrm{Bout} + 2\,\mathrm{BG}`. Hence the energy is at most the combination of
  capped actions plus that constant, and for a Floer solution with tame almost complex structures
  the combination is at least its negative: the action of the output, capped by the cap glued from
  the caps of the inputs, is at most the sum of the capped actions of the inputs plus the constant.
  Both hold uniformly in $`\tau \le 0` and in the neck length $`L > 4`.

The members $`\tau \ge 1` are treated in the same way, with the inputs of the plumbed sphere of
$`x_1 (x_2 x_3)` relabelled: $`x_1` is the remaining input $`0` of the receiving pair of pants, and
$`x_2`, $`x_3` are the inputs $`0` and $`1` of the inserted one. They do not depend on the
intermediate Hamiltonian $`G` of $`(x_1 x_2) x_3`, and the constant is
$`\sum_i B_i + \mathrm{Bout} + 2\,\mathrm{BG}'`.

The members $`0 < \tau < 1`, spheres with three moving input ends that are not plumbed, have their
cap of the output glued from the caps of the inputs in
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Associativity")}`TauCeti.Floer.SphericalCapClass.associativityGlue`.
Their energy identity, energy cutoff and action bound, read on the plumbed sphere of
$`(x_1 x_2) x_3` through the flow
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Flow")}`TauCeti.Floer.associativityFlow`
moving the input discs, are stated for every member in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Associativity.Flow`.

## Main results

In the namespace TauCeti.Floer:

* {forward (full := TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos)}`setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos`
  and its
  {forward (full := TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le)}`setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le`
  form: the area plus the Hamiltonian terms through the caps.

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_nonpos)}`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_nonpos`
  and its
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_one_le)}`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_one_le`
  form: the energy identity at the capped asymptotic orbits.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add_of_nonpos)}`integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add_of_nonpos`
  and its
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add_of_one_le)}`integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add_of_one_le`
  form: the energy cutoff.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_of_nonpos)}`neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_of_nonpos`
  and its
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_of_one_le)}`neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_of_one_le`
  form: the action bound.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over its families.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  capped orbits and the energy of the pair of pants.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Topology

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {L : ℝ}

/-- *The area of a member $`\tau \le 0` of the associativity family through the caps of its ends.*
For $`\tau \le 0` and $`L > 4` the configuration of input ends of the associativity family is that
of the plumbed sphere of $`(x_1 x_2) x_3`, the output end of a pair of pants plumbed into the input
$`0` of another through the plumbing map $`\psi`. Let {lean}`u` be a $`C^1` map of the plane minus
the centers of the input ends with integrable area density. Cap the inputs $`x_1`, $`x_2` by $`C^1`
maps {lean}`D₀`, {lean}`D₁` sharing their seam, which end at the loops of $`u \circ \psi` along the
inputs $`0` and $`1` of the inserted pair of pants at height $`0`, and the input $`x_3` by a $`C^1`
map {lean}`D` sharing its seam with the cap of the receiving input carried through the neck. Then
the symplectic area of {lean}`u`, plus the Hamiltonian terms at any loops $`x_i` of the inputs and
{lean}`xout` of the output, is the asymptotic capped actions of the inputs minus that of the output,
capped by the cap glued from {lean}`D₀`, {lean}`D₁` and {lean}`D` along {lean}`u`.
-/
theorem setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos
    [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (hL : 4 < L) {τ : ℝ} (hτ : τ ≤ 0)
    (H : Fin 3 → ℝ → M → ℝ) (Hout : ℝ → M → ℝ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0)) (x : Fin 3 → ℝ → M)
    (xout : ℝ → M) :
    (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) =
      asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) u one D (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ D u) xout := by
  -- The plane minus the centers of the configuration is the plumbed sphere of `(x₁ x₂) x₃`.
  have hS : {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} =
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1} := by
    rw [associativityCenter_eq_plumbingMap_of_nonpos hτ]
    exact setOf_forall_ne_endCenter_plumbingMap_endCenter (by decide) (by decide) (by decide) L
  rw [hS] at hu hA ⊢
  have key := setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω
    (q := zero) (r := one) (by decide) (by decide) (by decide) hL
    (Ha := fun p ↦ if p = zero then H 0 else H 1) (Hb := fun p ↦ if p = inf then Hout else H 2)
    hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁
    (fun p ↦ if p = zero then x 0 else x 1) (fun p ↦ if p = inf then xout else x 2)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Puncture.sum_univ, Puncture.sum_univ] at key
  simp only [reduceCtorEq, ↓reduceIte, endSign_zero, endSign_one, endSign_inf] at key
  rw [Fin.sum_univ_three]
  linarith

/-- *The area of a member $`\tau \ge 1` of the associativity family through the caps of its ends.*
For $`\tau \ge 1` and $`L > 4` the configuration of input ends of the associativity family, listed
from the input $`x_2`, is that of the plumbed sphere of $`x_1 (x_2 x_3)`, the output end of a pair
of pants plumbed into the input $`1` of another through the plumbing map $`\psi`. Let {lean}`u` be a
$`C^1` map of the plane minus the centers of the input ends with integrable area density. Cap the
inputs $`x_2`, $`x_3` by $`C^1` maps {lean}`D₀`, {lean}`D₁` sharing their seam, which end at the
loops of $`u \circ \psi` along the inputs $`0` and $`1` of the inserted pair of pants at height
$`0`, and the input $`x_1` by a $`C^1` map {lean}`D` sharing its seam with the cap of the receiving
input carried through the neck. Then the symplectic area of {lean}`u`, plus the Hamiltonian terms at
any loops $`x_i` of the inputs and {lean}`xout` of the output, is the asymptotic capped actions of
the inputs minus that of the output, capped by the cap glued from {lean}`D₀`, {lean}`D₁` and
{lean}`D` along {lean}`u`. -/
theorem setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le
    [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M) (hL : 4 < L) {τ : ℝ} (hτ : 1 ≤ τ)
    (H : Fin 3 → ℝ → M → ℝ) (Hout : ℝ → M → ℝ) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart zero (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0)) (x : Fin 3 → ℝ → M)
    (xout : ℝ → M) :
    (∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∑ i, ∫ t in (0 : ℝ)..1, H i t (x i t)) - ∫ t in (0 : ℝ)..1, Hout t (xout t)) =
      asymptoticCappedAction ω.val (H 0) u zero D (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ D u) xout := by
  -- The plane minus the centers of the configuration, listed from `x₂`, is the plumbed sphere of
  -- `x₁ (x₂ x₃)`.
  have hS : {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} =
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1} := by
    have hrot : {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} =
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ ∘ finRotate 3) j} := by
      ext z
      exact (finRotate 3).forall_congr_right.symm
    rw [hrot, associativityCenter_comp_finRotate_of_one_le hτ]
    exact setOf_forall_ne_endCenter_plumbingMap_endCenter (by decide) (by decide) (by decide) L
  rw [hS] at hu hA ⊢
  have key := setIntegral_add_sum_add_sum_eq_asymptoticCappedAction_plumbedGluedDisc ω
    (q := one) (r := zero) (by decide) (by decide) (by decide) hL
    (Ha := fun p ↦ if p = zero then H 1 else H 2) (Hb := fun p ↦ if p = inf then Hout else H 0)
    hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁
    (fun p ↦ if p = zero then x 1 else x 2) (fun p ↦ if p = inf then xout else x 0)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Puncture.sum_univ, Puncture.sum_univ] at key
  simp only [reduceCtorEq, ↓reduceIte, endSign_zero, endSign_one, endSign_inf] at key
  rw [Fin.sum_univ_three]
  linarith

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E E' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace E']
  {I : ModelWithCorners ℝ E E'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold I (⊤ : ℕ∞) M]
  [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {H : Fin 3 → ℝ → M → ℝ}
  {Hout G G' : ℝ → M → ℝ} {L : ℝ}

/-- *The energy identity of a member $`\tau \le 0` of the associativity family at its capped
asymptotic orbits.* Let $`K_{\tau}`, $`\tau \le 0`, be a member of the associativity family of
bounded period-one $`C^1` Hamiltonians on a finite-dimensional manifold with a nondegenerate
two-form, with neck length $`L > 4`, and let {lean}`u` be a map under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`, with
asymptotic loops $`x_i` of the inputs and {lean}`xout` of the output. Cap the inputs $`x_1`, $`x_2`
and $`x_3` as in
{name}`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos`.
Then the energy of {lean}`u` is the asymptotic capped actions of the inputs, each capped by its cap
followed by {lean}`u` along its end, minus that of the output, capped by the cap glued from them
along {lean}`u` followed by {lean}`u` along the output end, minus the integrated curvature. The
member does not depend on the intermediate Hamiltonian {lean}`G'` of $`x_1 (x_2 x_3)`, on which
nothing is assumed. -/
theorem integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_nonpos
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hL : 4 < L) {τ : ℝ} (hτ : τ ≤ 0)
    {B : Fin 3 → ℝ} {Bout BG : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG) {u : ℝ × ℝ → M}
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
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) u one D (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ D u) xout -
        ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  rw [associativityPerturbation_congr_right_of_le_one (hτ.trans zero_le_one) G' 0] at hE ⊢
  rw [hω.integral_floerEnergyDensity_associativityPerturbation hH hHs hHout hHouts
      hG hGs (fun _ ↦ rfl) contMDiff_const hL τ hB hBout hBG (BG' := 0)
      (fun _ _ ↦ by simp) hu hx hxout hE hA,
    setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos ω hL hτ H Hout hu hA
      hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout]

/-- *The energy cutoff of a member $`\tau \le 0` of the associativity family.* Under the hypotheses
of
{name}`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_nonpos`,
the energy of {lean}`u` is at most the asymptotic capped actions of the three inputs minus that of
the output, plus $`\sum_i B_i + \mathrm{Bout} + 2\,\mathrm{BG}`, whatever $`\tau \le 0` and the neck
length $`L > 4`. -/
theorem
    integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add_of_nonpos
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hL : 4 < L) {τ : ℝ} (hτ : τ ≤ 0)
    {B : Fin 3 → ℝ} {Bout BG : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG) {u : ℝ × ℝ → M}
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
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤
      asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) u one D (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ D u) xout +
        (∑ i, B i + Bout + 2 * BG) := by
  rw [associativityPerturbation_congr_right_of_le_one (hτ.trans zero_le_one) G' 0] at hE ⊢
  have h := (abs_le.1 (hω.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le hH hHs
    hHout hHouts hG hGs (fun _ ↦ rfl) contMDiff_const hL τ hB hBout hBG (BG' := 0)
      (fun _ _ ↦ by simp) hu hx hxout hE hA)).2
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos ω hL hτ H
    Hout hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

/-- *The capped asymptotic actions of a Floer solution along the members $`\tau \le 0` of the
associativity family are bounded below.* Under the hypotheses of
{name}`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_nonpos`,
other than the integrability of the energy density, let {lean}`u` solve the Floer equation
$`(du - X_{K_{\tau}})^{0,1} = 0` for almost complex structures $`J(z)` on the tangent spaces
$`T_{u(z)} M` tamed by the two-form. Then the asymptotic capped actions of the three inputs minus
that of the output, capped by the cap glued from the input caps along {lean}`u`, is at least
{lean}`-(∑ i, B i + Bout + 2 * BG)`, whatever $`\tau \le 0` and the neck length $`L > 4`. -/
theorem neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_of_nonpos
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G)) (hL : 4 < L) {τ : ℝ} (hτ : τ ≤ 0)
    {B : Fin 3 → ℝ} {Bout BG : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG : ∀ t x, |G t x| ≤ BG) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (zero.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (zero.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart one (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap zero L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap zero L D₀ D₁ u (s, 0))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    -(∑ i, B i + Bout + 2 * BG) ≤
      asymptoticCappedAction ω.val (H 0) (u ∘ realChart (zero.plumbingMap L)) zero D₀ (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (zero.plumbingMap L)) one D₁ (x 1) +
        asymptoticCappedAction ω.val (H 2) u one D (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc zero L D₀ D₁ D u) xout := by
  rw [associativityPerturbation_congr_right_of_le_one (hτ.trans zero_le_one) G' 0] at hfloer
  have h := hω.neg_sum_add_le_integral_add_of_associativityPerturbation hH hHs hHout hHouts
    hG hGs (fun _ ↦ rfl) contMDiff_const hL τ hB hBout hBG (BG' := 0)
      (fun _ _ ↦ by simp) hu hx hxout hA hJ hfloer
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_nonpos ω hL hτ H
    Hout hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

/-- *The energy identity of a member $`\tau \ge 1` of the associativity family at its capped
asymptotic orbits.* Let $`K_{\tau}`, $`\tau \ge 1`, be a member of the associativity family of
bounded period-one $`C^1` Hamiltonians on a finite-dimensional manifold with a nondegenerate
two-form, with neck length $`L > 4`, and let {lean}`u` be a map under the hypotheses of
{name}`SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_associativityPerturbation`, with
asymptotic loops $`x_i` of the inputs and {lean}`xout` of the output. Cap the inputs $`x_1`, $`x_2`
and $`x_3` as in
{name}`TauCeti.Floer.setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le`.
Then the energy of {lean}`u` is the asymptotic capped actions of the inputs, each capped by its cap
followed by {lean}`u` along its end, minus that of the output, capped by the cap glued from them
along {lean}`u` followed by {lean}`u` along the output end, minus the integrated curvature. The
member does not depend on the intermediate Hamiltonian {lean}`G` of $`(x_1 x_2) x_3`, on which
nothing is assumed. -/
theorem integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_one_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) {τ : ℝ} (hτ : 1 ≤ τ)
    {B : Fin 3 → ℝ} {Bout BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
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
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart zero (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z =
      asymptoticCappedAction ω.val (H 0) u zero D (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ D u) xout -
        ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.hamiltonianCurvature
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) z (u z) := by
  rw [associativityPerturbation_congr_left_of_nonneg (zero_le_one.trans hτ) G 0] at hE ⊢
  rw [hω.integral_floerEnergyDensity_associativityPerturbation hH hHs hHout hHouts
      (fun _ ↦ rfl) contMDiff_const hG' hG's hL τ hB hBout (BG := 0) (fun _ _ ↦ by simp)
      hBG' hu hx hxout hE hA,
    setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le ω hL hτ H Hout hu hA
      hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout]

/-- *The energy cutoff of a member $`\tau \ge 1` of the associativity family.* Under the hypotheses
of
{name}`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_one_le`,
the energy of {lean}`u` is at most the asymptotic capped actions of the three inputs minus that of
the output, plus $`\sum_i B_i + \mathrm{Bout} + 2\,\mathrm{BG}'`, whatever $`\tau \ge 1` and the
neck length $`L > 4`. -/
theorem
    integral_floerEnergyDensity_associativityPerturbation_le_asymptoticCappedAction_add_of_one_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) {τ : ℝ} (hτ : 1 ≤ τ)
    {B : Fin 3 → ℝ} {Bout BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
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
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u)
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart zero (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0)) :
    ∫ z in {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}, ω.floerEnergyDensity
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z ≤
      asymptoticCappedAction ω.val (H 0) u zero D (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ D u) xout +
        (∑ i, B i + Bout + 2 * BG') := by
  rw [associativityPerturbation_congr_left_of_nonneg (zero_le_one.trans hτ) G 0] at hE ⊢
  have h := (abs_le.1 (hω.abs_integral_floerEnergyDensity_associativityPerturbation_sub_le hH hHs
    hHout hHouts (fun _ ↦ rfl) contMDiff_const hG' hG's hL τ hB hBout (BG := 0) (fun _ _ ↦ by simp)
      hBG' hu hx hxout hE hA)).2
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le ω hL hτ H
    Hout hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

/-- *The capped asymptotic actions of a Floer solution along the members $`\tau \ge 1` of the
associativity family are bounded below.* Under the hypotheses of
{name}`integral_floerEnergyDensity_associativityPerturbation_eq_asymptoticCappedAction_of_one_le`,
other than the integrability of the energy density, let {lean}`u` solve the Floer equation
$`(du - X_{K_{\tau}})^{0,1} = 0` for almost complex structures $`J(z)` on the tangent spaces
$`T_{u(z)} M` tamed by the two-form. Then the asymptotic capped actions of the three inputs minus
that of the output, capped by the cap glued from the input caps along {lean}`u`, is at least
{lean}`-(∑ i, B i + Bout + 2 * BG')`, whatever $`\tau \ge 1` and the neck length $`L > 4`. -/
theorem neg_sum_add_le_asymptoticCappedAction_of_associativityPerturbation_of_one_le
    (hω : ω.IsNondegenerate) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) (hG' : Periodic G' 1)
    (hG's : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry G')) (hL : 4 < L) {τ : ℝ} (hτ : 1 ≤ τ)
    {B : Fin 3 → ℝ} {Bout BG' : ℝ} (hB : ∀ i t x, |H i t x| ≤ B i)
    (hBout : ∀ t x, |Hout t x| ≤ Bout) (hBG' : ∀ t x, |G' t x| ≤ BG') {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {x : Fin 3 → ℝ → M} {xout : ℝ → M}
    (hx : ∀ i (t : ℝ), Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
          zero.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x i t)))
    (hxout : ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u (Complex.equivRealProdCLM
      (inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop (𝓝 (xout t)))
    (hA : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {D₀ D₁ D : ℝ × ℝ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₀) (hD₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D₁)
    (hD : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 D)
    (h₀₁ : ∀ s, D₀ (s, 1) = D₁ (s, 0)) (h₁₀ : ∀ s, D₁ (s, 1) = D₀ (s, 0))
    (h₀ : ∀ t, D₀ (1, t) = u (realChart (one.plumbingMap L) (endChart zero (0, t))))
    (h₁ : ∀ t, D₁ (1, t) = u (realChart (one.plumbingMap L) (endChart one (0, t))))
    (hDr : ∀ t, D (1, t) = u (endChart zero (0, t)))
    (hs₀ : ∀ s, D (s, 0) = plumbedNeckCap one L D₀ D₁ u (s, 1))
    (hs₁ : ∀ s, D (s, 1) = plumbedNeckCap one L D₀ D₁ u (s, 0))
    {J : ∀ z, AlmostComplexStructure (TangentSpace I (u z))}
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      (hω.symplecticFormAt (u z)).Tames (J z))
    (hfloer : ∀ z ∈ {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z)
        (ω.perturbedMFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u z).toLinearMap) :
    -(∑ i, B i + Bout + 2 * BG') ≤
      asymptoticCappedAction ω.val (H 0) u zero D (x 0) +
        asymptoticCappedAction ω.val (H 1) (u ∘ realChart (one.plumbingMap L)) zero D₀ (x 1) +
        asymptoticCappedAction ω.val (H 2) (u ∘ realChart (one.plumbingMap L)) one D₁ (x 2) -
        asymptoticCappedAction ω.val Hout u inf (plumbedGluedDisc one L D₀ D₁ D u) xout := by
  rw [associativityPerturbation_congr_left_of_nonneg (zero_le_one.trans hτ) G 0] at hfloer
  have h := hω.neg_sum_add_le_integral_add_of_associativityPerturbation hH hHs hHout hHouts
    (fun _ ↦ rfl) contMDiff_const hG' hG's hL τ hB hBout (BG := 0) (fun _ _ ↦ by simp)
      hBG' hu hx hxout hA hJ hfloer
  have heq := setIntegral_add_sum_sub_eq_asymptoticCappedAction_associativity_of_one_le ω hL hτ H
    Hout hu hA hD₀ hD₁ hD h₀₁ h₁₀ h₀ h₁ hDr hs₀ hs₁ x xout
  linarith

end TauCeti.SmoothTwoForm.IsNondegenerate
