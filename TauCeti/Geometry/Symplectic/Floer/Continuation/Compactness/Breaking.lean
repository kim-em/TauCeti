/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Continuation.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuation cylinders in a closed manifold break off Floer cylinders at both ends

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, such as a closed symplectic
manifold, and let $`H_0`, $`H_1` be Hamiltonians of period one in time. A continuation cylinder from
$`H_0` to $`H_1` is a map $`u : \mathbb{R} \times \mathbb{R} \to M` of period one in $`t` solving
the Floer equation $`\partial_s u + J_z(u) (\partial_t u - X_{H_z}(u)) = 0` for the continuation
homotopy $`H_{(s, t)} = H_0(t) + \beta(s) (H_1(t) - H_0(t))`
({name}`TauCeti.Floer.continuationHomotopy`), with almost complex structures $`J_z` tamed by
$`\omega`, of period one in $`t`, equal to $`J(0, t)` for $`s \le 0` and to $`J(1, t)` for
$`s \ge 1`. Continuation cylinders define the continuation maps between Floer complexes.

A sequence of continuation cylinders of energy at most $`E_0` converges off finitely many bubbling
points to a continuation cylinder of finite energy
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`), which
runs between an orbit of $`H_0` and an orbit of $`H_1`
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.LimitOrbit`). Energy
may also escape along either end, where Floer cylinders of $`H_0` or of $`H_1` break off. This file
finds them.

* *The positive end.* For $`s \ge 1` the data are $`H_1(t) dt` and $`J(1, t)`, so each $`u_k` is a
  Floer half-cylinder of these data on $`s \ge 1`, with energy at most $`E_0` there. Read at heights
  $`R_k \to \infty`, the translates $`u_k(s + R_k, t)` converge, off the translates $`Z + (0, n)` of
  a finite set $`Z`, to a Floer cylinder of $`H_1` and $`J(1, t)` of energy at most $`E_0`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_continuationHomotopy)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_continuationHomotopy`),
  which runs between two orbits of $`H_1` when they are nondegenerate
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_continuationHomotopy)}`exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_continuationHomotopy`).
* *The negative end.* The point reflection $`(s, t) \mapsto (-s, -t)` exchanges the two ends
  ({module}`TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection`): the reflected cylinders
  $`w \mapsto u_k(-w)` solve the reflected equation, and for $`s \ge 0` its data are the reflected
  Hamiltonian $`-H_0(-t)` and the structures $`J(0, -t)`, with the same energy over the strip
  ({name}`TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_comp_neg_univ_prod_Ico`). So the
  negative end, read in the coordinates $`w \mapsto -w` in which it is a positive end, is the
  positive end of the reflected cylinders: the translates $`u_k(-(z + (R_k, 0)))` converge to a
  Floer cylinder of $`-H_0(-t)` and $`J(0, -t)` of energy at most $`E_0`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_neg_add_continuationHomotopy)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_neg_add_continuationHomotopy`),
  which runs between two orbits of $`-H_0(-t)` when they are nondegenerate
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_neg_add_continuationHomotopy)}`exists_pos_forall_exists_mem_periodicSolutions_off_translates_neg_add_continuationHomotopy`).
  Reflected back, $`w \mapsto v(-w)` is a Floer cylinder of $`H_0` and $`J(0, t)`
  ({name}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`), and its orbits
  are those of $`v` run backwards
  ({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

Both ends are instances of the breaking of Floer half-cylinders,
{module}`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`. Only the end Hamiltonian and the
end structures need to be regular; nothing is assumed of $`J` between the ends beyond tameness. All
results are in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

These are the first levels of the broken limit along the two ends. That consecutive levels meet is
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`; the bubbles at
the points of $`Z` are not treated here. The reductions of the two ends to Floer half-cylinders,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one)}`floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one`
and
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero)}`floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero`,
also give the whole chain of levels along each end, with heights at which the energy concentrates,
separated by windows of small energy
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.BrokenLimit`).

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and Floer breaking at the ends.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F} {H₀ H₁ : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- *A continuation cylinder is a Floer half-cylinder of {lean}`H₁` on $`s \ge 1`.* A continuation
cylinder from {lean}`H₀` to {lean}`H₁` for structures tamed by {lean}`ω`, with integrable energy
density over the strip $`\mathbb{R} \times [0, 1)` and energy at most {lean}`E₀` there, solves the
Floer equation for $`H_1(t) dt` and $`J(1, t)` on the half-cylinder $`s \ge 1`, with integrable
energy density over the half-strip $`[1, \infty) \times [0, 1)` and energy at most {lean}`E₀` there.
-/
theorem floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one
    (hω : ω.IsNondegenerate) (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) {u : ℝ × ℝ → M} {E₀ : ℝ}
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u)
      (univ ×ˢ Ico 0 1))
    (hE : ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z ≤ E₀) :
    (∀ z, 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (1, z.2) (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u) (Ici 1 ×ˢ Ico 0 1) ∧
      ∫ z in Ici 1 ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u z ≤ E₀ := by
  obtain ⟨hint', hE'⟩ := integrableOn_and_setIntegral_prod_le_of_subset hω hJt MeasurableSet.univ
    (subset_univ (Ici 1)) (fun z _ ↦ hfl z) hint hE
  -- On the half-cylinder `s ≥ 1` the continuation homotopy is `H₁`.
  have hK (z : ℝ × ℝ) (hz : 1 ≤ z.1) : continuationHomotopy H₀ H₁ z = H₁ z.2 :=
    funext (continuationHomotopy_of_one_le hz)
  have hρ : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u)
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u) (Ici 1 ×ˢ Ico 0 1) :=
    fun z hz ↦ ω.floerEnergyDensity_congr_perturbation u rfl (hK z hz.1)
  have hm : MeasurableSet (Ici (1 : ℝ) ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ici.prod measurableSet_Ico
  exact ⟨fun z hz ↦ ω.isComplexLinearMap_continuationHomotopy_of_one_le hJ₁ hz (hfl z),
    hint'.congr_fun hρ hm, (setIntegral_congr_fun hm hρ).symm.trans_le hE'⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- *A reflected continuation cylinder is a Floer half-cylinder of $`-H_0(-t)` on $`s \ge 0`.* Let
{lean}`u` be a continuation cylinder from {lean}`H₀` to {lean}`H₁`, both of period one in time, of
period one in $`t`, for structures tamed by {lean}`ω` and equal to $`J(0, t)` for $`s \le 0`, with
integrable energy density over the strip $`\mathbb{R} \times [0, 1)` and energy at most {lean}`E₀`
there. Then the reflected map $`w \mapsto u(-w)` solves the Floer equation for the reflected
Hamiltonian $`-H_0(-t)` and the structures $`J(0, -t)` on the half-cylinder $`s \ge 0`, with
integrable energy density over the half-strip $`[0, \infty) \times [0, 1)` and energy at most
{lean}`E₀` there; it has period one in $`t`. -/
theorem floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero
    (hω : ω.IsNondegenerate) (hH₀per : Periodic H₀ 1) (hH₁per : Periodic H₁ 1)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t)) {u : ℝ × ℝ → M} {E₀ : ℝ}
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u)
      (univ ×ˢ Ico 0 1))
    (hE : ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z ≤ E₀) :
    (∀ z, 0 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (0, -z.2) (u (-z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (fun w ↦ u (-w))
          z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) fun w ↦ u (-w))
        (Ici 0 ×ˢ Ico 0 1) ∧
      ∫ z in Ici 0 ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (fun w ↦ u (-w)) z ≤ E₀ ∧
      ∀ s t, u (-(s, t + 1)) = u (-(s, t)) := by
  -- The reflected cylinder solves the reflected continuation equation everywhere, with the same
  -- energy over the strip.
  have hs : ∀ (w : ℝ × ℝ) (x : M), (fun _ _ ↦ (0 : ℝ)) w x = -(fun _ _ ↦ (0 : ℝ)) (-w) x :=
    fun _ _ ↦ neg_zero.symm
  have ht : ∀ (w : ℝ × ℝ) (x : M), (fun w x ↦ -continuationHomotopy H₀ H₁ (-w) x) w x =
      -continuationHomotopy H₀ H₁ (-w) x := fun _ _ ↦ rfl
  have hfl' (z : ℝ × ℝ) : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (-z) (u (-z)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -continuationHomotopy H₀ H₁ (-w) x)
        (fun w ↦ u (-w)) z).toLinearMap :=
    (ω.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff u z _ hs ht).2 (by simpa using hfl (-z))
  have hKper := continuationHomotopy_add_one hH₀per hH₁per
  obtain ⟨hint', hE'⟩ := integrableOn_and_setIntegral_prod_le_of_subset hω (fun z ↦ hJt (-z))
    MeasurableSet.univ (subset_univ (Ici 0)) (fun z _ ↦ hfl' z)
    ((ω.integrableOn_floerEnergyDensity_comp_neg_univ_prod_Ico_iff u hs ht hper
      (fun _ _ ↦ rfl) hKper).2 hint)
    ((ω.setIntegral_floerEnergyDensity_comp_neg_univ_prod_Ico u hs ht hper
      (fun _ _ ↦ rfl) hKper).trans_le hE)
  -- On the half-cylinder `s ≥ 0` the reflected continuation homotopy is the reflection of `H₀`.
  have hK (z : ℝ × ℝ) (hz : 0 ≤ z.1) :
      (fun x ↦ -continuationHomotopy H₀ H₁ (-z) x) = fun x ↦ -H₀ (-z.2) x :=
    funext fun x ↦ by rw [continuationHomotopy_of_nonpos (by simpa using hz), Prod.snd_neg]
  have hρ : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ -continuationHomotopy H₀ H₁ (-w) x) fun w ↦ u (-w))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) fun w ↦ u (-w))
      (Ici 0 ×ˢ Ico 0 1) :=
    fun z hz ↦ ω.floerEnergyDensity_congr_perturbation _ rfl (hK z hz.1)
  have hm : MeasurableSet (Ici (0 : ℝ) ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ici.prod measurableSet_Ico
  refine ⟨fun z hz ↦ ?_, hint'.congr_fun hρ hm, (setIntegral_congr_fun hm hρ).symm.trans_le hE',
    fun s t ↦ ?_⟩
  · have hJz := hJ₀ (-z).1 (-z).2 (by rw [Prod.fst_neg]; linarith)
    rw [Prod.mk.eta, Prod.snd_neg] at hJz
    have h := hfl' z
    rwa [ω.perturbedMFDeriv_congr_perturbation (Kt' := fun w x ↦ -H₀ (-w.2) x) _ rfl (hK z hz),
      hJz] at h
  · rw [Prod.neg_mk, Prod.neg_mk, ← hper (-s) (-(t + 1)), neg_add, neg_add_cancel_right]

/-- *At their positive end, continuation cylinders in a closed manifold break off a Floer cylinder
of {lean}`H₁`.* Let {lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold
{lean}`M`, let {lean}`H₀` and {lean}`H₁` be Hamiltonians, {lean}`H₁` of period one in time and
$`C^3`, and let $`J(z, x)` be almost complex structures on the tangent spaces of {lean}`M`, tamed by
{lean}`ω` and equal to $`J(1, t)` for $`s \ge 1`, where the end structures $`J(1, t)` are of period
one in $`t` and $`C^2` in the charts of {lean}`M`. Let $`e : M \to F` be an injective $`C^1` map
into a normed space, such as the Whitney embedding. There is a threshold $`\delta > 0` with the
following property. Let $`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth continuation cylinders
from {lean}`H₀` to {lean}`H₁`, of period one in $`t`, with integrable energy density over the strip
$`\mathbb{R} \times [0, 1)` and energy at most $`E_0` there, and let $`R_k \to \infty` be heights.
Then there are a subsequence $`\varphi`, a finite set $`Z` in the strip with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t` such that, along $`\varphi`, for
the translates $`v_k(z) = u_k(z + (R_k, 0))` and writing {lean}`G` for the complement of the
translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for $`H_1(t) dt`;
* $`v` is $`C^1` on {lean}`G`, and the translates converge to $`v` on {lean}`G`, locally uniformly
  after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J(1, t)(v) (\partial_t v - X_{H_1(t)}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁))
    (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (fun w ↦ u (φ n) (w + (R (φ n), 0))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (z + (R (φ n), 0))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (w + (R (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (1, y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v y ≤ E₀ := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici hH₁
      hH₁per (contDiffOn_almostComplexInChartAt_of_snd hJ₁s) (fun t x ↦ hJt _ x) hJ₁per he he_inj
  refine ⟨δ, hδ, fun u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  -- On `s ≥ 1` the cylinders are Floer half-cylinders of `H₁` and `J(1, t)`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one hω hJt hJ₁ (hfl k)
      (hint k) (hE k)
  exact h hR (sub_one_lt 1) (fun k ↦ (hu k).contMDiffOn) hper (fun k ↦ (hend k).1)
    (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2

/-- *At their positive end, continuation cylinders in a closed manifold break off a Floer cylinder
of {lean}`H₁` between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_continuationHomotopy`,
let moreover {lean}`H₁` be $`C^4`, the end structures $`J(1, t)` be $`C^3` in the charts of
{lean}`M`, {lean}`e` have injective differential into a finite-dimensional space, and let every
one-periodic orbit of {lean}`H₁` be nondegenerate. There is a threshold $`\delta > 0` with the
following property. Let $`u_k` be smooth continuation cylinders from {lean}`H₀` to {lean}`H₁`, of
period one in $`t`, with integrable energy density over the strip $`\mathbb{R} \times [0, 1)` and
energy at most $`E_0` there, and let $`R_k \to \infty` be heights. Then there are a subsequence
$`\varphi`, a finite set $`Z` in the strip with $`\#Z \cdot \delta \le E_0`, and a map $`v` of
period one in $`t`, $`C^1` off the translates $`Z + (0, n)` of $`Z` and solving there the Floer
equation for $`H_1(t) dt` and $`J(1, t)`, whose energy density is integrable over the strip with
integral at most $`E_0`, such that the translates $`u_{\varphi n}(z + (R_{\varphi n}, 0))` converge
to $`v` off the translates of $`Z`, locally uniformly after applying {lean}`e`, and the loops of
$`v` converge uniformly after applying {lean}`e`, and pointwise in {lean}`M`, to a one-periodic
orbit $`x_-` of {lean}`H₁` as $`s \to -\infty` and to a one-periodic orbit $`x_+` of {lean}`H₁` as
$`s \to \infty`.
-/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_continuationHomotopy
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁)) (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (1, y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici hH₁
      hH₁per (contDiffOn_almostComplexInChartAt_of_snd hJ₁s) (fun t x ↦ hJt _ x)
      hJ₁per he he_inj hde hnd
  refine ⟨δ, hδ, fun u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  -- On `s ≥ 1` the cylinders are Floer half-cylinders of `H₁` and `J(1, t)`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one hω hJt hJ₁ (hfl k)
      (hint k) (hE k)
  exact h hR (sub_one_lt 1) (fun k ↦ (hu k).contMDiffOn) hper (fun k ↦ (hend k).1)
    (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2

/-- *At their negative end, continuation cylinders in a closed manifold break off a Floer cylinder
of {lean}`H₀`.* Let {lean}`ω` be a nondegenerate two-form on a compact boundaryless manifold
{lean}`M`, let {lean}`H₀` and {lean}`H₁` be Hamiltonians of period one in time, {lean}`H₀` of class
$`C^3`, and let $`J(z, x)` be almost complex structures on the tangent spaces of {lean}`M`, tamed by
{lean}`ω` and equal to $`J(0, t)` for $`s \le 0`, where the end structures $`J(0, t)` are of period
one in $`t` and $`C^2` in the charts of {lean}`M`. Let $`e : M \to F` be an injective $`C^1` map
into a normed space, such as the Whitney embedding. There is a threshold $`\delta > 0` with the
following property. Let $`u_k : \mathbb{R} \times \mathbb{R} \to M` be smooth continuation cylinders
from {lean}`H₀` to {lean}`H₁`, of period one in $`t`, with integrable energy density over the strip
$`\mathbb{R} \times [0, 1)` and energy at most $`E_0` there, and let $`R_k \to \infty` be heights.
Read the negative end in the reflected coordinates $`w \mapsto -w`, in which it is a positive end,
through the translates $`v_k(z) = u_k(-(z + (R_k, 0)))`. Then there are a subsequence $`\varphi`, a
finite set $`Z` in the strip with $`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`
such that, along $`\varphi`, writing {lean}`G` for the complement of the translates $`Z + (0, n)` of
$`Z`, the conclusions of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_continuationHomotopy`
hold for the reflected end data: the reflected Hamiltonian $`-H_0(-t)` and the structures
$`J(0, -t)`. In particular $`v` solves
$`\partial_s v + J(0, -t)(v) (\partial_t v - X_{-H_0(-t)}(v)) = 0` on {lean}`G`, with energy at most
$`E_0` over the strip, so that $`w \mapsto v(-w)` is a Floer cylinder of {lean}`H₀` and $`J(0, t)`.
-/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_neg_add_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₀per : Periodic H₀ 1) (hH₁per : Periodic H₁ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (fun w ↦ u (φ n) (-(w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (-(w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (-(z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (-(w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (0, -y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v y ≤ E₀ := by
  obtain ⟨hH₀', hH₀per', hJ₀s'⟩ :=
    contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg hH₀ hH₀per hJ₀s
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hH₀' hH₀per' hJ₀s' (fun t x ↦ hJt _ x) hJ₀per.comp_neg he he_inj
  refine ⟨δ, hδ, fun u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  -- The reflected cylinders are Floer half-cylinders of `-H₀(-t)` and `J(0, -t)` on `s ≥ 0`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero hω hH₀per
      hH₁per hJt hJ₀ (hper k) (hfl k) (hint k) (hE k)
  exact h hR (u := fun k w ↦ u k (-w)) (sub_one_lt 0)
    (fun k ↦ ((hu k).comp contDiff_neg.contMDiff).contMDiffOn) (fun k ↦ (hend k).2.2.2)
    (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2.1

/-- *At their negative end, continuation cylinders in a closed manifold break off a Floer cylinder
of {lean}`H₀` between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_neg_add_continuationHomotopy`,
let moreover {lean}`H₀` be $`C^4`, the end structures $`J(0, t)` be $`C^3` in the charts of
{lean}`M`, {lean}`e` have injective differential into a finite-dimensional space, and let every
one-periodic orbit of the reflected Hamiltonian $`-H_0(-t)` be nondegenerate. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be smooth continuation cylinders from
{lean}`H₀` to {lean}`H₁`, of period one in $`t`, with integrable energy density over the strip
$`\mathbb{R} \times [0, 1)` and energy at most $`E_0` there, and let $`R_k \to \infty` be heights.
Then there are a subsequence $`\varphi`, a finite set $`Z` in the strip with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`, $`C^1` off the translates
$`Z + (0, n)` of $`Z` and solving there the Floer equation for $`-H_0(-t) dt` and $`J(0, -t)`, whose
energy density is integrable over the strip with integral at most $`E_0`, such that the reflected
translates $`u_{\varphi n}(-(z + (R_{\varphi n}, 0)))` converge to $`v` off the translates of $`Z`,
locally uniformly after applying {lean}`e`, and the loops of $`v` converge uniformly after applying
{lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit $`x_-` of $`-H_0(-t)` as
$`s \to -\infty` and to a one-periodic orbit $`x_+` of $`-H_0(-t)` as $`s \to \infty`. Reflected
back, $`w \mapsto v(-w)` runs from the orbit $`t \mapsto x_+(-t)` of {lean}`H₀` to the orbit
$`t \mapsto x_-(-t)` of {lean}`H₀`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_neg_add_continuationHomotopy
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (-(w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (0, -y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨hH₀', hH₀per', hJ₀s'⟩ :=
    contMDiff_and_periodic_and_contDiffOn_almostComplexInChartAt_neg hH₀ hH₀per hJ₀s
  obtain ⟨δ, hδ, h⟩ := hω.exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hH₀' hH₀per' hJ₀s' (fun t x ↦ hJt _ x) hJ₀per.comp_neg he he_inj hde hnd
  refine ⟨δ, hδ, fun u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  -- The reflected cylinders are Floer half-cylinders of `-H₀(-t)` and `J(0, -t)` on `s ≥ 0`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero hω hH₀per
      hH₁per hJt hJ₀ (hper k) (hfl k) (hint k) (hE k)
  exact h hR (u := fun k w ↦ u k (-w)) (sub_one_lt 0)
    (fun k ↦ ((hu k).comp contDiff_neg.contMDiff).contMDiffOn) (fun k ↦ (hend k).2.2.2)
    (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2.1

end TauCeti.SmoothTwoForm.IsNondegenerate
