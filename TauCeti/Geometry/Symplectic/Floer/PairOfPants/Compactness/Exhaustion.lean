/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeckWindow
import TauCeti.Data.ENNReal.NatCastDiv
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Truncation
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.BubblingSet
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer pairs of pants on exhausting truncations converge off finitely many bubbling points

At a long-neck end of a family of Floer pairs of pants, such as the continuation family, the capping
families or the capped comparison family as their necks stretch, the solutions are Floer pairs of
pants of fixed data on larger and larger truncations $`S_T` of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` ({name}`TauCeti.ThricePuncturedSphere.truncation`). Compactness
on exhausting domains
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete`)
then gives convergence on the whole of $`S` off a set of bubbling points meeting every compact
subset of $`S` in finitely many points, but its energy thresholds depend on the compact set, so it
does not bound the number of bubbling points. This file shows that the set of bubbling points is
finite, for data that are cylindrical on the three ends.

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, $`H_q` period-one $`C^3`
Hamiltonians and $`J` structures over $`S`, $`C^2` read in the charts of $`M` and tamed by
$`\omega`, which beyond the height $`2` of each end $`q`, read in its positive end chart
$`\varphi'_q` ({name}`TauCeti.Floer.positiveEndChart`), are the end structures $`J_q(\pm t)`, smooth
almost complex structures on $`M` tamed by $`\omega`, of period one in $`t` and jointly $`C^2`. Let
$`e : M \to F` be an injective $`C^1` map, such as the Whitney embedding. There is a threshold
$`\delta > 0` depending only on these data such that for heights $`T_k \to \infty` and $`C^3` maps
$`u_k` of $`S` which on $`S_{T_k}` solve the Floer equation of the pair-of-pants datum
{forward_lean}`TauCeti.Floer.pairOfPantsPerturbation H` for $`J`, with energy at most $`E_0` there,
a subsequence converges on $`S` off a finite set $`Z` with $`\#Z \cdot \delta \le E_0`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`).

The proof follows the whole-domain theorem for a fixed pair of pants
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global`). The pair of
pants is covered by the countably many windows {name}`TauCeti.Floer.longNeckWindow`, each in some
truncation $`S_T`, whose thresholds are bounded below, and the windows are glued by the diagonal
argument ({name}`TauCeti.exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le`).

* *The core.* The points of $`S` whose signed longitudinal coordinate on every end is below $`4` lie
  in the truncation $`S_4`, where the compactness theorem in a closed manifold
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset)}`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset`
  in the namespace {name}`TauCeti.SmoothTwoForm`) applies once $`T_k \ge 4`.
* *The ends.* On each end $`q`, the images of the end windows $`\operatorname{endWindow}(2, b)`
  under $`y \mapsto \varphi'_q(y + (m, 0))`. Each lies in some truncation $`S_T`; once $`T_k \ge T`,
  the translated ends $`z \mapsto u_k(\varphi'_q(z + (m, 0)))` solve the cylindrical Floer equation
  of the end $`q` on the window, whose threshold of compactness
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_endHamiltonian_of_periodic)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_endHamiltonian_of_periodic`
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`) does not depend on $`m`.

Each window needs $`T_k` large, which $`T_k \to \infty` gives along every subsequence after
discarding finitely many terms. The energy measures of the diagonal argument are those of the
pair-of-pants datum on the truncations $`S_{T_k}`, of total at most $`E_0`.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation`:
  Floer pairs of pants on truncations $`S_{T_k}` with $`T_k \to \infty` and energy at most $`E_0`
  have a subsequence converging on the whole pair of pants off a finite set $`Z` of bubbling points
  with $`\#Z \cdot \delta \le E_0`, for a threshold $`\delta > 0` depending only on the data.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_subseq_off_finset_pairOfPants_of_eventuallyEq)}`exists_pos_forall_subseq_off_finset_pairOfPants_of_eventuallyEq`:
  the same, for maps which need not be $`C^3` on the whole pair of pants but agree near every point
  of $`S_{T_k}` with maps which are.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere
open scoped Manifold ENNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
variable (ω H J) in
/-- A Floer pair of pants on the truncation $`S_T`: a $`C^3` map {lean}`u` of $`S` solving the Floer
equation of the pair-of-pants datum of {lean}`H` for the structures {lean}`J` on $`S_T`, with
integrable energy density on $`S_T` and energy at most {lean}`E₀` there. -/
private structure IsTruncatedPantsSolution (T E₀ : ℝ) (u : ℝ × ℝ → M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal
  isComplexLinearMap : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation T,
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u
        z).toLinearMap
  integrableOn : IntegrableOn (ω.floerEnergyDensity
    (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u)
    (equivRealProdCLM.symm ⁻¹' truncation T)
  setIntegral_le : ∫ z in equivRealProdCLM.symm ⁻¹' truncation T, ω.floerEnergyDensity
    (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
    (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u z ≤ E₀

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- *The energy of a Floer pair of pants on a truncation.* A Floer pair of pants on $`S_T` of energy
at most {lean}`E₀` has nonnegative energy density on $`S_T`, $`E_0 \ge 0`, and energy at most
{lean}`E₀` over every part of $`S_T`. -/
private theorem floerEnergyDensity_nonneg_and_setLIntegral_le (hω : ω.IsNondegenerate)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {T E₀ : ℝ} {u : ℝ × ℝ → M} (hs : IsTruncatedPantsSolution ω H J T E₀ u) :
    (∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation T, 0 ≤ ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u z) ∧
      0 ≤ E₀ ∧ ∀ s ⊆ equivRealProdCLM.symm ⁻¹' truncation T, ∫⁻ z in s, ENNReal.ofReal
        (ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E₀ := by
  have hT := (isCompact_preimage_truncation T).isClosed.measurableSet
  have h0 (z : ℝ × ℝ) (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation T) :=
    floerEnergyDensity_nonneg hω
      (hJt z (preimage_truncation_subset_thricePuncturedSphereReal T hz) (u z))
      (hs.isComplexLinearMap z hz)
  refine ⟨h0, (setIntegral_nonneg hT h0).trans hs.setIntegral_le, fun s hsT ↦ ?_⟩
  refine (lintegral_mono_set hsT).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hs.integrableOn (ae_restrict_of_forall_mem hT h0)]
  exact ENNReal.ofReal_le_ofReal hs.setIntegral_le

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- *Concentration on $`S` is concentration on the truncations.* Along heights $`T_k \to \infty`,
every point of $`S` has a neighbourhood lying in $`S_{T_k}` for all large $`k`, so a measure
concentrating at a point of $`S` with density $`f_k` on $`S` concentrates there with density $`f_k`
on $`S_{T_k}`. -/
private theorem eventually_le_withDensity_truncation {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {f : ℕ → ℝ × ℝ → ℝ≥0∞} {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) {c : ℝ≥0∞}
    (h : ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, c ≤ (volume.restrict thricePuncturedSphereReal).withDensity
      (f n) N) :
    ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, c ≤
      (volume.restrict (equivRealProdCLM.symm ⁻¹' truncation (T (φ n)))).withDensity (f n) N := by
  -- `z` is an interior point of a truncation `S_R`, which lies in `S_{Tₖ}` once `Tₖ ≥ R`.
  obtain ⟨R, hR⟩ := exists_subset_interior_truncation
    (isCompact_singleton (x := equivRealProdCLM.symm z))
    (singleton_subset_iff.2 (mem_thricePuncturedSphereReal_iff.1 hz))
  have hW : equivRealProdCLM.symm ⁻¹' interior (truncation R) ∈ 𝓝 z :=
    (isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds (hR rfl)
  intro N hN
  set B := interior (N ∩ equivRealProdCLM.symm ⁻¹' interior (truncation R))
  have hBm : MeasurableSet B := isOpen_interior.measurableSet
  have hBR : B ⊆ equivRealProdCLM.symm ⁻¹' truncation R :=
    interior_subset.trans (inter_subset_right.trans (preimage_mono interior_subset))
  have hBN : B ⊆ N := interior_subset.trans inter_subset_left
  filter_upwards [h _ (interior_mem_nhds.2 (inter_mem hN hW)),
    hφ.eventually (hT.eventually_ge_atTop R)] with n hn hTn
  refine hn.trans (Eq.trans_le ?_ (measure_mono hBN))
  rw [withDensity_apply _ hBm, withDensity_apply _ hBm, Measure.restrict_restrict hBm,
    Measure.restrict_restrict hBm,
    inter_eq_left.2 (hBR.trans (preimage_truncation_subset_thricePuncturedSphereReal R)),
    inter_eq_left.2 (hBR.trans (preimage_mono (truncation_mono hTn)))]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
variable (ω H e) in
/-- Compactness on a window {lean}`Ω` with threshold {lean}`δ`, for maps $`u_k` on truncations
$`S_{T_k}` along a subsequence {lean}`ψ`: there is a further subsequence $`\varphi` along which the
maps read through {lean}`e` converge locally uniformly on {lean}`Ω` off a set $`Z`, the energy
measure on the truncations of every neighbourhood of a point of $`Z` is eventually at least
{lean}`δ`, and the energy densities are eventually bounded near every point of
$`\Omega \setminus Z`. -/
private abbrev ConvergesOnWindow (δ : ℝ) (T : ℕ → ℝ) (u : ℕ → ℝ × ℝ → M) (ψ : ℕ → ℕ)
    (Ω : Set (ℝ × ℝ)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set (ℝ × ℝ),
    (∀ z ∈ Z, ∀ N ∈ 𝓝 z, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤
      (volume.restrict (equivRealProdCLM.symm ⁻¹' truncation (T (ψ (φ n))))).withDensity
        (fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u (ψ (φ n))) y)) N) ∧
    (∀ y ∈ Ω \ Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ x ∈ N,
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (u (ψ (φ n))) x ≤ A') ∧
    ∃ v : ℝ × ℝ → F, TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (ψ (φ n))) v atTop (Ω \ Z)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- *The translated ends solve the equation of the end.* At a point $`\varphi'_q(z + (m, 0))` of the
end {lean}`q` beyond the height $`2` and inside the truncation $`S_T`, a Floer pair of pants on
$`S_T` solves the pair-of-pants equation for {lean}`J`, which is the end structure $`J_q(\pm t)`
there. So the translated end $`z \mapsto u(\varphi'_q(z + (m, 0)))` solves the cylindrical Floer
equation of the end at {lean}`z`. -/
private theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_of_truncation
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    (hJend : ∀ q (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart q ζ) = (Jq q (q.endSign * ζ.2)).almostComplexStructureAt)
    {T E₀ : ℝ} {u : ℝ × ℝ → M} (hs : IsTruncatedPantsSolution ω H J T E₀ u) {q : Puncture}
    {m : ℝ} {z : ℝ × ℝ} (h2 : 2 ≤ z.1 + m)
    (hzT : positiveEndChart q (z + (m, 0)) ∈ equivRealProdCLM.symm ⁻¹' truncation T) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((Jq q (q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (m, 0)))))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + (m, 0)))) z).toLinearMap := by
  have hzS := preimage_truncation_subset_thricePuncturedSphereReal T hzT
  have h := hs.isComplexLinearMap _ hzT
  rw [hJend q _ (by simpa using h2), Prod.snd_add, add_zero] at h
  exact SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add
    (K := pairOfPantsPerturbation H) (T₀ := 2)
    (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH q)
    (fun t ↦ (hHs q).curry_right.mdifferentiable (by norm_num)) m h2
    ((hs.contMDiffOn.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hzS)).mdifferentiableAt
      (by norm_num)) h

omit [I.Boundaryless] [CompactSpace M] in
/-- *The translated ends of a Floer pair of pants on a truncation.* Let {lean}`u` be a Floer pair of
pants on $`S_T'` of energy at most {lean}`E₀`, and let the window
$`\varphi'_q(\operatorname{endWindow}(2, b) + (m, 0))` of the end {lean}`q` lie in a truncation
$`S_T` with $`T \le T'`. Then the translated end $`z \mapsto u(\varphi'_q(z + (m, 0)))` is a $`C^3`
solution on {lean}`endWindow 2 b` of the cylindrical Floer equation of the end {lean}`q` for the
structures $`J_q(\pm t)`, with integrable energy density and energy at most {lean}`E₀`. -/
private theorem contMDiffOn_and_isComplexLinearMap_and_integral_le_window_some
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ q t, ω.Tames (Jq q t))
    (hJend : ∀ q (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart q ζ) = (Jq q (q.endSign * ζ.2)).almostComplexStructureAt)
    {T T' E₀ : ℝ} (hTT' : T ≤ T') {q : Puncture} {m : ℕ} {b : Bool}
    (hT : longNeckWindow (some (q, m, b)) ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    {u : ℝ × ℝ → M} (hs : IsTruncatedPantsSolution ω H J T' E₀ u)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))
        (endWindow 2 b) ∧
      (∀ z ∈ endWindow 2 b, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((Jq q (q.endSign * z.2)).almostComplexStructureAt
          (u (positiveEndChart q (z + ((m : ℝ), 0)))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))) (endWindow 2 b) ∧
      ∫ z in endWindow 2 b, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z ≤ E₀ := by
  have hg : ContDiff ℝ 3 fun y : ℝ × ℝ ↦ positiveEndChart q (y + ((m : ℝ), 0)) :=
    (contDiff_positiveEndChart q 3).comp (contDiff_id.add contDiff_const)
  have hm (z : ℝ × ℝ) (hz : z ∈ endWindow 2 b) := endWindow_two_add_mem_Ioi_prod_Ioo m hz
  have hTT : longNeckWindow (some (q, m, b)) ⊆ equivRealProdCLM.symm ⁻¹' truncation T' :=
    hT.trans (preimage_mono (truncation_mono hTT'))
  have hgT (z : ℝ × ℝ) (hz : z ∈ endWindow 2 b) :
      positiveEndChart q (z + ((m : ℝ), 0)) ∈ equivRealProdCLM.symm ⁻¹' truncation T' :=
    hTT (mem_longNeckWindow_some_iff.2 ⟨z, hz, rfl⟩)
  have hgS (z : ℝ × ℝ) (hz : z ∈ endWindow 2 b) :
      positiveEndChart q (z + ((m : ℝ), 0)) ∈ thricePuncturedSphereReal :=
    preimage_truncation_subset_thricePuncturedSphereReal T' (hgT z hz)
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs q).curry_right.mdifferentiable (by norm_num)
  have hud : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I u thricePuncturedSphereReal :=
    hs.contMDiffOn.mdifferentiableOn (by norm_num)
  have hwC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0))))
      (endWindow 2 b) :=
    hs.contMDiffOn.comp hg.contMDiff.contMDiffOn hgS
  have hfl' (z : ℝ × ℝ) (hz : z ∈ endWindow 2 b) :=
    isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_of_truncation hH hHs hJend hs
      (by simpa using (le_max_left (2 : ℝ) 0).trans (hm z hz).1.le) (hgT z hz)
  -- The energy of the translated end is the energy of the solution over the window.
  have hE := floerEnergyDensity_nonneg_and_setLIntegral_le hω hJt hs
  have hlin : ∫⁻ z in endWindow 2 b, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w ↦ positiveEndHamiltonian H q w.2)
      (fun z ↦ u (positiveEndChart q (z + ((m : ℝ), 0)))) z) ≤ ENNReal.ofReal E₀ := by
    rw [SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_eq
      (K := pairOfPantsPerturbation H) (T₀ := 2) q
      (fun w x hw ↦ pairOfPantsPerturbation_eq_smul_endAngularForm hw x) (hH q) hHd hud (m : ℝ)
      (isOpen_endWindow 2 b).measurableSet hm, ← longNeckWindow_some]
    exact hE.2.2 _ hTT
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry K)) :
      ContinuousOn (fun p : (ℝ × ℝ) × M ↦
        (⟨p.2, ω.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M))
        (endWindow 2 b ×ˢ univ) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hK).continuous.continuousOn
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (uncurry fun (w : ℝ × ℝ) x ↦ positiveEndHamiltonian H q w.2 x) :=
    ((contMDiff_uncurry_positiveEndHamiltonian (hHs q)).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).of_le (by norm_num)
  obtain ⟨hint', hE'⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le
    (isOpen_endWindow 2 b) subset_rfl (hwC.of_le (by norm_num)) (hX contMDiff_const) (hX hH')
    (fun z hz ↦ floerEnergyDensity_nonneg hω (hω.tames_iff.1 (hJq q _) _) (hfl' z hz)) hE.2.1 hlin
  exact ⟨hwC, hfl', hint', hE'⟩

/-- *The windows of an end, with one threshold.* For each end {lean}`q` and each {lean}`b`, there is
a threshold $`\delta > 0` such that, for Floer pairs of pants on truncations $`S_{T_k}` with
$`T_k \to \infty` and energy at most $`E_0`, every subsequence has, on each window
$`\varphi'_q(\operatorname{endWindow}(2, b) + (m, 0))` of the end, a further subsequence along which
the solutions read through {lean}`e` converge off a set at each point of which the energy measure on
the truncations of every neighbourhood is eventually at least $`\delta`, with the energy densities
eventually bounded near every other point of the window. The threshold does not depend on $`m`: the
translated ends eventually solve the equation of the end there. -/
private theorem exists_pos_forall_subseq_window_some (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ q t, ω.Tames (Jq q t))
    (hJqp : ∀ q, Periodic (Jq q) 1)
    (hJqs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq q p.1).toEndomorphism p.2)))
    (hJend : ∀ q (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart q ζ) = (Jq q (q.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (q : Puncture) (b : Bool) :
    ∃ δ > 0, ∀ ⦃T : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto T atTop atTop →
      (∀ k, IsTruncatedPantsSolution ω H J (T k) E₀ (u k)) →
      ∀ (m : ℕ) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ConvergesOnWindow ω H e δ T u ψ (longNeckWindow (some (q, m, b))) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_endHamiltonian_of_periodic
      (hH q) (hHs q) (hJq q) (hJqp q) (hJqs q) he he_inj
      (D := Icc (2 + 1) (2 + 3) ×ˢ Icc ((bif b then (1 / 2 : ℝ) else 0) - 2 / 5)
        ((bif b then 1 / 2 else 0) + 2 / 5)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨δ, hδ, fun T u E₀ hT hs m ψ hψ ↦ ?_⟩
  -- The window lies in a truncation `S_R`; once `Tₖ ≥ R`, the translated ends solve the equation
  -- of the end on the window.
  obtain ⟨D', hD', hD'S, hwD'⟩ := exists_isCompact_longNeckWindow_subset (some (q, m, b))
  obtain ⟨R, hR⟩ := exists_subset_preimage_truncation hD' hD'S
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hT.comp hψ.tendsto_atTop).eventually_ge_atTop R)
  have hk (k : ℕ) := contMDiffOn_and_isComplexLinearMap_and_integral_le_window_some hω hH hHs hJq
    hJend (hN₀ (k + N₀) (Nat.le_add_left _ _)) (hwD'.trans hR) (hs _) hJt
  obtain ⟨φ₀, hφ₀, Z, hZΩ, -, hconc, hbd, v, -, hv, -⟩ := hconv (Ω := endWindow 2 b)
    (v := fun k z ↦ u (ψ (k + N₀)) (positiveEndChart q (z + ((m : ℝ), 0))))
    (isOpen_endWindow 2 b) (endWindow_subset_Icc_prod_Icc 2 b) (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2)
  -- Read the conclusions back on `S` through the translated end chart.
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs q).curry_right.mdifferentiable (by norm_num)
  have hud (k : ℕ) : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u (ψ (k + N₀))) thricePuncturedSphereReal :=
    (hs _).contMDiffOn.mdifferentiableOn (by norm_num)
  obtain ⟨v', hv', hbd', hconc'⟩ :=
    SmoothTwoForm.exists_tendstoLocallyUniformlyOn_longNeckWindow_some_of_endWindow (hH q) hHd
      hud e m hZΩ hv hbd hconc
  have hφ : StrictMono fun n ↦ φ₀ n + N₀ := fun _ _ h ↦ Nat.add_lt_add_right (hφ₀ h) N₀
  -- Concentration on `S` is concentration on the truncations.
  exact ⟨fun n ↦ φ₀ n + N₀, hφ, _, fun z hz ↦ eventually_le_withDensity_truncation hT
    (hψ.tendsto_atTop.comp hφ.tendsto_atTop) (hconc' z hz).1 (hconc' z hz).2, hbd', v', hv'⟩

/-- *The core window, with one threshold.* There is a threshold $`\delta > 0` such that, for Floer
pairs of pants on truncations $`S_{T_k}` with $`T_k \to \infty` and energy at most $`E_0`, every
subsequence has, on the core window of $`S`, a further subsequence along which the solutions read
through {lean}`e` converge off a set at each point of which the energy measure on the truncations of
every neighbourhood is eventually at least $`\delta`, with the energy densities eventually bounded
near every other point of the core. -/
private theorem exists_pos_forall_subseq_window_none (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto T atTop atTop →
      (∀ k, IsTruncatedPantsSolution ω H J (T k) E₀ (u k)) →
      ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ConvergesOnWindow ω H e δ T u ψ (longNeckWindow none) := by
  -- By compactness of `S_4`, the structure there is uniformly tame and the vector fields bounded.
  have hD₀ := isCompact_preimage_truncation 4
  have hD₀S := preimage_truncation_subset_thricePuncturedSphereReal 4
  obtain ⟨c, hc, hc'⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (J := J) hD₀ isCompact_univ
    (fun α _ ↦ (hJ α).continuousOn.mono (prod_mono hD₀S subset_rfl))
    (fun z hz x _ ↦ hJt z (hD₀S hz) x) he
  obtain ⟨Ls, hLs⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) he hD₀ hD₀S 1
  obtain ⟨Lt, hLt⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) he hD₀ hD₀S Complex.I
  obtain ⟨δ, hδ, hcore⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (he.mdifferentiable one_ne_zero) he_inj isOpen_thricePuncturedSphereReal hD₀ hD₀S hJ
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs 1)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hH hHs Complex.I)
    (fun z hz x ↦ hJt z (hD₀S hz) x) hc (fun z hz x v ↦ hc' z hz x (mem_univ x) v)
    (fun z hz x ↦ (hLs z hz x).trans (le_max_left Ls Lt))
    (fun z hz x ↦ (hLt z hz x).trans (le_max_right Ls Lt))
  refine ⟨δ, hδ, fun T u E₀ hT hs ψ hψ ↦ ?_⟩
  -- Pass to the indices with `Tₖ ≥ 4`, where the solutions are pairs of pants on the core.
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hT.comp hψ.tendsto_atTop).eventually_ge_atTop 4)
  have hΩ := longNeckWindow_none_subset
  have hΩT (k : ℕ) : longNeckWindow none ⊆
      equivRealProdCLM.symm ⁻¹' truncation (T (ψ (k + N₀))) :=
    hΩ.trans (preimage_mono (truncation_mono (hN₀ (k + N₀) (Nat.le_add_left _ _))))
  have hTm (k : ℕ) :=
    (isCompact_preimage_truncation (T (ψ (k + N₀)))).isClosed.measurableSet
  obtain ⟨φ₀, hφ₀, Z, -, -, hconc, hbd, v, -, hv, -⟩ := hcore (Ω := longNeckWindow none)
    (u := fun k ↦ u (ψ (k + N₀))) (E₀ := E₀) (isOpen_longNeckWindow none) hΩ
    (fun k ↦ (hs _).contMDiffOn.mono (hΩ.trans hD₀S))
    (fun k z hz ↦ (hs _).isComplexLinearMap z (hΩT k hz))
    (fun k ↦ (hs _).integrableOn.mono_set (hΩT k))
    (fun k ↦ (setIntegral_mono_set (hs _).integrableOn
      (ae_restrict_of_forall_mem (hTm k) (floerEnergyDensity_nonneg_and_setLIntegral_le hω hJt
        (hs _)).1) (.of_forall (hΩT k))).trans (hs _).setIntegral_le)
  refine ⟨fun n ↦ φ₀ n + N₀, fun _ _ h ↦ Nat.add_lt_add_right (hφ₀ h) N₀, ↑Z,
    fun z hz N hN ↦ ?_, fun y hy ↦ ?_, e ∘ v, hv⟩
  · -- The core lies in the truncations.
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    have hmeas : MeasurableSet (ball z ε ∩ longNeckWindow none) :=
      measurableSet_ball.inter (isOpen_longNeckWindow none).measurableSet
    filter_upwards [hconc z hz ε hε] with n hn
    exact TauCeti.MeasureTheory.ofReal_le_withDensity_of_le_setIntegral hmeas
      (inter_subset_right.trans (hΩT _)) (inter_subset_left.trans hεN) hn
  · -- Bounds on compact sets give bounds near every point of the core off `Z`.
    exact forall_exists_mem_nhds_eventually_forall_le_of_isCompact
      ((isOpen_longNeckWindow none).sdiff Z.finite_toSet.isClosed)
      (fun K hK hKO ↦ (hbd K hK hKO).imp fun _ hA ↦ .of_forall hA) y hy

/-- *All the windows, with one threshold.* There is a threshold $`\delta > 0` such that, for Floer
pairs of pants on truncations $`S_{T_k}` with $`T_k \to \infty` and energy at most $`E_0`, every
subsequence has, on each window of $`S`, a further subsequence along which the solutions read
through {lean}`e` converge off a set at each point of which the energy measure on the truncations of
every neighbourhood is eventually at least $`\delta`, with the energy densities eventually bounded
near every other point of the window. -/
private theorem exists_pos_forall_subseq_window (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ q t, ω.Tames (Jq q t))
    (hJqp : ∀ q, Periodic (Jq q) 1)
    (hJqs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq q p.1).toEndomorphism p.2)))
    (hJend : ∀ q (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart q ζ) = (Jq q (q.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto T atTop atTop →
      (∀ k, IsTruncatedPantsSolution ω H J (T k) E₀ (u k)) →
      ∀ (i : Option (Puncture × ℕ × Bool)) ⦃ψ : ℕ → ℕ⦄, StrictMono ψ →
        ConvergesOnWindow ω H e δ T u ψ (longNeckWindow i) := by
  obtain ⟨δc, hδc, hcore⟩ := exists_pos_forall_subseq_window_none hω hH hHs hJ hJt he he_inj
  choose δe hδe hend using fun p : Puncture × Bool ↦
    exists_pos_forall_subseq_window_some hω hH hHs hJt hJq hJqp hJqs hJend he he_inj p.1 p.2
  -- The least of the thresholds of the core and of the windows of the ends serves them all.
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i : Option (Puncture × Bool) ↦ i.elim δc δe
  refine ⟨i₀.elim δc δe, by rcases i₀ with _ | p; exacts [hδc, hδe p],
    fun T u E₀ hT hs i ψ hψ ↦ ?_⟩
  rcases i with _ | ⟨q, m, b⟩
  · obtain ⟨φ, hφ, Z, hc, hb, v, hv⟩ := hcore hT hs hψ
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hc z hz N hN).mono fun _ hn ↦
      (ENNReal.ofReal_le_ofReal (hi₀ none)).trans hn, hb, v, hv⟩
  · obtain ⟨φ, hφ, Z, hc, hb, v, hv⟩ := hend (q, b) hT hs m hψ
    exact ⟨φ, hφ, Z, fun z hz N hN ↦ (hc z hz N hN).mono fun _ hn ↦
      (ENNReal.ofReal_le_ofReal (hi₀ (some (q, b)))).trans hn, hb, v, hv⟩

/-- *Floer pairs of pants on exhausting truncations converge off finitely many bubbling points.* Let
{lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let $`H_q` be period-one
$`C^3` Hamiltonians, and let {lean}`J` be structures on the tangent spaces of {lean}`M` over the
pair of pants $`S`, $`C^2` read in the chart at every point of {lean}`M` and tamed by {lean}`ω`,
which beyond the height $`2` of each end $`q`, read in its positive end chart $`\varphi'_q`, are the
end structures $`J_q(\pm t)`: smooth almost complex structures on {lean}`M` tamed by {lean}`ω`, of
period one in $`t` and jointly $`C^2` on $`\mathbb{R} \times M`. Let $`e : M \to F` be an injective
$`C^1` map into a normed space, such as the Whitney embedding. There is a threshold $`\delta > 0`
with the following property. Let $`T_k \to \infty`, and let $`u_k` be $`C^3` maps from $`S` to
{lean}`M` which on the truncation $`S_{T_k}` solve the Floer equation of the pair-of-pants datum of
{lean}`H` for {lean}`J`, with integrable energy density and energy at most $`E_0` there. Then there
are a subsequence $`\varphi`, a finite set $`Z \subseteq S` with $`\#Z \cdot \delta \le E_0` and a
map $`v`, continuous on $`S \setminus Z`, such that along $`\varphi`

* every disc about a point of $`Z` eventually carries energy at least $`\delta` in
  $`S_{T_{\varphi(n)}}`;
* the energy densities are eventually bounded near every point of $`S \setminus Z`;
* the solutions converge to $`v` on $`S \setminus Z`, locally uniformly after applying {lean}`e` and
  pointwise in {lean}`M`.

No condition is put on the images of the solutions, and outside the truncations only regularity is
required: neither the Floer equation nor an energy bound. The energy that escapes along the ends is
not seen by $`v`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ q t, ω.Tames (Jq q t))
    (hJqp : ∀ q, Periodic (Jq q) 1)
    (hJqs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq q p.1).toEndomorphism p.2)))
    (hJend : ∀ q (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart q ζ) = (Jq q (q.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto T atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation (T k),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
            z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k))
        (equivRealProdCLM.symm ⁻¹' truncation (T k))) →
      (∀ k, ∫ z in equivRealProdCLM.symm ⁻¹' truncation (T k), ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
          E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation (T (φ n)), ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- One threshold serves the core and the windows of every end.
  obtain ⟨δ, hδ, hwin⟩ :=
    exists_pos_forall_subseq_window hω hH hHs hJ hJt hJq hJqp hJqs hJend he he_inj
  refine ⟨δ, hδ, fun T u E₀ hT hu hfl hint hle ↦ ?_⟩
  have hs (k : ℕ) : IsTruncatedPantsSolution ω H J (T k) E₀ (u k) :=
    ⟨hu k, hfl k, hint k, hle k⟩
  have hE (k : ℕ) := floerEnergyDensity_nonneg_and_setLIntegral_le hω hJt (hs k)
  have hTm (k : ℕ) := (isCompact_preimage_truncation (T k)).isClosed.measurableSet
  -- Assemble the windows by the diagonal argument, for the energy measures on the truncations.
  obtain ⟨φ, Z, g, hφ, hZ, hcard, hconc, hbd, hconv⟩ :=
    exists_tendstoLocallyUniformlyOn_subseq_off_finset_iUnion_of_le isOpen_longNeckWindow
      (F := fun k ↦ e ∘ u k) (G := fun k ↦ ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k))
      (μ := fun k ↦ (volume.restrict (equivRealProdCLM.symm ⁻¹' truncation (T k))).withDensity
        fun y ↦ ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) y))
      (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top
      (fun k ↦ (measure_mono (subset_univ _)).trans (by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (hE k).2.2 _ subset_rfl))
      fun i ψ hψ ↦ hwin hT hs i hψ
  rw [iUnion_longNeckWindow] at hZ hbd hconv
  -- The limit is continuous, and it is read back in `M` through the embedding `e`.
  obtain ⟨v, hv, hev, hpt⟩ := hconv.exists_tendsto_of_comp he.continuous he_inj
    (.of_forall fun n ↦ (he.continuous.comp_continuousOn (hu _).continuousOn).mono
      sdiff_subset)
  refine ⟨φ, Z, v, hφ, hZ, (ENNReal.natCast_mul_ofReal_le_ofReal_iff (hE 0).2.1).1 hcard,
    fun z hz ε hε ↦ ?_, hbd, hv, hev, hpt⟩
  -- The energy measure of a disc is the energy over its part in the truncation.
  filter_upwards [hconc z hz _ (ball_mem_nhds z hε)] with n hn
  exact TauCeti.MeasureTheory.le_setIntegral_of_ofReal_le_withDensity measurableSet_ball
    (hTm _) ((hint _).mono_set inter_subset_right) (fun y hy ↦ (hE _).1 y hy.2) hn

/-- *Floer pairs of pants on exhausting truncations, through maps agreeing with them near the
truncations.* The theorem for Floer pairs of pants on exhausting truncations, for maps $`u_k` which
need not be $`C^3` on the whole pair of pants $`S` but agree near every point of the truncation
$`S_{T_k}` with maps $`u'_k` which are. The conclusions are those of that theorem, for the $`u_k`.
-/
theorem exists_pos_forall_subseq_off_finset_pairOfPants_of_eventuallyEq
    (hω : ω.IsNondegenerate) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H r)))
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    {Jq : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃T : ℕ → ℝ⦄ ⦃u u' : ℕ → ℝ × ℝ → M⦄ ⦃E₀ : ℝ⦄, Tendsto T atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u' k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation (T k), u' k =ᶠ[𝓝 z] u k) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation (T k),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
            z).toLinearMap) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k))
        (equivRealProdCLM.symm ⁻¹' truncation (T k))) →
      (∀ k, ∫ z in equivRealProdCLM.symm ⁻¹' truncation (T k), ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
          E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation (T (φ n)), ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation
      hH hHs hJ hJt hJq hJqp hJqs hJend he he_inj
  refine ⟨δ, hδ, fun T u u' E₀ hT hu' hagree hfl hint hle ↦ ?_⟩
  have hTm (k : ℕ) := (isCompact_preimage_truncation (T k)).isClosed.measurableSet
  -- On the truncations the energy densities of `u'ₖ` and of `uₖ` agree.
  have hρ (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation (T k)) :
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u' k) z =
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z :=
    ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hagree k z hz)
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hev, hpt⟩ := hconv hT hu'
    (fun k z hz ↦ ω.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _ (hagree k z hz)
      (hfl k z hz))
    (fun k ↦ (hint k).congr_fun (fun z hz ↦ (hρ k z hz).symm) (hTm k))
    (fun k ↦ (setIntegral_congr_fun (hTm k) (hρ k)).trans_le (hle k))
  -- Every point of `S` has a neighbourhood in a truncation `S_R`, which lies in `S_{T (φ n)}`
  -- for all large `n`; near its points `u' (φ n)` and `u (φ n)` then agree.
  have hloc (y : ℝ × ℝ) (hy : y ∈ thricePuncturedSphereReal) : ∃ W ∈ 𝓝 y, ∀ᶠ n in atTop,
      ∀ w ∈ W, u' (φ n) =ᶠ[𝓝 w] u (φ n) := by
    obtain ⟨R, hR⟩ := exists_subset_interior_truncation
      (isCompact_singleton (x := equivRealProdCLM.symm y))
      (singleton_subset_iff.2 (mem_thricePuncturedSphereReal_iff.1 hy))
    refine ⟨equivRealProdCLM.symm ⁻¹' truncation R, mem_of_superset
      ((isOpen_interior.preimage equivRealProdCLM.symm.continuous).mem_nhds (hR rfl))
      (preimage_mono interior_subset), ?_⟩
    filter_upwards [(hT.comp hφ.tendsto_atTop).eventually_ge_atTop R] with n hn w hw
    exact hagree _ w (preimage_mono (truncation_mono hn) hw)
  refine ⟨φ, Z, v, hφ, hZ, hcard, fun z hz ε hε ↦ ?_, fun y hy ↦ ?_, hv, ?_, fun y hy ↦ ?_⟩
  · filter_upwards [hconc z hz ε hε] with n hn
    rwa [setIntegral_congr_fun (measurableSet_ball.inter (hTm _)) fun y hy ↦ hρ _ y hy.2] at hn
  · obtain ⟨N, hN, A', hA'⟩ := hbd y hy
    obtain ⟨W, hW, hWe⟩ := hloc y hy.1
    refine ⟨N ∩ W, inter_mem hN hW, A', ?_⟩
    filter_upwards [hA', hWe] with n hn hnW w hw
    rw [← ω.floerEnergyDensity_congr_of_eventuallyEq _ _ (hnW w hw.2)]
    exact hn w hw.1
  · intro U hU y hy
    obtain ⟨t, ht, hte⟩ := hev U hU y hy
    obtain ⟨W, hW, hWe⟩ := hloc y hy.1
    refine ⟨t ∩ W, inter_mem ht (mem_nhdsWithin_of_mem_nhds hW), ?_⟩
    filter_upwards [hte, hWe] with n hn hnW w hw
    simpa only [comp_apply, (hnW w hw.2).eq_of_nhds] using hn w hw.1
  · obtain ⟨W, hW, hWe⟩ := hloc y hy.1
    refine (hpt y hy).congr' ?_
    filter_upwards [hWe] with n hn
    exact (hn y (mem_of_mem_nhds hW)).eq_of_nhds

end TauCeti.SmoothTwoForm.IsNondegenerate
