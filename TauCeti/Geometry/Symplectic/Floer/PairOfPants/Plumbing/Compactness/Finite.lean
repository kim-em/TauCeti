/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Clamp
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely many bubbling points on the pieces of plumbed four-punctured spheres

Plumb the output end at $`\infty` of a pair of pants $`S'`, with Hamiltonians $`\mathit{Ha}`, into
the input end $`q \ne \infty` of a pair of pants $`S`, with Hamiltonians
$`\mathit{Hb}(q) = \mathit{Ha}(\infty)`, along a neck of length $`L`. The result is the
four-punctured sphere $`\Sigma_L = \mathbb{C} \setminus \{0, 1, \psi_L(1)\}`, for the plumbing map
$`\psi_L` given by {name}`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap` applied to $`q` and
$`L`, with the plumbed perturbation {name}`TauCeti.Floer.plumbedPerturbation`. As $`L \to \infty`
these domains break into the two pairs of pants: this is the broken-product end of the one-parameter
family of four-punctured spheres behind the associativity of the pair-of-pants product. In a closed
manifold $`M`, solutions of bounded energy converge on the whole of both pieces off sets of bubbling
points meeting every compact subset of $`S` in finitely many points
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Global")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_plumbedPerturbation`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`), but the energy thresholds of that
exhaustion argument depend on the compact set, so it does not bound the number of bubbling points.
This file gives a separate theorem, for structures cylindrical on the three ends of both pieces: for
solutions of Floer energy at most $`E`, its own subsequence converges on each whole piece off finite
bubbling sets of at most $`E / \delta` points each, for a threshold $`\delta > 0` depending only on
the data.

The theorem for Floer pairs of pants on exhausting truncations
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPants_of_truncation`
in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exhaustion`) asks for maps
which are $`C^3` on the whole pair of pants. A solution $`u_k` on $`\Sigma_{L_k}` is not defined at
$`\psi_{L_k}(1)`, deep in the end $`q` of $`S`, and $`u_k \circ \psi_{L_k}` is not defined at the
preimage of the other input of $`S`, far out on the end at $`\infty` of $`S'`. The theorem is
therefore applied to the clamped maps $`u_k \circ c_{L_k}` and $`u_k \circ c'_{L_k}`, for the inner
and outer clamps of the plumbed sphere ({name}`TauCeti.Floer.plumbedInnerClamp`,
{name}`TauCeti.Floer.plumbedOuterClamp`), which are $`C^3` on the whole pair of pants and agree with
$`u_k` and $`u_k \circ \psi_{L_k}` near every point of the truncation $`S_{L_k/2 - 2}`. There the
solutions solve the Floer equations of the two pairs of pants, with energy at most $`E`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation)}`contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap)}`contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap`),
and these truncations exhaust $`S`. So every conclusion about the clamped maps is eventually one
about the solutions near each point of $`S`.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces`:
  as the neck length tends to infinity, a subsequence of the solutions converges on the whole
  receiving pair of pants off a finite set $`Z` of bubbling points with $`\#Z \cdot \delta \le E`,
  and read through the plumbing maps on the whole inserted pair of pants off a finite set $`Z'` with
  $`\#Z' \cdot \delta \le E`.

The asymptotic orbits of the limits, the bubbles at the points of $`Z` and $`Z'` and the Floer
cylinders that break off along the neck are not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Manifold ENNReal NNReal

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {q : Puncture} {Ha Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- *The receiving piece of a plumbed four-punctured sphere, off finitely many bubbling points.* The
receiving-piece half of
{forward}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces`:
the solutions converge on the whole receiving pair of pants off a finite set $`Z` of bubbling points
with $`\#Z \cdot \delta \le E`, at each of which the solutions eventually carry Floer energy at
least $`\delta` in every disc. -/
private theorem exists_pos_forall_subseq_off_finset_plumbedPerturbation_receiving
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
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
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y)) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨δ, hδ, hconv⟩ := exists_pos_forall_subseq_off_finset_pairOfPants_of_eventuallyEq hω hHb
    hHbs hJ hJt hJq hJqp hJqs hJend he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ hE ↦ ?_⟩
  obtain ⟨hU, hUT, -, -, hLR⟩ := exhaustion_interior_truncation hL
  have hT : Tendsto (fun k ↦ (L k - 2) / 2 - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      ((tendsto_atTop_add_const_right _ (-2) hL).atTop_div_const two_pos)
  have hTU (k : ℕ) : equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2 - 1) ⊆
      equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2)) :=
    preimage_mono (truncation_subset_interior_truncation (by linarith))
  have hTm (k : ℕ) := (isCompact_preimage_truncation ((L k - 2) / 2 - 1)).isClosed.measurableSet
  -- On the interior of the truncation `S_{(Lₖ - 2)/2}` the solutions are Floer pairs of pants of
  -- the receiving data, with energy at most `E₀`.
  have hb (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_of_plumbedPerturbation hq hHb hHbs hab
      (hL4 k) (hLR k) (by norm_num) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  have hflb (k : ℕ) (z : ℝ × ℝ)
      (hz : z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2))) :=
    hJΩ k z (hUT k hz) ▸ (hb k).2.1 z hz
  -- Near every point of the truncation `S_{Lₖ/2 - 2}` the clamped map is the solution.
  have hagree (k : ℕ) (z : ℝ × ℝ)
      (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2 - 1)) :
      u k ∘ plumbedInnerClamp q (L k) =ᶠ[𝓝 z] u k := by
    have h := mem_preimage_truncation_iff.1 hz
    exact comp_plumbedInnerClamp_eventuallyEq hq (hL4 k) (u k) h.1 ((h.2 q).trans (by linarith))
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hev, hpt⟩ := hconv hT
    (fun k ↦ contMDiffOn_comp_plumbedInnerClamp hq (hL4 k) (hu k)) hagree
    (fun k z hz ↦ hflb k z (hTU k hz)) (fun k ↦ (hb k).2.2.1.mono_set (hTU k))
    (fun k ↦ (setIntegral_mono_set (hb k).2.2.1
      (ae_restrict_of_forall_mem (hU k).measurableSet fun z hz ↦ floerEnergyDensity_nonneg hω
        (hJt z (preimage_truncation_subset_thricePuncturedSphereReal _ (hUT k hz)) (u k z))
        (hflb k z hz)) (.of_forall (hTU k))).trans (hb k).2.2.2)
  refine ⟨φ, Z, v, hφ, hZ, hcard, fun z hz ε hε ↦ ?_, hbd, hv, hev, hpt⟩
  -- On the truncation the energy densities of the plumbed and of the receiving data agree, so the
  -- energy of the receiving pair of pants over the part of a disc in the truncation is energy of
  -- the solutions over the disc.
  filter_upwards [hconc z hz ε hε] with n hn
  refine (ENNReal.ofReal_le_ofReal hn).trans
    (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans ?_)
  refine le_trans (le_of_eq (setLIntegral_congr_fun (measurableSet_ball.inter (hTm _))
    fun y hy ↦ ?_)) (lintegral_mono_set inter_subset_left)
  have h (x : M) := plumbedPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation hq hab
    (R := (L (φ n) - 2) / 2 - 1) (L := L (φ n)) (by linarith [hL4 (φ n)]) hy.2 x
  exact congrArg ENNReal.ofReal (ω.floerEnergyDensity_congr_perturbation (u (φ n))
    (funext fun x ↦ congrArg (· 1) (h x)) (funext fun x ↦ congrArg (· Complex.I) (h x))).symm

/-- *The inserted piece of a plumbed four-punctured sphere, off finitely many bubbling points.* The
inserted-piece half of
{forward}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces`:
the solutions read through the plumbing maps converge on the whole inserted pair of pants off a
finite set $`Z'` of bubbling points with $`\#Z' \cdot \delta \le E`. -/
private theorem exists_pos_forall_subseq_off_finset_plumbedPerturbation_inserted
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {Jq' : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq' : ∀ r t, ω.Tames (Jq' r t))
    (hJqp' : ∀ r, Periodic (Jq' r) 1)
    (hJqs' : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq' r p.1).toEndomorphism p.2)))
    (hJend' : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J' (positiveEndChart r ζ) = (Jq' r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
        Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → M), StrictMono φ ∧
        ↑Z' ⊆ thricePuncturedSphereReal ∧ Z'.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation ((L (φ n) - 2) / 2 - 1),
            ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
              (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n) ∘ realChart (q.plumbingMap (L (φ n)))) w ≤ A') ∧
        ContinuousOn v' (thricePuncturedSphereReal \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.plumbingMap (L (φ n))))) (e ∘ v') atTop
          (thricePuncturedSphereReal \ ↑Z') ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z',
          Tendsto (fun n ↦ u (φ n) (realChart (q.plumbingMap (L (φ n))) z)) atTop
            (𝓝 (v' z)) := by
  obtain ⟨δ, hδ, hconv⟩ := exists_pos_forall_subseq_off_finset_pairOfPants_of_eventuallyEq hω hHa
    hHas hJ' hJ't hJq' hJqp' hJqs' hJend' he he_inj
  refine ⟨δ, hδ, fun L u Jk E₀ hL4 hL hu hfl hJΩ' hE ↦ ?_⟩
  obtain ⟨hU, hUT, -, -, hLR⟩ := exhaustion_interior_truncation hL
  have hT : Tendsto (fun k ↦ (L k - 2) / 2 - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      ((tendsto_atTop_add_const_right _ (-2) hL).atTop_div_const two_pos)
  have hTU (k : ℕ) : equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2 - 1) ⊆
      equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2)) :=
    preimage_mono (truncation_subset_interior_truncation (by linarith))
  -- On the interior of the truncation `S_{(Lₖ - 2)/2}` the solutions read through the plumbing
  -- map are Floer pairs of pants of the inserted data, with energy at most `E₀`.
  have ha (k : ℕ) :=
    hω.contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_realChart_plumbingMap hq hHa hHb
      hHas hHbs hab (hL4 k) (hLR k) (by norm_num) (hu k) (hfl k) (hE k) (hU k) (hUT k)
  have hfla (k : ℕ) (w : ℝ × ℝ)
      (hw : w ∈ equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2))) :=
    hJΩ' k w (hUT k hw) ▸ (ha k).2.1 w hw
  -- Near every point of the truncation `S_{Lₖ/2 - 2}` the clamped map is the solution read
  -- through the plumbing map.
  have hagree (k : ℕ) (z : ℝ × ℝ)
      (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2 - 1)) :
      u k ∘ plumbedOuterClamp q (L k) =ᶠ[𝓝 z] u k ∘ realChart (q.plumbingMap (L k)) := by
    have h := mem_preimage_truncation_iff.1 hz
    exact comp_plumbedOuterClamp_eventuallyEq hq (hL4 k) (u k) h.1
      ((h.2 inf).trans (by linarith))
  exact hconv hT (fun k ↦ contMDiffOn_comp_plumbedOuterClamp hq (hL4 k) (hu k)) hagree
    (fun k z hz ↦ hfla k z (hTU k hz)) (fun k ↦ (ha k).2.2.1.mono_set (hTU k))
    (fun k ↦ (setIntegral_mono_set (ha k).2.2.1
      (ae_restrict_of_forall_mem (hU k).measurableSet fun z hz ↦ floerEnergyDensity_nonneg hω
        (hJ't z (preimage_truncation_subset_thricePuncturedSphereReal _ (hUT k hz)) _)
        (hfla k z hz)) (.of_forall (hTU k))).trans (ha k).2.2.2)

/-- *The two pieces of plumbed four-punctured spheres in a closed manifold, off finitely many
bubbling points.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let
{lean}`Ha`, {lean}`Hb` be period-one $`C^3` Hamiltonians on {lean}`M` with
$`\mathit{Hb}(q) = \mathit{Ha}(\infty)`, $`q \ne \infty`, and let {lean}`J`, {lean}`J'` be
structures on the tangent spaces of {lean}`M` over the receiving and the inserted pair of pants
$`S`, $`C^2` read in the chart at every point of {lean}`M` and tamed by {lean}`ω`, which beyond the
height $`2` of each end $`r`, read in its positive end chart $`\varphi'_r`, are end structures
$`J_r(\pm t)` and $`J'_r(\pm t)`: smooth almost complex structures on {lean}`M` tamed by {lean}`ω`,
of period one in $`t` and jointly $`C^2` on $`\mathbb{R} \times M`. Let $`e : M \to F` be an
injective $`C^1` map into a normed space, such as the Whitney embedding. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be $`C^3` solutions of the Floer equation of
the plumbed perturbation on the four-punctured spheres
$`\Sigma_{L_k} = \mathbb{C} \setminus \{0, 1, \psi_{L_k}(1)\}`, with $`L_k > 4` and
$`L_k \to \infty`, for structures $`J_k` which agree with {lean}`J` on the truncation
$`S_{(L_k - 2)/2}` and with $`J' \circ \psi_{L_k}^{-1}` on its image under the plumbing map
$`\psi_{L_k}`, as the plumbed structure does, and with Floer energy at most {lean}`E`. Then there
are a subsequence $`\sigma`, finite sets $`Z, Z' \subseteq S` with $`\#Z \cdot \delta \le E` and
$`\#Z' \cdot \delta \le E`, and maps $`v`, $`v'`, continuous on $`S \setminus Z` and
$`S \setminus Z'`, such that along $`\sigma`

* every disc about a point of $`Z` eventually carries Floer energy of the solutions at least
  $`\delta`, and every disc about a point of $`Z'`, intersected with the truncation
  $`S_{L_{\sigma(n)}/2 - 2}`, eventually carries energy at least $`\delta` of the maps
  $`u_{\sigma(n)} \circ \psi_{L_{\sigma(n)}}` for the inserted pair of pants, which is energy of the
  solutions over its image under $`\psi_{L_{\sigma(n)}}`;
* the energy densities of the receiving and of the inserted pair of pants, of the solutions and
  of the solutions read through the plumbing maps, are eventually bounded near every point of
  $`S \setminus Z` and of $`S \setminus Z'` respectively;
* the solutions converge to $`v` on $`S \setminus Z`, and the solutions read through the plumbing
  maps converge to $`v'` on $`S \setminus Z'`, locally uniformly after applying {lean}`e` and
  pointwise in {lean}`M`.

No condition is put on the images of the solutions; the energy that escapes along the neck is not
seen by $`v` and $`v'`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_plumbedPerturbation_pieces
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) (hHa : ∀ r, Periodic (Ha r) 1)
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHas : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha r)))
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r))) (hab : Hb q = Ha inf)
    {J J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJ' : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ't : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J' z x))
    {Jq Jq' : Puncture → ℝ → SmoothAlmostComplexStructure I M} (hJq : ∀ r t, ω.Tames (Jq r t))
    (hJq' : ∀ r t, ω.Tames (Jq' r t)) (hJqp : ∀ r, Periodic (Jq r) 1)
    (hJqp' : ∀ r, Periodic (Jq' r) 1)
    (hJqs : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq r p.1).toEndomorphism p.2)))
    (hJqs' : ∀ r, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq' r p.1).toEndomorphism p.2)))
    (hJend : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J (positiveEndChart r ζ) = (Jq r (r.endSign * ζ.2)).almostComplexStructureAt)
    (hJend' : ∀ r (ζ : ℝ × ℝ), 2 ≤ ζ.1 →
      J' (positiveEndChart r ζ) = (Jq' r (r.endSign * ζ.2)).almostComplexStructureAt)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > (0 : ℝ), ∀ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃Jk : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ≥0⦄,
      (∀ k, 4 < L k) → Tendsto L atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1}) →
      (∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
          equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z)) (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2), Jk k z = J z) →
      (∀ k, ∀ w ∈ equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2),
        Jk k (realChart (q.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z) ≤ E₀) →
      ∃ (σ : ℕ → ℕ) (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → M), StrictMono σ ∧
        ↑Z ⊆ thricePuncturedSphereReal ∧ Z.card * δ ≤ (E₀ : ℝ) ∧
        ↑Z' ⊆ thricePuncturedSphereReal ∧ Z'.card * δ ≤ (E₀ : ℝ) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, ENNReal.ofReal δ ≤ ∫⁻ y in ball z ε,
          ENNReal.ofReal (ω.floerEnergyDensity
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation Ha Hb q (L (σ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (σ n)) y)) ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤
          ∫ y in ball z ε ∩ equivRealProdCLM.symm ⁻¹' truncation ((L (σ n) - 2) / 2 - 1),
            ω.floerEnergyDensity
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
              (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Hb (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n)) w ≤ A') ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z', ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation Ha (equivRealProdCLM.symm z) x Complex.I)
            (u (σ n) ∘ realChart (q.plumbingMap (L (σ n)))) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (σ n) y) atTop (𝓝 (v y))) ∧
        ContinuousOn v' (thricePuncturedSphereReal \ ↑Z') ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ (u (σ n) ∘ realChart (q.plumbingMap (L (σ n))))) (e ∘ v') atTop
          (thricePuncturedSphereReal \ ↑Z') ∧
        ∀ y ∈ thricePuncturedSphereReal \ ↑Z',
          Tendsto (fun n ↦ u (σ n) (realChart (q.plumbingMap (L (σ n))) y)) atTop
            (𝓝 (v' y)) := by
  obtain ⟨δb, hδb, hrec⟩ := exists_pos_forall_subseq_off_finset_plumbedPerturbation_receiving hω
    hq hHb hHbs hab hJ hJt hJq hJqp hJqs hJend he he_inj
  obtain ⟨δa, hδa, hins⟩ := exists_pos_forall_subseq_off_finset_plumbedPerturbation_inserted hω
    hq hHa hHb hHas hHbs hab hJ' hJ't hJq' hJqp' hJqs' hJend' he he_inj
  refine ⟨min δb δa, lt_min hδb hδa, fun L u Jk E₀ hL4 hL hu hfl hJΩ hJΩ' hE ↦ ?_⟩
  -- The receiving piece first, then the inserted one along the subsequence it gives.
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hev, hpt⟩ :=
    hrec hL4 hL hu hfl hJΩ hE
  obtain ⟨φ', Z', v', hφ', hZ', hcard', hconc', hbd', hv', hev', hpt'⟩ :=
    hins (L := L ∘ φ) (u := u ∘ φ) (Jk := Jk ∘ φ) (fun k ↦ hL4 _)
      (hL.comp hφ.tendsto_atTop) (fun k ↦ hu _) (fun k ↦ hfl _) (fun k ↦ hJΩ' _) fun k ↦ hE _
  have hφ't := hφ'.tendsto_atTop
  refine ⟨φ ∘ φ', Z, Z', v, v', hφ.comp hφ', hZ,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans hcard, hZ',
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans hcard',
    fun z hz ε hε ↦ (hφ't.eventually (hconc z hz ε hε)).mono fun _ hn ↦
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hn,
    fun z hz ε hε ↦ (hconc' z hz ε hε).mono fun _ hn ↦ (min_le_right _ _).trans hn,
    fun y hy ↦ ?_, hbd', hv, TendstoLocallyUniformlyOn.comp_tendsto hev hφ't,
    fun y hy ↦ (hpt y hy).comp hφ't, hv', hev', hpt'⟩
  obtain ⟨N, hN, A', hA'⟩ := hbd y hy
  exact ⟨N, hN, A', hφ't.eventually hA'⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
