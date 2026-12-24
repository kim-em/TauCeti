/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck
import TauCeti.Geometry.Symplectic.Floer.Compactness.Exhaustion.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Closed
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Manifold
import scripts.DocRoles

set_option doc.verso true

/-!
# The pair of pants at the long-neck end of the continuation family, on the whole domain

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants $`S = \mathbb{C} \setminus \{0, 1\}` with
continuation necks on their ends: the perturbations $`K_L` =
{forward_lean}`TauCeti.Floer.pairOfPantsContinuationPerturbation G H L`, with necks at the positions
$`L_q` from the inner Hamiltonians $`G_q` to the outer ones $`H_q`, and the structures $`J_L` =
{forward_lean}`TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex h₀ J₁ J₂ hJ₁ hJ₂ L`.
As every $`L_q \to \infty` the surface breaks into the pair of pants with the inner data $`G`,
$`J_1` and a continuation cylinder on each end. In a closed manifold $`M`, compactness at this end
is known on one compact window of a truncation $`S_T` of the pair of pants at a time
({name (full := TauCeti.SmoothTwoForm.Compatible.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_truncation`
in the namespace {name}`TauCeti.SmoothTwoForm.Compatible`, in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck`). This
file proves it on the whole pair of pants.

On the truncation $`S_T`, once $`T \le L_q` on every end, the datum $`K_L` is the pair-of-pants
perturbation {forward_lean}`TauCeti.Floer.pairOfPantsPerturbation G` and the structure $`J_L` is the
pair-of-pants structure {name}`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex` built
from $`J_1` relative to the compatible base structure $`J_0`;
neither depends on $`L`. So, as every $`L_k q \to \infty`, a solution $`u_k` of the family at $`L_k`
is a Floer pair of pants of the inner data on the interior $`U_k` of the truncation $`S_{T_k}`,
$`T_k = \min_q L_k q`, and the sets $`U_k` exhaust $`S`: they eventually contain every compact
subset of $`S` ({name}`TauCeti.ThricePuncturedSphere.eventually_subset_interior_truncation`). If
$`|G_q|, |H_q| \le B_q` and $`|H_q - G_q| \le \Delta_q`, the energy identity of the family bounds
the Floer energy of $`u_k` over $`U_k` by $`A + \sum_q (B_q + \Delta_q)` for solutions of
topological energy at most $`A`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Continuation")}`TauCeti.SmoothTwoForm.Compatible.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le`
in the namespace {name}`TauCeti.SmoothTwoForm.Compatible`). The compactness theorem for solutions on
exhausting domains in a closed manifold
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete`)
then applies with the pair-of-pants data of $`G` and $`J_1` on $`S`. Read in the charts of $`M`, the
pair-of-pants structure is $`C^2` on $`S`
({name}`TauCeti.SmoothTwoForm.Compatible.contDiffOn_almostComplexInChartAt_pairOfPantsAlmostComplex`),
and so are the Hamiltonian vector fields of the perturbation
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation)}`IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation`
in the namespace {name}`TauCeti.SmoothTwoForm`).

For smooth solutions the $`C^1` form of that compactness theorem,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete)}`IsNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete`
in the namespace {name}`TauCeti.SmoothTwoForm`, applies with the same exhaustion. The limit is then
a $`C^1` Floer pair of pants of the inner data off the bubbling points: it solves the Floer equation
of the pair-of-pants perturbation of $`G` for the pair-of-pants structure of $`J_1` there, and the
convergence holds in $`C^1`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.Compatible.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_pantsContinuation_longNeck)}`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_pantsContinuation_longNeck`
  in the namespace {name}`TauCeti.SmoothTwoForm.Compatible`: as every neck position tends to
  infinity, a subsequence of the solutions converges on the whole pair of pants off a set of
  bubbling points meeting every compact subset of $`S` in finitely many points. Every disc about a
  bubbling point eventually carries a fixed positive amount of the Floer energy of the solutions,
  and their energy densities are eventually uniformly bounded on every compact subset of $`S` off
  the bubbling points.
* {forward (full := TauCeti.SmoothTwoForm.Compatible.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_pantsContinuation_longNeck)}`exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_pantsContinuation_longNeck`
  in the namespace {name}`TauCeti.SmoothTwoForm.Compatible`: for smooth solutions, the limit is
  moreover a $`C^1` Floer pair of pants of the inner data off the bubbling points, of energy at most
  the bound $`A + \sum_q (B_q + \Delta_q)` of the solutions, and the convergence holds in $`C^1`.

The energy threshold of the window theorems depends on the window, so the exhaustion argument here
only shows that the set of bubbling points meets every compact subset of $`S` in finitely many
points. That the set $`Z` of bubbling points is finite, with
$`\#Z \cdot \delta \le A + \sum_q (B_q + \Delta_q)` for a threshold $`\delta > 0` depending only on
the data, is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Finite")}`TauCeti.SmoothTwoForm.Compatible.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pantsContinuation_pairOfPants`
in the namespace {name}`TauCeti.SmoothTwoForm.Compatible`, in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Finite`;
the two are combined, with the periodic orbits at the ends of the limit, in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.LimitOrbit`.
The continuation cylinders on the necks, the Floer cylinders of the inner Hamiltonians that break
off between the pair of pants and the necks, and the bubbles at the bubbling points are not treated
here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points on a noncompact domain, through an exhaustion by compact
  sets).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

variable {G H : Puncture → ℝ → M → ℝ}

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

/-- *The pair of pants at the long-neck end of the continuation family is exhausted by the interiors
of truncations.* Let $`u_k` be $`C^1` solutions of the continuation family for neck positions $`L_k`
with $`L_k q \to \infty` on every end, with converging end loops, integrable symplectic area
densities and topological energy at most {lean}`A`. Extend the pair-of-pants structure of {lean}`J₁`
off $`S` to a structure $`J'` on the plane chart. Then $`J'` is $`C^2` on $`S` in the charts of
{lean}`M`, tamed by {lean}`σ` there, and uniformly tame with respect to {lean}`e` over each compact
subset of $`S` on which the pair-of-pants structure is. The interiors $`U_k` of the truncations
$`S_{T_k}` at the shortest necks $`T_k = \min_q L_k q` are open subsets of $`S` which eventually
contain every compact subset of $`S`; on $`U_k` the solution $`u_k` solves the Floer equation of the
pair-of-pants data of {lean}`G` for $`J'`, its energy density for these data is that for the family,
and it is integrable on $`U_k` with integral at most $`A + \sum_q (B_q + \Delta_q)`. Over the part
in $`U_k` of a measurable set, this energy is at most the energy of the family over the part of the
set in $`S`. -/
private theorem exists_exhaustion_pantsContinuation_longNeck (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) :
    ∃ J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x),
      (∀ z (hz : z ∈ thricePuncturedSphereReal), J' z = (h₀.pairOfPantsAlmostComplex J₁ hJ₁
        ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt) ∧
      (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J')
        (thricePuncturedSphereReal ×ˢ (extChartAt I α).target)) ∧
      (∀ z ∈ thricePuncturedSphereReal, ∀ x,
        (h₀.isNondegenerate.symplecticFormAt x).Tames (J' z x)) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ c > 0, ∀ z ∈ C, ∀ x v,
        c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v (J' z x v)) ∧
      (∀ k, IsOpen (equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)))) ∧
      (∀ k, equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)) ⊆
        thricePuncturedSphereReal) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ k in atTop,
        C ⊆ equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r))) ∧
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J' z (u k z))
          (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) ∧
      (∀ k, ∀ z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)),
        σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z =
          σ.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z) ∧
      (∀ k, IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k))
        (equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)))) ∧
      (∀ k, ∫ z in equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)),
        σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
            A + ∑ q, (B q + Δ q)) ∧
      ∀ k s, MeasurableSet s →
        ∫ z in s ∩ equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)),
          σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
        ∫ z in s ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z := by
  -- The pair-of-pants structure of `J₁`, extended off `S` by `J₀`.
  obtain ⟨J', hJ', hJ'C, hJ't⟩ := h₀.exists_eq_pairOfPantsAlmostComplex hJ₁ hJ₁p hJ₁s
  -- The interiors `Uₖ` of the truncations at the shortest necks `Tₖ = min_q Lₖ q` exhaust `S`.
  have : Nonempty Puncture := ⟨.zero⟩
  have hTL (k q) : ⨅ r, L k r ≤ L k q := ciInf_le (finite_range _).bddBelow q
  have hU (k : ℕ) : IsOpen (equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r))) :=
    isOpen_interior.preimage equivRealProdCLM.symm.continuous
  have hUS (k : ℕ) : equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r)) ⊆
      thricePuncturedSphereReal :=
    (preimage_mono interior_subset).trans (preimage_truncation_subset_thricePuncturedSphereReal _)
  have hρ (k : ℕ) {z : ℝ × ℝ}
      (hz : z ∈ equivRealProdCLM.symm ⁻¹' interior (truncation (⨅ r, L k r))) :=
    (σ.floerEnergyDensity_pairOfPantsContinuationPerturbation_eq_of_mem_truncation (G := G)
      (H := H) (hTL k) (u k) (interior_subset hz)).symm
  -- On `Uₖ` the solutions are Floer pairs of pants of the inner data, of energy bounded in `k`.
  have hfp (k : ℕ) := h₀.isComplexLinearMap_and_setIntegral_le_pairOfPants_of_subset_truncation hJ'
    hG hH hGs hHs hGB hHB hΔ (hTL k) (hu k) (hfl k) (hx k) (harea k) (htop k) (hU k).measurableSet
    (preimage_mono interior_subset)
  refine ⟨J', hJ', hJ'C, hJ't,
    fun C hC hCS ↦ (hJc C hC hCS).imp fun c ⟨hc, h⟩ ↦
      ⟨hc, fun z hz x v ↦ by rw [hJ' z (hCS hz)]; exact h z hz x v⟩,
    hU, hUS,
    fun C hC hCS ↦ (eventually_subset_interior_truncation (tendsto_atTop.2 fun R ↦
      (eventually_all.2 fun q ↦ (hL q).eventually_ge_atTop R).mono fun _ ↦ le_ciInf)
      (hC.image equivRealProdCLM.symm.continuous) (image_subset_iff.2 hCS)).mono
      fun _ ↦ image_subset_iff.1,
    fun k ↦ (hfp k).1, fun k _ hz ↦ hρ k hz, fun k ↦ (hfp k).2.1, fun k ↦ (hfp k).2.2,
    fun k s hs ↦ ?_⟩
  -- The energy density of the family is integrable and nonnegative, so its energy grows from `Uₖ`
  -- to `S`.
  have hω := h₀.isNondegenerate
  have hint := h₀.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation J₁ J₂ hJ₁ hJ₂
    hG hH hGs hHs hHB (hu k) (hx k) (harea k) (hfl k)
  rw [setIntegral_congr_fun (hs.inter (hU k).measurableSet) fun z hz ↦ hρ k hz.2]
  exact setIntegral_mono_set (hint.mono_set inter_subset_right)
    (ae_restrict_of_forall_mem (hs.inter isOpen_thricePuncturedSphereReal.measurableSet)
      fun y hy ↦ floerEnergyDensity_nonneg hω (hω.tames_iff.1
        (h₀.tames_pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ _ _) _) (hfl k y hy.2))
    (inter_subset_inter_right _ (hUS k)).eventuallySubset

omit [FiniteDimensional ℝ E] in
/-- *From the pair-of-pants data on the truncations to the continuation family.* Let $`U_k` be sets
on which the energy densities of the pair-of-pants data of {lean}`G` and of the continuation family
along $`u_k` agree, eventually containing every compact subset of $`S`, and over whose part in a
measurable set the energy for the pair-of-pants data is at most the energy of the family over the
part of the set in $`S`. Energy concentration at the points of {lean}`Z` over the $`U_{\varphi n}`,
and eventual bounds on compact subsets of $`S \setminus Z`, for the pair-of-pants data give the same
statements for the family, on the discs in $`S`. -/
private theorem concentration_and_bound_pantsContinuation
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {U : ℕ → Set (ℝ × ℝ)}
    (hUC : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ k in atTop, C ⊆ U k)
    (hρ : ∀ k, ∀ z ∈ U k,
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z =
        σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z)
    (hmono : ∀ k s, MeasurableSet s →
      ∫ z in s ∩ U k,
        σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
      ∫ z in s ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Z : Set (ℝ × ℝ)}
    (hconc : ∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ U (φ n),
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y)
    (hbd : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
      σ.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y ≤
          A') :
    (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
          Complex.I) (u (φ n)) y) ∧
    ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
      σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
          Complex.I) (u (φ n)) y ≤ A' := by
  refine ⟨fun z hz ↦ ?_, fun C hC hCZ ↦ ?_⟩
  · -- The energy of the pair-of-pants data over a disc in `Uₖ` is at most the energy of the
    -- family over the disc in `S`.
    obtain ⟨δ, hδ, h⟩ := hconc z hz
    exact ⟨δ, hδ, fun ε hε ↦ (h ε hε).mono fun n hn ↦ hn.trans (hmono _ _ measurableSet_ball)⟩
  · -- Eventually `C ⊆ U_{φ n}`, where the two energy densities agree.
    obtain ⟨A', hA'⟩ := hbd C hC hCZ
    exact ⟨A', ((hφ.tendsto_atTop.eventually (hUC C hC fun y hy ↦ (hCZ hy).1)).and hA').mono
      fun n ⟨hCU, hn⟩ y hy ↦ (hρ _ y (hCU hy)).symm.trans_le (hn y hy)⟩

variable [I.Boundaryless] [CompactSpace M]

/-- *Solutions of the continuation family in a closed manifold converge on the whole pair of pants
as the necks stretch.* Let {lean}`σ` be a two-form on a closed manifold {lean}`M` compatible with a
smooth almost complex structure {lean}`J₀`, let the inner and outer end structures $`J_1 q t`,
$`J_2 q t` be tamed by {lean}`σ`, with $`J_1 q` of period one in $`t` and jointly $`C^2` on
$`\mathbb{R} \times M`, and let $`G_q`, $`H_q` be period-one Hamiltonians, $`G_q` of class $`C^3`
and $`H_q` of class $`C^1`, with $`|G_q|, |H_q| \le B_q` and $`|H_q - G_q| \le \Delta_q`. Let
$`e : M \to F` be injective and differentiable, such as the Whitney embedding, and over each compact
subset of $`S` let the pair-of-pants structure of {lean}`J₁` be uniformly tame with respect to
{lean}`e` and the pushforwards through {lean}`e` of the Hamiltonian vector fields of the two
components of the pair-of-pants perturbation of {lean}`G` be bounded. Let $`u_k` be $`C^3` maps from
$`S` to {lean}`M` solving the Floer equation of the continuation family for neck positions $`L_k`,
for the structures of the family, with $`L_k q \to \infty` on every end, whose end loops converge
pointwise to loops $`x_k q`, whose symplectic area density is integrable over $`S`, and whose
topological energy $`\int_S u_k^*\sigma + \sum_q \pm\int_0^1 H_q(t, x_k(q, t))\,dt` is at most
{lean}`A`; finiteness of their energy is not assumed. Then there are a subsequence $`\varphi`, a set
$`Z \subseteq S` of bubbling points meeting every compact subset of $`S` in finitely many points,
and a map $`v`, continuous on $`S \setminus Z`, such that along $`\varphi`

* every disc about a point of $`Z` eventually carries Floer energy of the solutions at least some
  $`\delta > 0` depending on the point;
* the Floer energy densities of the solutions are eventually uniformly bounded on every compact
  subset of $`S \setminus Z`;
* the solutions converge to $`v` on $`S \setminus Z`, locally uniformly after applying {lean}`e` and
  pointwise in {lean}`M`.

No condition is put on the images of the solutions. -/
theorem exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_pantsContinuation_longNeck
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B', ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ B' ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B')
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) :
    ∃ (φ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
        σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y ≤ A') ∧
      ContinuousOn v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      ∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y)) := by
  obtain ⟨J', -, hJ'C, hJ't, hJ'c, hU, hUS, hUC, hsfl, hρ, hsint, hsE, hmono⟩ :=
    exists_exhaustion_pantsContinuation_longNeck h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₁s hG hH
      (fun q ↦ (hGs q).of_le (by norm_num)) hHs hGB hHB hΔ hJc hL
      (fun k ↦ (hu k).of_le (by norm_num)) hfl hx harea htop
  obtain ⟨φ, Z, v, hφ, hZS, hZC, hconc, hbd, hvc, hlim, hpt⟩ :=
    h₀.isNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'C
      (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG
        hGs 1)
      (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG
        hGs Complex.I)
      hJ't hJ'c hB hU hUS hUC (fun k ↦ (hu k).mono (hUS k)) hsfl hsint hsE
  obtain ⟨hconc', hbd'⟩ := concentration_and_bound_pantsContinuation hUC hρ hmono hφ hconc hbd
  exact ⟨φ, Z, v, hφ, hZS, hZC, hconc', hbd', hvc, hlim, hpt⟩

/-- *At the long-neck end of the continuation family, the limit on the whole pair of pants is a
$`C^1` Floer pair of pants.* Under the hypotheses of
{name}`exists_tendstoLocallyUniformlyOn_comp_subseq_off_discrete_pantsContinuation_longNeck`, for
smooth solutions $`u_k`, the subsequence, the set $`Z \subseteq S` of bubbling points and the limit
$`v` can be chosen with all the conclusions of that theorem and moreover:

* $`v` is $`C^1` on $`S \setminus Z`;
* the convergence holds in $`C^1`: in the chart at every $`\alpha \in M`, the derivatives of the
  coordinate expressions of the solutions converge to that of $`v` locally uniformly where $`v` lies
  in the source of the chart;
* $`v` solves on $`S \setminus Z` the Floer equation of the pair-of-pants perturbation
  {lean}`TauCeti.Floer.pairOfPantsPerturbation G` of the inner Hamiltonians, for the pair-of-pants
  structure {lean}`TauCeti.SmoothTwoForm.Compatible.pairOfPantsAlmostComplex h₀ J₁ hJ₁` of the inner
  end structures;
* no energy is created in the limit: the energy density of $`v` for these data is integrable on
  $`S \setminus Z`, with energy there at most the bound $`A + \sum_q (B_q + \Delta_q)` that the
  energy identity of the family gives the solutions on the truncations. -/
theorem exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete_pantsContinuation_longNeck
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t))
    (hJ₁p : ∀ q, Periodic (J₁ q) 1)
    (hJ₁s : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    (hJc : ∀ C, IsCompact C → ∀ hCS : C ⊆ thricePuncturedSphereReal, ∃ c > 0, ∀ z, ∀ hz : z ∈ C,
      ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ h₀.isNondegenerate.symplecticFormAt x v
        ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm z, hCS hz⟩).almostComplexStructureAt x v))
    (hB : ∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∃ B', ∀ z ∈ C, ∀ x,
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y 1) x)‖ ≤ B' ∧
      ‖mvfderiv I e x (σ.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ B')
    {L : ℕ → Puncture → ℝ} {u : ℕ → ℝ × ℝ → M} {x : ℕ → Puncture → ℝ → M} {A : ℝ}
    (hL : ∀ q, Tendsto (fun k ↦ L k q) atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x
            Complex.I)
          (u k) z).toLinearMap)
    (hx : ∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t)))
    (harea : ∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    (htop : ∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) :
    ∃ (φ : ℕ → ℕ) (Z : Set (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
      Z ⊆ thricePuncturedSphereReal ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → (Z ∩ C).Finite) ∧
      (∀ z ∈ Z, ∃ δ > 0, ∀ ε > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal, σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal \ Z → ∃ A', ∀ᶠ n in atTop, ∀ y ∈ C,
        σ.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (φ n)) (equivRealProdCLM.symm z) x
            Complex.I) (u (φ n)) y ≤ A') ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
        (thricePuncturedSphereReal \ Z) ∧
      (∀ y ∈ thricePuncturedSphereReal \ Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop
        ((thricePuncturedSphereReal \ Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, ∀ hy : y ∈ thricePuncturedSphereReal \ Z, IsComplexLinearMap
        (AlmostComplexStructure.product ℝ) ((h₀.pairOfPantsAlmostComplex J₁ hJ₁
          ⟨equivRealProdCLM.symm y, hy.1⟩).almostComplexStructureAt (v y))
        (σ.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I)
          v y).toLinearMap) ∧
      IntegrableOn (σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v)
        (thricePuncturedSphereReal \ Z) ∧
      ∫ y in thricePuncturedSphereReal \ Z, σ.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation G (equivRealProdCLM.symm z) x Complex.I) v y ≤
          A + ∑ q, (B q + Δ q) := by
  obtain ⟨J', hJ', hJ'C, hJ't, hJ'c, hU, hUS, hUC, hsfl, hρ, hsint, hsE, hmono⟩ :=
    exists_exhaustion_pantsContinuation_longNeck h₀ J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₁s hG hH
      (fun q ↦ (hGs q).of_le (by norm_num)) hHs hGB hHB hΔ hJc hL
      (fun k ↦ (hu k).of_le (by norm_cast)) hfl hx harea htop
  obtain ⟨φ, Z, v, hφ, hZS, hZC, hconc, hbd, hvC1, hlim, hpt, hdconv, hvfl, hvint, hvE⟩ :=
    h₀.isNondegenerate.exists_tendstoLocallyUniformlyOn_fderiv_subseq_off_discrete he he_inj
      isOpen_thricePuncturedSphereReal hJ'C
      (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG
        hGs 1)
      (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation hG
        hGs Complex.I)
      hJ't hJ'c hB hU hUS hUC (fun k ↦ (hu k).mono (hUS k)) hsfl hsint hsE
  obtain ⟨hconc', hbd'⟩ := concentration_and_bound_pantsContinuation hUC hρ hmono hφ hconc hbd
  exact ⟨φ, Z, v, hφ, hZS, hZC, hconc', hbd', hvC1, hlim, hpt, hdconv,
    fun y hy ↦ hJ' y hy.1 ▸ hvfl y hy, hvint, hvE⟩

end TauCeti.SmoothTwoForm.Compatible
