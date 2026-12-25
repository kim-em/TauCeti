/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LocalConvergence.Basic
public import TauCeti.Probability.Gibbs.Closed
import TauCeti.MeasureTheory.Integral.Bochner.SetwiseConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Local limits of resampled measures are Gibbs

Let $`\gamma` be a specification on the full shift of configurations $`I \to S`, over an arbitrary
measurable spin space $`S`. The Gibbs set $`\operatorname{gibbsSet}(\gamma)` is a subset of the
probability measures, which carry the topology of local convergence
{name}`TauCeti.localConvergence`.

The main result is Georgii's Theorem (4.17): for a uniformly quasilocal specification, a local limit
of measures resampled in growing finite volumes is Gibbs. If measures $`\nu i`, not necessarily
finite, are resampled by the kernels $`\gamma_{\Lambda i}` of finite volumes $`\Lambda i` tending to
$`I` along a nontrivial filter, and the masses of all cylinder events under
$`\nu i \gamma_{\Lambda i}` converge to those under a finite measure $`\mu`, then $`\mu` is Gibbs.
The proof passes to the limit in the consistency equation
$`\nu_i \gamma_{\Lambda_i} \gamma_{\Lambda} (C) = \nu_i \gamma_{\Lambda_i} (C)` for
$`\Lambda \subseteq \Lambda_i` and a cylinder event $`C`: the integrand
$`\gamma_{\Lambda} (C | \cdot)` is uniformly approximated by functions of finitely many spins, whose
integrals converge.

## Main statements

* {forward}`TauCeti.IsQuasilocalFun.tendsto_integral`: integrals of a bounded measurable quasilocal
  function converge along measures whose masses of cylinder events converge to those of a finite
  measure.
* {forward}`TauCeti.Specification.isGibbs_of_tendsto`: for a uniformly quasilocal specification, a
  local limit of measures each of which is eventually invariant under every kernel
  $`\gamma_{\Lambda}` is Gibbs.
* {forward}`TauCeti.Specification.isGibbs_of_tendsto_bind`: a local limit of measures
  $`\nu i \gamma_{\Lambda i}`, with $`\Lambda i` tending to $`I`, is Gibbs (Georgii, Theorem
  (4.17)).
* {forward}`TauCeti.Specification.isGibbs_of_mapClusterPt_bind`: for probability measures $`\nu i`,
  every cluster point of the resampled measures $`\nu i \gamma_{\Lambda i}` for local convergence is
  Gibbs. Its weak-topology counterpart
  {name (scope := "TauCeti.Probability.Gibbs.Existence")}`TauCeti.Specification.isGibbs_of_mapClusterPt`
  holds on any subshift with countable $`I` over a countable discrete spin space, under the weaker
  hypothesis that $`\gamma` is quasilocal, but only for the finite-volume Gibbs measures
  $`\gamma_{\Lambda i}(\cdot | \omega)` with one fixed boundary condition $`\omega`.
* {forward}`TauCeti.Specification.isClosed_gibbsSet`: for a uniformly quasilocal specification the
  Gibbs set is closed for local convergence.

## References

* H.-O. Georgii, _Gibbs Measures and Phase Transitions_, 2nd ed., de Gruyter Studies in
  Mathematics 9, de Gruyter (2011), Theorem (4.17), p. 67.

The approximation of a quasilocal function by local ones and the passage to the limit in the
integrals are adapted from B. Braams, lean-MSSS ({url}`https://github.com/bjbraams/lean-MSSS`), the
file MSSS/Lattice/Gibbs/Existence.lean (the source's lemma on the convergence of integrals by
oscillation bounds), rewritten for the specifications and the cylinder events of Tau Ceti.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti

variable {I S : Type*} [MeasurableSpace S]

/-- *Integrals of quasilocal functions converge along local limits.* Let {lean}`f` be a bounded
measurable quasilocal function of the configurations $`I \to S`. If the masses of all measurable
cylinder events under measures {lean}`μs` at indices $`i` on a set {lean}`X` of configurations
converge to those under a finite measure {lean}`μ` along a filter, then $`\int f \, d\mu s(i)`
converges to $`\int f \, d\mu`. -/
theorem IsQuasilocalFun.tendsto_integral {f : (I → S) → ℝ} (hf : IsQuasilocalFun f)
    (hfm : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) {X : Set (I → S)} {ι : Type*}
    {l : Filter ι} {μs : ι → Measure X} {μ : Measure X} [IsFiniteMeasure μ]
    (h : ∀ A ∈ measurableCylinders (fun _ : I ↦ S),
      Tendsto (fun i ↦ μs i ((↑) ⁻¹' A)) l (𝓝 (μ ((↑) ⁻¹' A)))) :
    Tendsto (fun i ↦ ∫ ω, f ω.val ∂μs i) l (𝓝 (∫ ω, f ω.val ∂μ)) := by
  rcases isEmpty_or_nonempty (I → S) with hI | ⟨⟨ζ⟩⟩
  · simp only [integral_of_isEmpty, tendsto_const_nhds]
  classical
  have huniv := h univ (univ_mem_measurableCylinders _)
  simp only [preimage_univ] at huniv
  refine tendsto_integral_of_forall_exists_dist_le huniv fun δ hδ ↦ ?_
  -- `f` is within `δ` of the function of the spins in `Δ` that freezes the others to `ζ`.
  obtain ⟨Δ, hfg⟩ := hf.exists_abs_sub_updateFinset_le ζ hδ
  have hg : Measurable (f ∘ Function.updateFinset ζ Δ) := hfm.comp measurable_updateFinset
  exact ⟨fun ω ↦ (f ∘ Function.updateFinset ζ Δ) (Δ.restrict ω.val),
    hg.comp ((Finset.measurable_restrict Δ).comp measurable_subtypeVal), fun ω ↦ hfg ω.val,
    tendsto_integral_of_forall_tendsto_cylinder h hg fun _ ↦ hC _⟩

namespace Specification

variable {Γ : Type*} [Group Γ] [MulAction Γ I] [TopologicalSpace S]

/-! ### Local limits on the full shift -/

variable {γ : Specification (⊤ : Subshift Γ I S)}

/-- *Local limits of eventually invariant measures are Gibbs.* Let {lean}`γ` be a uniformly
quasilocal specification on the full shift, and let measures {lean}`μs` at indices $`i` be such
that, for every finite {lean}`Λ`, eventually along a nontrivial filter
$`\mu s(i) \gamma_{\Lambda} = \mu s(i)`. If the masses of all measurable cylinder events under
{lean}`μs` at indices $`i` converge to those under a finite measure {lean}`μ`, then {lean}`μ` is
Gibbs. -/
theorem isGibbs_of_tendsto (hγ : γ.IsUniformlyQuasilocal) {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure (⊤ : Subshift Γ I S)} {μ : Measure (⊤ : Subshift Γ I S)}
    [IsFiniteMeasure μ] (hμs : ∀ Λ : Finset I, ∀ᶠ i in l, (μs i).bind (γ.kernel Λ) = μs i)
    (h : ∀ A ∈ measurableCylinders (fun _ : I ↦ S),
      Tendsto (fun i ↦ μs i ((↑) ⁻¹' A)) l (𝓝 (μ ((↑) ⁻¹' A)))) :
    γ.IsGibbs μ := by
  refine isGibbs_iff_forall_lintegral_eq.2 fun Λ A hA ↦ ?_
  obtain ⟨s, t, ht, rfl⟩ := (mem_measurableCylinders A).1 hA
  have hC : MeasurableSet ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t : Set (⊤ : Subshift Γ I S)) :=
    measurable_subtypeVal (MeasurableSet.cylinder s ht)
  -- The real mass `f ω = γ_Λ (C | ω)` is a bounded measurable quasilocal function.
  set f : (I → S) → ℝ := fun ω ↦
    (γ.kernel Λ ⟨ω, Subshift.mem_top ω⟩ ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t)).toReal
  have hfm : Measurable f :=
    ((γ.measurable_kernel_apply Λ hC).comp (measurable_id.subtype_mk)).ennreal_toReal
  have hfC (ω : I → S) : |f ω| ≤ 1 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  -- For a finite measure `ν`, the integral of `f` is the real part of `∫⁻ γ_Λ (C | ·) dν`.
  have hreal (ν : Measure (⊤ : Subshift Γ I S)) :
      ∫ ω, f ω.val ∂ν =
        (∫⁻ ω, γ.kernel Λ ω ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t) ∂ν).toReal :=
    integral_toReal (γ.measurable_kernel_apply Λ hC).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)
  have hlim := (isUniformlyQuasilocal_iff.1 hγ Λ s t ht).tendsto_integral hfm hfC h
  have hlim' : Tendsto (fun i ↦ ∫ ω, f ω.val ∂μs i) l
      (𝓝 (μ ((↑) ⁻¹' cylinder (α := fun _ : I ↦ S) s t)).toReal) := by
    refine ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (h _ (cylinder_mem_measurableCylinders s t ht))).congr' ?_
    filter_upwards [hμs Λ] with i hi
    rw [Function.comp_apply, hreal, ← Measure.bind_apply hC
      (γ.measurable_kernel Λ).aemeasurable, hi]
  rw [← ENNReal.toReal_eq_toReal_iff' ?_ (measure_ne_top μ _), ← hreal]
  · exact tendsto_nhds_unique hlim hlim'
  · exact ne_top_of_le_ne_top (measure_ne_top μ univ)
      ((lintegral_mono fun _ ↦ prob_le_one).trans_eq lintegral_one)

/-- *Local limits are Gibbs* (Georgii, Theorem (4.17)). Let {lean}`γ` be a uniformly quasilocal
specification on the full shift, let finite volumes $`\Lambda i` tend to {lean}`I` along a
nontrivial filter, and let $`\nu i` be measures. If the masses of all measurable cylinder events
under the resampled measures $`\nu i \gamma_{\Lambda i}` converge to those under a finite measure
{lean}`μ`, then {lean}`μ` is Gibbs. -/
theorem isGibbs_of_tendsto_bind (γ : Specification (⊤ : Subshift Γ I S))
    (hq : γ.IsUniformlyQuasilocal) {ι : Type*} {l : Filter ι}
    [l.NeBot] {Λ : ι → Finset I} (hΛ : Tendsto Λ l atTop)
    (ν : ι → Measure (⊤ : Subshift Γ I S)) (μ : Measure (⊤ : Subshift Γ I S))
    [IsFiniteMeasure μ]
    (h : ∀ A ∈ measurableCylinders (fun _ : I ↦ S),
      Tendsto (fun i ↦ (ν i).bind (γ.kernel (Λ i)) ((↑) ⁻¹' A)) l (𝓝 (μ ((↑) ⁻¹' A)))) :
    γ.IsGibbs μ :=
  -- Once `Δ ⊆ Λ i`, consistency gives `ν_i γ_{Λ_i} γ_Δ = ν_i γ_{Λ_i}`.
  isGibbs_of_tendsto hq (fun Δ ↦ (hΛ.eventually (eventually_ge_atTop Δ)).mono fun _ hi ↦
    γ.bind_bind_kernel_of_subset hi _) h

/-- *Cluster points of resampled measures are Gibbs* (Georgii, Theorem (4.17)). Let {lean}`γ` be a
uniformly quasilocal specification on the full shift, $`\nu i` probability measures and $`\Lambda i`
finite volumes tending to {lean}`I` along a filter. Every cluster point, for local convergence, of
the resampled measures $`\nu_i \gamma_{\Lambda_i}` is Gibbs. -/
theorem isGibbs_of_mapClusterPt_bind (hγ : γ.IsUniformlyQuasilocal) {ι : Type*} {l : Filter ι}
    {Λ : ι → Finset I} (hΛ : Tendsto Λ l atTop) (ν : ι → Measure (⊤ : Subshift Γ I S))
    [∀ i, IsProbabilityMeasure (ν i)] {μ : ProbabilityMeasure (⊤ : Subshift Γ I S)}
    (hμ : @MapClusterPt _ (localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))) _ μ l
      fun i ↦ ((ν i).bind (γ.kernel (Λ i))).toProbabilityMeasure) :
    γ.IsGibbs (μ : Measure (⊤ : Subshift Γ I S)) := by
  let _ := localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))
  -- Along an ultrafilter finer than `l`, the resampled measures converge locally to `μ`.
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hμ
  refine isGibbs_of_tendsto_bind γ hγ (hΛ.mono_left hUl) ν μ fun A hA ↦ ?_
  have := ENNReal.tendsto_coe.2 (tendsto_localConvergence_iff.1 hU A hA)
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    Measure.coe_toProbabilityMeasure] at this
  -- `tendsto_localConvergence_iff` restricts `A` along `Subtype.val` on `↥(↑⊤ : Set (I → S))`,
  -- whose predicate unfolds to the subshift's `· ∈ ⊤`; the two sides agree up to defeq.
  exact this

/-- For a uniformly quasilocal specification on the full shift, the Gibbs set is closed for the
topology of local convergence. -/
theorem isClosed_gibbsSet (hγ : γ.IsUniformlyQuasilocal) :
    IsClosed[localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))] γ.gibbsSet := by
  refine @isClosed_iff_clusterPt _ (localConvergence _) _ |>.2 fun μ hμ ↦ ?_
  -- Along the trace on the Gibbs set of the local neighbourhoods of `μ`, every measure is Gibbs.
  let L := @nhds _ (localConvergence ((⊤ : Subshift Γ I S) : Set (I → S))) μ
  have : (L ⊓ 𝓟 γ.gibbsSet).NeBot := @ClusterPt.neBot _ (localConvergence _) _ _ hμ
  refine mem_gibbsSet_iff.2 <| isGibbs_of_tendsto hγ
    (μs := ((↑) : ProbabilityMeasure _ → Measure _)) (l := L ⊓ 𝓟 γ.gibbsSet)
    (fun Λ ↦ Filter.mem_of_superset (Filter.mem_inf_of_right (mem_principal_self _))
      fun ν hν ↦ (mem_gibbsSet_iff.1 hν).bind_kernel Λ) fun A hA ↦ ?_
  have := (tendsto_localConvergence_iff.1 (@tendsto_id _ L) A hA).mono_left
    (inf_le_left (b := 𝓟 γ.gibbsSet))
  simp_rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.tendsto_coe.2 this

end Specification

end TauCeti
