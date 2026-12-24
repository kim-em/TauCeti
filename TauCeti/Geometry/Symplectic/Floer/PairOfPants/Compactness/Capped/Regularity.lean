/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Global
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# The limit of the capped comparison family in a closed manifold is a Floer solution

The comparison between the pair-of-pants product and the quantum product caps the three ends of the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` with Piunikhin–Salamon–Schwarz planes. The result
is a sphere with three poles $`0`, $`1` and $`\infty`, carrying the one-parameter family of
Hamiltonian data $`K_R = \operatorname{cappedComparisonPerturbation}(H, R)` and of almost complex
structures $`J_R`, defined as {name}`TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex`
applied to $`h_0`, $`J`, $`hJ` and $`R`, for $`R \ge 0`. In a closed manifold $`M`, a sequence of
solutions $`u_k` for parameters $`R_k` in a compact window $`C \subseteq [0, \infty)`, of bounded
symplectic area, has a subsequence whose parameters converge to some $`R_0 \in C` and which
converges on the whole plane chart $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` off a finite set
$`Z` of bubbling points, with energy densities eventually bounded near every point off $`Z` (in the
namespace {name}`TauCeti.SmoothTwoForm.Compatible`,
{name (full := TauCeti.SmoothTwoForm.Compatible.exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedComparison_univ)}`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedComparison_univ`,
in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Global`). This file
proves that for smooth solutions the limit $`v` is itself a member of the family off $`Z`, for the
limit parameter: $`v` is $`C^1` off $`Z`, it solves $`(dv - X_{K_{R_0}})^{0,1} = 0` there for
$`J_{R_0}`, and the solutions converge to it in $`C^1`, in the sense that the derivatives of the
coordinate expressions in every chart of $`M` converge locally uniformly. In the same namespace,
this is
{forward (full := TauCeti.SmoothTwoForm.Compatible.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ`.
The poles $`0` and $`1` are treated like any other point of the plane chart.

Each $`u_k` is smooth, so its energy density is continuous and hence bounded on every compact set;
together with the eventual local bounds, the energy densities along the subsequence are then
uniformly bounded on every compact subset of the complement of $`Z`
({name (scope := "TauCeti.Topology.Order.Compact")}`IsCompact.exists_forall_le_of_eventually_nhds`).
The data of the family are $`C^2` in the charts of $`M` jointly in the parameter, the point of the
plane chart and the chart coordinate: the structures $`J_R` because they are $`C^2` jointly in
$`(R, z, x)` ({name}`TauCeti.SmoothTwoForm.Compatible.contMDiff_cappedComparisonAlmostComplex`), and
the Hamiltonian vector fields of the components of $`K_R` because these are $`C^3` jointly in
$`(R, z, x)` ({name}`TauCeti.Floer.contMDiff_cappedComparisonPerturbation`). So the elliptic $`C^1`
convergence theorem over converging parameters applies near every point off $`Z`, in its form for
smooth solutions with eventually bounded energy densities, which also supplies the uniform bounds
(in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric)}`contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric`),
and the limit solves the equation of the limit data $`K_{R_0}`, $`J_{R_0}`. Since the convergence
off $`Z` was obtained on the whole plane chart at once, no new bubbling point appears in this step.

No energy is lost off the bubbling points. By the energy identity of the family, each $`u_k` has
Floer energy at most $`A + 2 (B_0 + B_1 + B_{\infty})` over the plane chart (in the namespace
{name}`TauCeti.SmoothTwoForm`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le)}`IsNondegenerate.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le`).
Since the energy densities converge locally uniformly off $`Z` and energy at least $`\delta`
concentrates at each point of $`Z`, a further subsequence assigns to every point $`z \in Z` a mass
$`m z \ge \delta`, the limit of the energies over small discs about $`z` minus the energy of $`v`
over the punctured disc, and the energy of $`v` off $`Z` plus the masses is at most the same bound
(in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le)}`exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le`).
So the limit is a member of the family for $`R_0` of finite energy on the plane chart punctured at
$`Z`, the finite-energy hypothesis under which its punctures and its ends are analysed. In the
namespace {name}`TauCeti.SmoothTwoForm.Compatible`, this is
{forward (full := TauCeti.SmoothTwoForm.Compatible.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ`.

The pole $`\infty` is not a point of the plane chart. In the chart at $`\infty`, the solutions
$`u_k`, filled at the pole by the removal of their singularity there, converge only locally
uniformly off finitely many points
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_update_inv)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_update_inv`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). Their $`C^1` convergence near
$`\infty` and whether the limit solves the equation at the pole are not proved in this file. The
long-neck end $`R \to \infty` is not treated here either. The bubbles at the points of $`Z` are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped.Bubble`.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.Compatible.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ`
  ({name}`TauCeti.SmoothTwoForm.Compatible`): solutions of the capped comparison family in a closed
  manifold converge in $`C^1` off finitely many bubbling points of the plane chart to a solution for
  the limit parameter.
* {forward (full := TauCeti.SmoothTwoForm.Compatible.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ`
  ({name}`TauCeti.SmoothTwoForm.Compatible`): along a further subsequence the limit has finite
  energy, and its energy together with the masses at the bubbling points is at most the energy bound
  of the solutions.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Appendix B (elliptic regularity).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.Compatible

open Bundle Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- *Solutions of the capped comparison family in a closed manifold converge in $`C^1` off finitely
many bubbling points of the plane chart, to a solution for the limit parameter.* Let {lean}`σ` be a
two-form on a closed manifold {lean}`M` compatible with a smooth almost complex structure
{lean}`J₀`, let the end structures $`J_q(t)` be tamed by {lean}`σ`, of period one in $`t` and
jointly $`C^2` on $`\mathbb{R} \times M`, and let $`H_q` be period-one $`C^3` Hamiltonians with
$`|H_q| \le B_q`. Take the data $`K_R` and the structures $`J_R` of the capped comparison family.
Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney embedding,
and fix a compact window $`C \subseteq [0, \infty)` of parameters. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be smooth maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into {lean}`M` solving the
Floer equation $`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)`, with
$`R_k \in C`, integrable symplectic area density and area $`\int u_k^* \sigma \le A`. Then there are
a subsequence $`\varphi`, a limit $`R_0 \in C` of the parameters $`R_{\varphi n}`, a finite set $`Z`
with $`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})` and a map $`v` such that, along
$`\varphi`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta`;
* the energy densities are uniformly bounded on every compact set disjoint from $`Z`;
* $`v` is $`C^1` off $`Z`, and the solutions converge to $`v` off $`Z`, locally uniformly after
  applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ u_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points off
  $`Z` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`(dv - X_{K_{R_0}})^{0,1} = 0` off $`Z` for $`J_{R_0}(z, v)`.

The poles $`0` and $`1` are treated like any other point; the pole $`\infty` is not a point of the
plane chart. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ D, IsCompact D → D ⊆ (↑Z)ᶜ → ∃ A', ∀ n, ∀ y ∈ D, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∉ Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        ∀ y ∉ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedComparisonAlmostComplex J hJ R₀
            (equivRealProdCLM.symm y)).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap := by
  have hω := h₀.isNondegenerate
  -- The structures of the family are `C²` jointly in `(R, z, x)`, so `C²` in every chart of `M`.
  have hJ' := contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex h₀ J hJ hJp hJs
  have hX (w : ℂ) (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation hH hHs w α
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_cappedComparison_univ h₀ J hJ hJp hJs
      hH hHs hB he he_inj hC hC₀
  refine ⟨δ, hδ, fun R u A hRC hu hfl hA harea ↦ ?_⟩
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, hcard, hconc, hbd, hv, hconv, hpt⟩ :=
    h0 hRC (fun k ↦ (hu k).of_le (by norm_cast)) hfl hA harea
  -- Off the bubbling points, the limit is a `C¹` solution for the limit parameter, and the
  -- energy densities are bounded on compact sets along the whole subsequence.
  obtain ⟨hvC1, hdconv, hvfl, hbd'⟩ :=
    hω.contMDiffOn_and_isComplexLinearMap_of_eventually_floerEnergyDensity_le_parametric
      (J := fun R z ↦ (h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt)
      (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      Z.finite_toSet.isClosed.isOpen_compl isCompact_univ isOpen_univ (subset_univ _)
      (fun α _ ↦ hJ' α) (hX 1) (hX Complex.I) he.continuous.continuousOn he_inj.injOn
      (fun R _ z _ y ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R _ y)
      (p := fun n ↦ R (φ n)) (fun n ↦ hRC (φ n)) hR₀ hRφ (fun n ↦ (hu (φ n)).contMDiffOn)
      (fun _ ↦ mapsTo_univ _ _) (fun n z _ ↦ hfl (φ n) z) hbd hv (mapsTo_univ _ _) hconv hpt
  exact ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, hcard, hconc, hbd', hvC1, hconv, hpt,
    fun α ↦ hdconv α (mem_univ α), hvfl⟩

/-- *No energy is lost off the bubbling points in the capped comparison family.* Under the
hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ` there is
a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into {lean}`M` solving the
Floer equation $`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)`, with
$`R_k \in C`, integrable symplectic area density and area $`\int u_k^* \sigma \le A`. Then there are
a subsequence $`\varphi`, a limit $`R_0 \in C` of the parameters $`R_{\varphi n}`, a finite set
$`Z`, a map $`v` and masses $`m` such that, along $`\varphi`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta`;
* $`v` is $`C^1` off $`Z`, and the solutions converge to $`v` off $`Z`, locally uniformly after
  applying {lean}`e` and pointwise in {lean}`M`, and in $`C^1` in every chart of {lean}`M`;
* $`v` solves the Floer equation $`(dv - X_{K_{R_0}})^{0,1} = 0` off $`Z` for $`J_{R_0}(z, v)`;
* the energy density of $`v` is integrable off $`Z`;
* every point $`z \in Z` carries a mass $`m z \ge \delta`: for every small $`\varepsilon > 0` the
  energy of $`u_{\varphi n}` over the disc $`B_{\varepsilon}(z)` converges to $`m z` plus the energy
  of $`v` over the punctured disc;
* the energy of $`v` off $`Z` and the masses together are at most $`A + 2 (B_0 + B_1 + B_{\infty})`,
  the bound on the energies of the $`u_k` given by the energy identity of the family.

In particular the limit $`v` is a member of the family for $`R_0` of finite energy, at most
$`A + 2 (B_0 + B_1 + B_{\infty}) - \#Z \cdot \delta`, on the plane chart punctured at the bubbling
points. -/
theorem
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_cappedComparison_univ
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ δ > 0, ∀ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (σ.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ),
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (↑Z)ᶜ ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (↑Z)ᶜ ∧
        (∀ z ∉ Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((↑Z)ᶜ ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∉ Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.cappedComparisonAlmostComplex J hJ R₀
            (equivRealProdCLM.symm y)).almostComplexStructureAt (v y))
          (σ.perturbedMFDeriv
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I) v)
          (↑Z)ᶜ ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ε, σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x
              Complex.I) (u (φ n)) y) atTop
          (𝓝 (m z + ∫ y in ball z ε \ {z}, σ.floerEnergyDensity
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
            v y))) ∧
        (∫ y in (↑Z)ᶜ, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R₀ (equivRealProdCLM.symm z) x Complex.I)
          v y) + ∑ z ∈ Z, m z ≤ A + 2 * ∑ q, B q := by
  have hω := h₀.isNondegenerate
  have hX (w : ℂ) (α : M) :=
    hω.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation hH hHs w α
  obtain ⟨δ, hδ, h0⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_finset_cappedComparison_univ h₀ J hJ
      hJp hJs hH hHs hB he he_inj hC hC₀
  refine ⟨δ, hδ, fun R u A hRC hu hfl hA harea ↦ ?_⟩
  obtain ⟨φ, hφ, R₀, hR₀, hRφ, Z, v, -, hconc, -, hv, hconv, hpt, hdconv, hvfl⟩ :=
    h0 hRC hu hfl hA harea
  -- By the energy identity of the family, each solution has energy at most
  -- `A + 2 (B₀ + B₁ + B_∞)` over the plane chart.
  have hE (k : ℕ) := hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀ (hRC k)) ((hu k).of_le (by norm_num))
    (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _) (hfl k)
    (hA k) (harea k) univ
  -- A solution of finite area has finite energy.
  have hint (k : ℕ) := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (R k) ((hu k).of_le (by norm_num))).2 (hA k)
  -- Off the bubbling points the energy densities converge, and the bubbling points carry masses.
  have hS : (↑Z : Set (ℝ × ℝ))ᶜ = univ \ ↑Z := compl_eq_univ_sdiff _
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    hω.exists_strictMono_tendsto_setIntegral_floerEnergyDensity_ball_and_setIntegral_add_sum_le
      (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      (J := fun R z ↦ (h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt)
      isCompact_univ (fun α _ ↦ (hX 1 α).continuousOn) (fun α _ ↦ (hX Complex.I α).continuousOn)
      he.continuous.continuousOn he_inj.injOn isOpen_univ (subset_univ _) hRφ
      (fun _ _ ↦ univ_mem)
      (fun _ _ _ y ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ y)
      (fun n ↦ ((hu (φ n)).mdifferentiable (by simp)).mdifferentiableOn)
      (fun _ ↦ mapsTo_univ _ _) (fun n z _ ↦ hfl (φ n) z) (fun n ↦ (hint (φ n)).integrableOn)
      (fun n ↦ hE (φ n)) (by simpa only [inter_univ] using hconc) (hS ▸ hv) (mapsTo_univ _ _)
      (hS ▸ hconv) fun α _ ↦ hS ▸ hdconv α
  rw [← hS] at hint_v hmE
  simp only [inter_univ] at hconcψ
  exact ⟨φ ∘ ψ, hφ.comp hψ, R₀, hR₀, hRφ.comp hψ.tendsto_atTop, Z, v, m, hconcψ, hv,
    hconv.comp_tendsto hψ.tendsto_atTop, fun y hy ↦ (hpt y hy).comp hψ.tendsto_atTop,
    fun α ↦ (hdconv α).comp_tendsto hψ.tendsto_atTop, hvfl, hint_v, hδm, hm, hmE⟩

end TauCeti.SmoothTwoForm.Compatible
