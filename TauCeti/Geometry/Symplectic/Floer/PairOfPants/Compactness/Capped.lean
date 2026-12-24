/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Capped
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Capped
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capped
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped.SemiFredholm
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of the capped comparison family

The comparison between the pair-of-pants product and the quantum product caps the three ends of the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` with Piunikhin–Salamon–Schwarz planes. The result
is a sphere with three poles $`0`, $`1` and $`\infty`, carrying the one-parameter family of
Hamiltonian data $`K_R` = {name}`TauCeti.Floer.cappedComparisonPerturbation` applied to $`H`
and $`R`, and of almost complex structures
$`J_R` = {name}`TauCeti.Floer.cappedComparisonAlmostComplex` applied to h₀, $`J`, hJ and $`R`, for
$`R \ge 0`. At $`R = 0` the problem is the unperturbed one for the domain-independent compatible
structure $`J_0`; as $`R \to \infty` three necks of length $`R - 1` grow along the ends.

This file proves the interior part of Gromov–Floer compactness for this family over a compact window
of parameters $`C \subseteq [0, \infty)`, for a symplectic vector space target $`(V, \omega)`, in
the plane chart $`\mathbb{C} \cong \mathbb{R} \times \mathbb{R}` of the complement of the pole
$`\infty`. The datum $`K_R` vanishes and $`J_R` is $`J_0` near the poles $`0` and $`1`, so these are
ordinary points of the chart, at which a solution is $`J_0`-holomorphic.

The input is the energy identity of the family
({name}`TauCeti.SymplecticForm.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le`):
for $`|H_q| \le B_q` and every $`R \ge 0`, the Floer energy of a map differs from its symplectic
area $`\int \omega(\partial_s u, \partial_t u)` by at most $`2 (B_0 + B_1 + B_{\infty})`. For maps
extending to the sphere in a class $`A`, the area is $`\omega(A)`. So solutions whose areas are
bounded by $`A`, for instance the solutions in a fixed class, have Floer energy at most
$`A + 2 (B_0 + B_1 + B_{\infty})` for every member of the family. The data $`K_R` and $`J_R` are
smooth jointly in $`R` and in the domain and target points
({name}`TauCeti.Floer.contMDiff_cappedComparisonPerturbation`,
{name}`TauCeti.Floer.contMDiff_cappedComparisonAlmostComplex`), and $`J_R` is tamed by $`\omega`
everywhere. Compactness over a compact parameter window
({name}`TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset`)
then applies on every compact window $`D` of the plane chart.

The main result, in the namespace {name}`TauCeti.SymplecticForm`,
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison`)
gives a threshold $`\delta > 0` such that every sequence of solutions for parameters $`R_k \in C`,
with areas at most $`A` and images of an open $`\Omega \subseteq D` in a compact $`K \subseteq V`,
has a subsequence whose parameters converge to some $`R_0 \in C` and which converges locally
uniformly on $`\Omega` off a finite set $`Z` of bubbling points, with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})`.

*The pole $`\infty`.* The plane chart misses the pole $`\infty`, which is covered by the chart
$`y \mapsto y^{-1}`. Outside a disc whose radius depends only on a bound for the neck lengths over
$`C`, the datum $`K_R` vanishes and $`J_R` is $`J_0`
({name}`TauCeti.Floer.cappedPerturbation_eq_zero_of_lt_norm`,
{name}`TauCeti.Floer.cappedAlmostComplex_eq_base_of_lt_norm`; uniformly over $`C`,
{name}`TauCeti.SymplecticForm.exists_pos_forall_cappedComparison_eq_of_lt_norm`), so the solutions
are $`J_0`-holomorphic there and their area outside the disc is at most their energy
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison)}`exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison`).
The compactness theorem at infinity of
{module}`TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity` then applies
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison_inv)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison_inv`):
there are a radius $`\rho > 0` and a threshold $`\delta > 0` such that, for every sequence of
solutions as above whose expressions $`w_k(y) = u_k(y^{-1})` in the chart at $`\infty` are $`C^3` on
an open $`\Omega \subseteq \{\|y\| < \rho\}` with values in a compact $`K`, a subsequence of the
$`w_k` converges locally uniformly on $`\Omega` off a finite set $`Z` with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})`, the pole $`0` of this chart included.
Together with the plane chart this covers the whole three-pole sphere.

The $`C^3` regularity of $`w_k` at the pole is the removal of the singularity of $`u_k` at
$`\infty`. When the inner product of $`V` is the metric $`\langle v, w \rangle = \omega(v, J_0 w)`
of $`J_0` and the solutions take values in $`K` outside the disc of radius $`\rho^{-1}`, it is a
consequence rather than a hypothesis
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison_update_inv)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison_update_inv`):
each $`u_k` has a limit $`q_k \in K` at $`\infty`, the expression $`w_k` filled with $`q_k` at the
pole is smooth on the disc $`\|y\| < \rho`, and these filled maps have a subsequence converging as
above. The regularity of the limit and the bubbles at the points of $`Z` are not treated here.
Interior compactness at the long-neck end $`R \to \infty`, on the pair of pants and the caps of the
PSS planes, is in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck`.

*Manifold targets.* For a target manifold $`M` with a nondegenerate two-form $`\omega`, such as a
closed symplectic manifold, the family is built from the structures
{name}`TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex` applied to h₀, J, hJ and R on
the tangent bundle, and the energy identity of the family (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le)}`abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le`)
gives the same energy bound in terms of the symplectic area $`\int u^* \omega`. The compactness
theorem over a compact parameter window in a symplectic chart $`\varphi : M \supseteq U \to V`, such
as a Darboux chart (in the same namespace,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset`),
then applies to solutions whose images of $`\Omega` stay in a compact subset $`K` of the chart
source (in the same namespace,
{forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison`).
The Hamiltonians read in the chart, $`K_R(z, \varphi^{-1} y)`, are $`C^3` in $`(R, z, y)` by the
smoothness of the family; the structures read in the chart are supplied, as for fixed data, by any
family $`J'_R` with $`d\varphi_x \circ J_R(z, x) = J'_R(z, \varphi(x)) \circ d\varphi_x` that is
$`C^2` in $`(R, z, y)` on an open set containing $`C \times D \times \varphi(K)`. The limit is read
in $`M`: the coordinate maps converge locally uniformly off the bubbling points, and the maps
themselves converge pointwise to a continuous limit with values in $`K`.

*Closed manifolds.* When $`M` is closed, no chart condition is needed. Sizes in $`M` are measured
through an injective differentiable map $`e : M \to F`, such as the Whitney embedding, and the
compactness theorem in a closed manifold over a compact parameter window (in the namespace
{name}`TauCeti.SmoothTwoForm`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset)}`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`)
applies to the family: the Hamiltonian vector fields of $`K_R`, read in the charts of $`M`, are
$`C^2` jointly in $`(R, z)` and the chart coordinate (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation)}`contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation`),
and the structures read in the charts are assumed $`C^2`, as for a single datum. The result (in the
namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison`)
gives, for every sequence of solutions with parameters in a compact window
$`C \subseteq [0, \infty)` and areas at most $`A`, on every open $`\Omega` of a compact window of
the plane chart, a subsequence whose parameters converge in $`C` and which converges off a finite
set $`Z` of bubbling points with $`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})`, locally
uniformly after applying $`e` and pointwise in $`M`, with no condition on where the solutions take
their values. For the structures of the family built from period-one $`C^2` end structures this
regularity holds over the whole plane chart, the poles $`0` and $`1` included, since the family is
smooth jointly in the parameter, the domain point and the target point
({name}`TauCeti.SmoothTwoForm.Compatible.contMDiff_cappedComparisonAlmostComplex`). The same
conclusion therefore holds with no regularity hypothesis on the structures (in the namespace
{name}`TauCeti.SmoothTwoForm.Compatible`,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison`).
Near the pole $`\infty` the data are standard (in the namespace
{name}`TauCeti.SmoothTwoForm.Compatible`,
{forward (full := TauCeti.SmoothTwoForm.Compatible.exists_pos_forall_cappedComparison_eq_of_lt_norm)}`exists_pos_forall_cappedComparison_eq_of_lt_norm`),
and the compactness theorem at infinity in a closed manifold (in the namespace
{name}`TauCeti.SmoothTwoForm`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_inv)}`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_inv`)
gives the same conclusion in the chart $`y \mapsto y^{-1}`, the pole included
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_inv)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_inv`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). Together the two charts cover the
whole three-pole sphere, for every member of the family with parameter in $`C`. For $`C^1` solutions
the $`C^3` regularity at the pole is a consequence rather than a hypothesis, by the removal of the
singularity at infinity in a closed manifold
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_update_inv)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_update_inv`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`): each solution has a limit at
$`\infty`, and its expression in the chart at $`\infty`, filled with that limit at the pole, is
$`C^3` there. Outside the disc of radius $`T` every solution is $`J_0`-holomorphic with area at most
$`A + 2 (B_0 + B_1 + B_{\infty})`
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison)}`exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison`,
in the same namespace), which is what both statements at the pole use. That theorem applies, over a
compact window, the statement for any measurable set on which the data are standard
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.isComplexLinearMap_and_setIntegral_le_cappedComparison_of_eq)}`isComplexLinearMap_and_setIntegral_le_cappedComparison_of_eq`,
in the same namespace), whose holomorphy at a single point where the data are standard is
{forward (full := TauCeti.SmoothTwoForm.Compatible.isComplexLinearMap_perturbedMFDeriv_zero_of_cappedComparison_eq)}`isComplexLinearMap_perturbedMFDeriv_zero_of_cappedComparison_eq`,
in the namespace {name}`TauCeti.SmoothTwoForm.Compatible`. When the neck length at $`R` is at most
$`L`, the data are standard outside the disc of radius $`2 \exp (2\pi (L + 3))` (in the namespace
{name}`TauCeti.SmoothTwoForm.Compatible`,
{forward (full := TauCeti.SmoothTwoForm.Compatible.cappedComparison_eq_of_lt_norm)}`cappedComparison_eq_of_lt_norm`);
with $`L = R` for $`R \ge 0`, this is what the pole at the long-neck end $`R \to \infty` uses, in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Pole`. The
bubbles at the points of $`Z` and the regularity of the limit are not treated.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ} {J₀ : AlmostComplexStructure V}
  {J : Puncture → ℝ → V → AlmostComplexStructure V}

/-- *Solutions of the capped comparison family converge off finitely many bubbling points.* Let
$`H_q` be period-one $`C^3` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be
{lean}`ω`-compatible, and let $`J_q(t, x)` be period-one $`C^2` families of {lean}`ω`-tame
structures on the three ends. Fix a compact window $`C \subseteq [0, \infty)` of parameters and
compact sets $`D \subseteq \mathbb{R} \times \mathbb{R}` and $`K \subseteq V`. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be $`C^3` maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere solving the Floer equation
$`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)` of the comparison family, with
$`R_k \in C`, integrable symplectic area density, area
$`\int \omega(\partial_s u_k, \partial_t u_k) \le A`, and $`u_k(\Omega) \subseteq K` for an open
$`\Omega \subseteq D`. Then there are a subsequence $`\varphi`, a limit $`R_0 \in C` of
$`R_{\varphi n}`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})`, and a continuous
$`v : \Omega \setminus Z \to K` such that along $`\varphi` every disc about a point of $`Z`
eventually carries Floer energy at least $`\delta`, the differentials are uniformly bounded on every
compact subset of $`\Omega \setminus Z`, and $`u_{\varphi n} \to v` locally uniformly on
$`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 2 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {C : Set ℝ} {D : Set (ℝ × ℝ)} {K : Set V} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0)
    (hD : IsCompact D) (hK : IsCompact K) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, R k ∈ C) → (∀ k, ContDiff ℝ 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (cappedComparisonAlmostComplex h₀ J hJ (R k) (equivRealProdCLM.symm z) (u k z))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x I)
          (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, MapsTo (u k) Ω K) →
      (∀ k, Integrable fun z ↦
        ω (fderiv ℝ (u k) z stdComplexLineReal) (fderiv ℝ (u k) z stdComplexLineImag)) →
      (∀ k, ∫ z, ω (fderiv ℝ (u k) z stdComplexLineReal) (fderiv ℝ (u k) z stdComplexLineImag) ≤
        A) →
      ∃ (φ : ℕ → ℕ) (R₀ : ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧ R₀ ∈ C ∧
        Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧ ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x I)
          (u (φ n)) y) ∧
        (∀ C', IsCompact C' → C' ⊆ Ω \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C', ‖fderiv ℝ (u (φ n)) y‖ ≤ M) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) := by
  have hK' (v : ℂ) : ContDiffOn ℝ 3 (fun q : ℝ × ((ℝ × ℝ) × V) ↦
      cappedComparisonPerturbation H q.1 (equivRealProdCLM.symm q.2.1) q.2.2 v) univ :=
    (contDiff_cappedComparisonPerturbation_apply (n := 3) hH hHs v).contDiffOn
  have hJ' : ContDiffOn ℝ 2 (fun q : ℝ × ((ℝ × ℝ) × V) ↦ (cappedComparisonAlmostComplex h₀ J hJ
      q.1 (equivRealProdCLM.symm q.2.1) q.2.2).toLinearMap.toContinuousLinearMap) univ :=
    (contDiff_cappedComparisonAlmostComplex h₀ hJ hJp hJs).contDiffOn
  have hJt (R : ℝ) (w : ℂ) (x : V) : ω.Tames (cappedComparisonAlmostComplex h₀ J hJ R w x) := by
    rw [cappedComparisonAlmostComplex_def]
    exact tames_cappedAlmostComplex h₀ _ _ w x
  obtain ⟨δ, hδ, hconv⟩ := ω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset
    (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
    (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x I)
    (J := fun R z x ↦ cappedComparisonAlmostComplex h₀ J hJ R (equivRealProdCLM.symm z) x)
    isOpen_univ (hK' 1) (hK' I) hJ' hC hD hK (subset_univ _) fun R _ z _ x _ ↦ hJt R _ x
  refine ⟨δ, hδ, fun Ω R u A hΩ hΩD hRC hu hfl huK hA harea ↦ ?_⟩
  -- The Floer energy over `Ω` is at most the energy over the plane, which exceeds the area by at
  -- most `2 (B₀ + B₁ + B_∞)`.
  have hE (k : ℕ) :=
    ω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le h₀ hJ hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀ (hRC k)) ((hu k).of_le (by norm_num)) (hfl k)
      (hA k) (harea k) Ω
  -- A solution of finite area has finite energy.
  have hint (k : ℕ) := (ω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (R k) ((hu k).of_le (by norm_num))).2 (hA k)
  exact hconv hΩ hΩD hRC (fun k ↦ (hu k).contDiffOn) (fun k z _ ↦ hfl k z) huK
    (fun k ↦ (hint k).integrableOn) hE

/-- *Solutions of the capped comparison family near the pole $`\infty`.* Let $`H_q` be period-one
$`C^1` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be {lean}`ω`-compatible and let
$`J_q(t, x)` be {lean}`ω`-tame end structures. Fix a compact window $`C \subseteq [0, \infty)` of
parameters. There is a radius $`T > 0` with the following property. Let $`u` be a $`C^1` map of the
plane chart $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere solving the
Floer equation $`(du - X_{K_R})^{0,1} = 0` for the structures $`J_R(z, u)` of the comparison family,
with $`R \in C`, integrable symplectic area density and area
$`\int \omega(\partial_s u, \partial_t u) \le A`. Then outside the disc of radius $`T`, in complex
coordinates, $`u` is {lean}`J₀`-holomorphic, and its area there is at most
$`A + 2 (B_0 + B_1 + B_{\infty})`. -/
theorem exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {C : Set ℝ} (hC : IsCompact C)
    (hC₀ : C ⊆ Ici 0) :
    ∃ T > 0, ∀ ⦃R : ℝ⦄ ⦃u : ℝ × ℝ → V⦄ ⦃A : ℝ⦄, R ∈ C → ContDiff ℝ 1 u →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (cappedComparisonAlmostComplex h₀ J hJ R (equivRealProdCLM.symm z) (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x I)
          u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (Integrable fun z ↦
        ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) →
      ∫ z, ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) ≤ A →
      (∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ, IsComplexLinearMap
        (AlmostComplexStructure.product ℝ) J₀ (fderiv ℝ u z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫ z in equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ,
        ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) ≤
          A + 2 * ∑ q, B q := by
  -- Outside the disc of radius `T` the data of the family are standard for every `R ∈ C`.
  obtain ⟨T, hT, hT'⟩ := ω.exists_pos_forall_cappedComparison_eq_of_lt_norm (H := H) h₀ hJ hC
  set S : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ
  have hstd {R : ℝ} (hR : R ∈ C) {z : ℝ × ℝ} (hz : z ∈ S) (x : V) :
      cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x = 0 ∧
        cappedComparisonAlmostComplex h₀ J hJ R (equivRealProdCLM.symm z) x = J₀ :=
    have h := hT' R hR _ (by simpa [S] using hz)
    ⟨h.1 x, h.2 x⟩
  refine ⟨T, hT, fun R u A hR hu hfl hA harea ↦ ?_⟩
  -- On `S` the Floer equation and the energy density are those of the unperturbed problem.
  have hzero {z : ℝ × ℝ} (hz : z ∈ S) (v : ℂ) :
      (fun x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x v) =
        fun _ ↦ 0 := funext fun x ↦ by simp [(hstd hR hz x).1]
  have hdens {z : ℝ × ℝ} (hz : z ∈ S) :
      ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag) =
        ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x I)
          u z := by
    rw [ω.floerEnergyDensity_congr_perturbation u (Ks' := fun _ _ ↦ 0)
      (Kt' := fun _ _ ↦ 0) (hzero hz 1) (hzero hz I), floerEnergyDensity_zero]
  have hSm : MeasurableSet S := (isClosed_closedBall.isOpen_compl.preimage
    equivRealProdCLM.symm.continuous).measurableSet
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have h := hfl z
    rwa [(hstd hR hz _).2, ω.perturbedFDeriv_congr u (Ks' := fun _ _ ↦ 0)
      (Kt' := fun _ _ ↦ 0) (hzero hz 1) (hzero hz I),
      perturbedFDeriv_const ω (fun _ ↦ 0) (fun _ ↦ 0)] at h
  · -- The area outside the disc of radius `T` is at most the energy, which exceeds the total area
    -- by at most `2 (B₀ + B₁ + B_∞)`.
    rw [setIntegral_congr_fun hSm fun z hz ↦ hdens hz]
    exact ω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le h₀ hJ hH hHs hB
      (hC₀ hR) hu hfl hA harea S

open TauCeti.Complex (realChart) in
/-- *Solutions of the capped comparison family converge near the pole $`\infty`.* Let $`H_q` be
period-one $`C^1` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be {lean}`ω`-compatible and let
$`J_q(t, x)` be {lean}`ω`-tame end structures. Fix a compact window $`C \subseteq [0, \infty)` of
parameters and a compact $`K \subseteq V`. There are a radius $`\rho > 0` and a threshold
$`\delta > 0` with the following property. Let $`u_k` be $`C^1` maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere solving the Floer equation
$`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)` of the comparison family, with
$`R_k \in C`, integrable symplectic area density and area
$`\int \omega(\partial_s u_k, \partial_t u_k) \le A`. Let $`w_k` be their expressions in the chart
$`y \mapsto y^{-1}` at the pole $`\infty`: $`C^3` maps on an open set $`\Omega` of the disc
$`\|y\| < \rho`, with $`w_k(y) = u_k(y^{-1})` for $`y \ne 0` and $`w_k(\Omega) \subseteq K`. Then
there are a subsequence $`\varphi`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})`, and a continuous
$`v : \Omega \setminus Z \to K` such that along $`\varphi` every disc about a point of $`Z`
eventually carries area of $`w_k` at least $`\delta`, the differentials of the $`w_k` are uniformly
bounded on every compact subset of $`\Omega \setminus Z`, and $`w_{\varphi n} \to v` locally
uniformly on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison_inv
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hJ : ∀ q t x, ω.Tames (J q t x))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {C : Set ℝ} {K : Set V} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) (hK : IsCompact K) :
    ∃ ρ > 0, ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u w : ℕ → ℝ × ℝ → V⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 ρ →
      (∀ k, R k ∈ C) → (∀ k, ContDiff ℝ 1 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (cappedComparisonAlmostComplex h₀ J hJ (R k) (equivRealProdCLM.symm z) (u k z))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x I)
          (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, Integrable fun z ↦
        ω (fderiv ℝ (u k) z stdComplexLineReal) (fderiv ℝ (u k) z stdComplexLineImag)) →
      (∀ k, ∫ z, ω (fderiv ℝ (u k) z stdComplexLineReal) (fderiv ℝ (u k) z stdComplexLineImag) ≤
        A) →
      (∀ k, ContDiffOn ℝ 3 (w k) Ω) →
      (∀ k, ∀ y ∈ Ω, y ≠ 0 → w k y = u k (realChart (fun ζ ↦ ζ⁻¹) y)) →
      (∀ k, MapsTo (w k) Ω K) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω,
          ω (fderiv ℝ (w (φ n)) y stdComplexLineReal) (fderiv ℝ (w (φ n)) y stdComplexLineImag)) ∧
        (∀ C', IsCompact C' → C' ⊆ Ω \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C', ‖fderiv ℝ (w (φ n)) y‖ ≤ M) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ w (φ n)) v atTop (Ω \ ↑Z) := by
  obtain ⟨T, hT, hstd⟩ :=
    ω.exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison h₀ hJ hH hHs hB hC
      hC₀
  obtain ⟨δ, hδ, hconv⟩ :=
    ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_inv h₀.tames T hK
  refine ⟨T⁻¹, inv_pos.2 hT, δ, hδ,
    fun Ω R u w A hΩ hΩρ hRC hu hfl hA harea hw hwu hwK ↦ ?_⟩
  have h (k : ℕ) := hstd (hRC k) (hu k) (hfl k) (hA k) (harea k)
  exact hconv hΩ hΩρ (fun k z _ ↦ (hu k).differentiable one_ne_zero z) (fun k ↦ (h k).1)
    (fun k ↦ (hA k).integrableOn) (fun k ↦ (h k).2) hw hwu hwK

open TauCeti.Complex (realChart) in
/-- *Solutions of the capped comparison family converge near the pole $`\infty`, the singularity
removed.* Let the inner product of {lean}`V` be the metric
$`\langle v, w \rangle = \omega(v, J_0 w)` of the compatible structure {lean}`J₀`, let $`H_q` be
period-one $`C^1` Hamiltonians with $`|H_q| \le B_q` and let $`J_q(t, x)` be {lean}`ω`-tame end
structures. Fix a compact window $`C \subseteq [0, \infty)` of parameters and a compact
$`K \subseteq V`. There are a radius $`\rho > 0` and a threshold $`\delta > 0` with the following
property. Let $`u_k` be $`C^1` maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere solving the Floer equation
$`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)` of the comparison family, with
$`R_k \in C`, integrable symplectic area density, area
$`\int \omega(\partial_s u_k, \partial_t u_k) \le A`, and values in {lean}`K` outside the disc of
radius $`\rho^{-1}`. Then each $`u_k` has a limit $`q_k \in K` at the pole $`\infty`, and its
expression $`w_k(y) = u_k(y^{-1})` in the chart at $`\infty`, filled with $`q_k` at $`0`, is smooth
on the disc $`\|y\| < \rho`. For every open set $`\Omega` of that disc there are a subsequence
$`\varphi`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})`, and a continuous
$`v : \Omega \setminus Z \to K` such that along $`\varphi` every disc about a point of $`Z`
eventually carries area of $`w_k` at least $`\delta`, the differentials of the $`w_k` are uniformly
bounded on every compact subset of $`\Omega \setminus Z`, and $`w_{\varphi n} \to v` locally
uniformly on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison_update_inv
    (ω : SymplecticForm V) (h₀ : ω.Compatible J₀) (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w)
    (hJ : ∀ q t x, ω.Tames (J q t x)) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 1 (uncurry (H q))) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {C : Set ℝ} {K : Set V} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) (hK : IsCompact K) :
    ∃ ρ > 0, ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 ρ →
      (∀ k, R k ∈ C) → (∀ k, ContDiff ℝ 1 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (cappedComparisonAlmostComplex h₀ J hJ (R k) (equivRealProdCLM.symm z) (u k z))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x I)
          (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, Integrable fun z ↦
        ω (fderiv ℝ (u k) z stdComplexLineReal) (fderiv ℝ (u k) z stdComplexLineImag)) →
      (∀ k, ∫ z, ω (fderiv ℝ (u k) z stdComplexLineReal) (fderiv ℝ (u k) z stdComplexLineImag) ≤
        A) →
      (∀ k, MapsTo (u k) (equivRealProdCLM.symm ⁻¹' (closedBall 0 ρ⁻¹)ᶜ) K) →
      ∃ (q : ℕ → V) (w : ℕ → ℝ × ℝ → V),
        (∀ k, q k ∈ K ∧ Tendsto (u k) (cocompact (ℝ × ℝ)) (𝓝 (q k))) ∧
        (∀ k, w k = update (fun y ↦ u k (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)) ∧
        (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (w k) (equivRealProdCLM.symm ⁻¹' ball 0 ρ)) ∧
        ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧
          ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
          (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω,
            ω (fderiv ℝ (w (φ n)) y stdComplexLineReal)
              (fderiv ℝ (w (φ n)) y stdComplexLineImag)) ∧
          (∀ C', IsCompact C' → C' ⊆ Ω \ ↑Z →
            ∃ M, ∀ n, ∀ y ∈ C', ‖fderiv ℝ (w (φ n)) y‖ ≤ M) ∧
          ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
          TendstoLocallyUniformlyOn (fun n ↦ w (φ n)) v atTop (Ω \ ↑Z) := by
  obtain ⟨T, hT, hstd⟩ :=
    ω.exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison h₀ hJ hH hHs hB hC
      hC₀
  obtain ⟨δ, hδ, hconv⟩ :=
    ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_update_inv hg T hK
  refine ⟨T⁻¹, inv_pos.2 hT, δ, hδ, fun Ω R u A hΩ hΩρ hRC hu hfl hA harea huK ↦ ?_⟩
  simp only [inv_inv] at huK
  have h (k : ℕ) := hstd (hRC k) (hu k) (hfl k) (hA k) (harea k)
  exact hconv hΩ hΩρ (fun k ↦ (hu k).contDiffOn) (fun k ↦ (h k).1) (fun k ↦ (hA k).integrableOn)
    (fun k ↦ (h k).2) huK

end TauCeti.SymplecticForm

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {H : Puncture → ℝ → M → ℝ}

/-- *The data of the capped comparison family are standard beyond a radius controlled by the neck
length.* If the neck length at the parameter {lean}`R` is at most {lean}`L`, then outside the disc
of radius $`2 \exp (2\pi (L + 3))` the perturbation $`K_R` vanishes and the structure $`J_R` is the
base structure {lean}`J₀`. Unlike {forward}`exists_pos_forall_cappedComparison_eq_of_lt_norm`, no
compact window of parameters is fixed: for $`R \ge 0` one may take $`L = R`
({name}`comparisonNeckLength_le_max`), so this applies along the long-neck end $`R \to \infty`. -/
theorem cappedComparison_eq_of_lt_norm (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    {R L : ℝ} (hL : comparisonNeckLength R ≤ L) {w : ℂ}
    (hw : 2 * Real.exp (2 * Real.pi * (L + 3)) < ‖w‖) :
    (∀ x, cappedComparisonPerturbation H R w x = 0) ∧
      h₀.cappedComparisonAlmostComplex J hJ R w = J₀ := by
  rw [cappedComparisonPerturbation_def, h₀.cappedComparisonAlmostComplex_def J hJ R]
  exact ⟨cappedPerturbation_eq_zero_of_lt_norm hL hw,
    h₀.cappedAlmostComplex_eq_base_of_notMem_truncation J hJ _
      (notMem_truncation_of_lt_norm (by linarith) hw)⟩

/-- Over a compact window {lean}`C` of parameters, the data of the capped comparison family in a
manifold are standard outside a disc: beyond some radius $`T`, for every $`R \in C`, the
perturbation $`K_R` vanishes and the structure $`J_R` is the base structure {lean}`J₀`. -/
theorem exists_pos_forall_cappedComparison_eq_of_lt_norm (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    {C : Set ℝ} (hC : IsCompact C) :
    ∃ T > 0, ∀ R ∈ C, ∀ w : ℂ, T < ‖w‖ →
      (∀ x, cappedComparisonPerturbation H R w x = 0) ∧
        h₀.cappedComparisonAlmostComplex J hJ R w = J₀ := by
  obtain ⟨L₀, hL₀⟩ := hC.exists_bound_of_continuousOn
    (contDiff_comparisonNeckLength (n := 0)).continuous.continuousOn
  exact ⟨2 * Real.exp (2 * Real.pi * (L₀ + 3)), by positivity, fun R hR w hw ↦
    h₀.cappedComparison_eq_of_lt_norm J hJ ((le_abs_self _).trans (by simpa using hL₀ R hR)) hw⟩

/-- *Solutions of the capped comparison family are {lean}`J₀`-holomorphic where its data are
standard.* At a point {lean}`z` of the plane chart $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}`
of the three-pole sphere where the datum $`K_R` vanishes and the structure $`J_R` is the base
structure {lean}`J₀`, a solution {lean}`u` of the Floer equation $`(du - X_{K_R})^{0,1} = 0` for the
structures $`J_R(z, u)` of the comparison family solves the Cauchy–Riemann equation
$`\partial_t u = J_0(u) \partial_s u` at {lean}`z`. -/
theorem isComplexLinearMap_perturbedMFDeriv_zero_of_cappedComparison_eq (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    {R : ℝ} {u : ℝ × ℝ → M} {z : ℝ × ℝ}
    (hstd : (∀ x, cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x = 0) ∧
      h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm z) = J₀)
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (σ.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
      (σ.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap := by
  have hzero (v : ℂ) : (fun x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x v) =
      fun _ ↦ 0 := funext fun x ↦ by simp [hstd.1 x]
  rwa [hstd.2, σ.perturbedMFDeriv_congr_perturbation u (Ks' := fun _ _ ↦ 0) (Kt' := fun _ _ ↦ 0)
    (hzero 1) (hzero Complex.I)] at hfl

end TauCeti.SmoothTwoForm.Compatible

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}

/-- *The Hamiltonian vector fields of the capped comparison family are $`C^2` in every chart.* For
period-one $`C^3` Hamiltonians $`H_q`, the Hamiltonian vector field of each component
$`(R, z) \mapsto K_R(z)(w)` of the family, read in the real coordinates
$`(R, z) \in \mathbb{R} \times (\mathbb{R} \times \mathbb{R})` and in the chart of {lean}`M` at
{lean}`α`, is $`C^2` on the whole parameter space times the chart target. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (w : ℂ) (α : M) :
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α fun (p : ℝ × (ℝ × ℝ)) y ↦
      cappedComparisonPerturbation H p.1 (equivRealProdCLM.symm p.2) y w)
      (univ ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (U := univ)
    (fun _ _ _ ↦ (contMDiff_cappedComparisonPerturbation_apply (n := 3) hH hHs w
      ).contMDiffAt) α

/-- *Solutions of the capped comparison family in a symplectic chart of a manifold converge off
finitely many bubbling points.* Let {lean}`ω` be a nondegenerate two-form on {lean}`M`, let $`H_q`
be period-one $`C^3` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be {lean}`ω`-compatible and
let $`J_q(t)` be {lean}`ω`-tame end structures. Let {lean}`φ` be a smooth partial diffeomorphism
from {lean}`M` onto an open subset of {lean}`V` pulling the symplectic form {lean}`ω₀` back to
{lean}`ω` on a compact set {lean}`K ⊆ φ.source`, such as a Darboux chart, and let $`J'_R(z, y)` be
the structures $`J_R` of the comparison family read in the chart,
$`d\varphi_x \circ J_R(z, x) = J'_R(z, \varphi(x)) \circ d\varphi_x` for $`R \in C`, $`z \in D` and
$`x \in K`, and $`C^2` jointly in $`(R, z, y)` on an open set {lean}`W` containing
$`C \times D \times \varphi(K)`, where $`C \subseteq [0, \infty)` is a compact window of parameters
and $`D \subseteq \mathbb{R} \times \mathbb{R}` is compact. There is a threshold $`\delta > 0` with
the following property. Let $`u_k` be $`C^3` maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into {lean}`M` solving the
Floer equation $`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)` of the comparison
family, with $`R_k \in C`, integrable symplectic area density, area $`\int u^* \omega \le A`, and
$`u_k(\Omega) \subseteq K` for an open $`\Omega \subseteq D`. Then there are a subsequence $`\psi`,
a limit $`R_0 \in C` of $`R_{\psi n}`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})`, and a map $`v`, continuous on
$`\Omega \setminus Z` with values in {lean}`K`, such that along $`\psi` every disc about a point of
$`Z` eventually carries Floer energy at least $`\delta`, the differentials of the coordinate maps
$`\varphi \circ u_{\psi n}` are uniformly bounded on every compact subset of $`\Omega \setminus Z`,
the coordinate maps converge to $`\varphi \circ v` locally uniformly on $`\Omega \setminus Z`, and
$`u_{\psi n} \to v` pointwise on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {J' : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {C : Set ℝ} {D : Set (ℝ × ℝ)} {K : Set M}
    (hφ : ∀ x ∈ K, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJJ' : ∀ R ∈ C, ∀ z ∈ D, ∀ x ∈ K, IsComplexLinearMap
      ((h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm z)).almostComplexStructureAt
        x) (J' R z (φ x)) (mvfderiv I φ x).toLinearMap)
    {W : Set (ℝ × ((ℝ × ℝ) × V))} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun q : ℝ × ((ℝ × ℝ) × V) ↦ (J' q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W)
    (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) (hD : IsCompact D) (hK : IsCompact K)
    (hKφ : K ⊆ φ.source) (hCDKW : C ×ˢ (D ×ˢ (φ '' K)) ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, MapsTo (u k) Ω K) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (ψ : ℕ → ℕ) (R₀ : ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧ R₀ ∈ C ∧
        Tendsto (fun n ↦ R (ψ n)) atTop (𝓝 R₀) ∧ ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (ψ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (ψ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (ψ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ Ω \ ↑Z →
          ∃ M', ∀ n, ∀ y ∈ L, ‖fderiv ℝ (φ ∘ u (ψ n)) y‖ ≤ M') ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ φ ∘ u (ψ n)) (φ ∘ v) atTop (Ω \ ↑Z) ∧
        ∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (ψ n) y) atTop (𝓝 (v y)) := by
  -- The Hamiltonians of the family, read in the chart, are jointly `C³` in `(R, z, y)` over the
  -- chart target: they are the smooth data on `ℂ × (ℝ × M)` composed with
  -- `(R, z, y) ↦ (z, (R, φ⁻¹ y))`.
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × ((ℝ × ℝ) × V)) (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℝ).prod I)) 3
      (fun q : ℝ × ((ℝ × ℝ) × V) ↦ (equivRealProdCLM.symm q.2.1, (q.1, φ.symm q.2.2)))
      (univ ×ˢ (univ ×ˢ φ.target)) :=
    (equivRealProdCLM.symm.contDiff.comp (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
      |>.prodMk (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((φ.symm.contMDiffOn.of_le (WithTop.coe_le_coe.2 le_top)).comp
          (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn fun _ hq ↦ hq.2.2))
  have hK' (w : ℂ) : ContDiffOn ℝ 3 (fun q : ℝ × ((ℝ × ℝ) × V) ↦
      cappedComparisonPerturbation H q.1 (equivRealProdCLM.symm q.2.1) (φ.symm q.2.2) w)
      (univ ×ˢ (univ ×ˢ φ.target)) :=
    (contMDiffOn_iff_contDiffOn.1 ((contMDiff_cappedComparisonPerturbation (n := 3) hH hHs
      ).comp_contMDiffOn hg)).clm_apply contDiffOn_const
  have hJt (R : ℝ) (w : ℂ) (x : M) :=
    h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R w x
  have hWt : IsOpen (W ∩ univ ×ˢ (univ ×ˢ φ.target)) :=
    hW.inter (isOpen_univ.prod (isOpen_univ.prod φ.open_target))
  have hDKW : C ×ˢ (D ×ˢ (φ '' K)) ⊆ W ∩ univ ×ˢ (univ ×ˢ φ.target) :=
    subset_inter hCDKW (prod_mono (subset_univ _)
      (prod_mono (subset_univ _) (φ.toPartialEquiv.mapsTo.mono_left hKφ).image_subset))
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset
    φ (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
    (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
    (J := fun R z x ↦
      (h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm z)).almostComplexStructureAt
        x) hφ hJJ' hWt ((hK' 1).mono inter_subset_right) ((hK' Complex.I).mono inter_subset_right)
        (hJ'.mono inter_subset_left) hC hD hK hKφ hDKW fun R _ z _ x _ ↦ hJt R _ x
  refine ⟨δ, hδ, fun Ω R u A hΩ hΩD hRC hu hfl huK hA harea ↦ ?_⟩
  -- The Floer energy over `Ω` is at most the energy over the plane, which exceeds the area by at
  -- most `2 (B₀ + B₁ + B_∞)`.
  have hE (k : ℕ) : ∫ z in Ω, ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
      (u k) z ≤
        A + 2 * ∑ q, B q :=
    hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀ (hRC k)) ((hu k).of_le (by norm_num))
      (fun z ↦ hJt _ _ _) (hfl k) (hA k) (harea k) Ω
  -- A solution of finite area has finite energy.
  have hint (k : ℕ) := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (R k) ((hu k).of_le (by norm_num))).2 (hA k)
  exact hconv hΩ hΩD hRC (fun k ↦ (hu k).contMDiffOn) (fun k z _ ↦ hfl k z) huK
    (fun k ↦ (hint k).integrableOn) hE

/-- *Solutions of the capped comparison family where its data are standard.* Let {lean}`ω` be a
nondegenerate two-form on {lean}`M`, let $`H_q` be period-one $`C^1` Hamiltonians with
$`|H_q| \le B_q`, let {lean}`J₀` be {lean}`ω`-compatible and let $`J_q(t)` be {lean}`ω`-tame end
structures. Let $`R \ge 0`, and let {lean}`S` be a measurable set of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere on which the datum $`K_R`
vanishes and the structure $`J_R` is the base structure {lean}`J₀`. Let {lean}`u` be a $`C^1` map of
the plane chart into {lean}`M` solving the Floer equation $`(du - X_{K_R})^{0,1} = 0` for the
structures $`J_R(z, u)` of the comparison family, with integrable symplectic area density and area
$`\int u^* \omega \le A`. Then {lean}`u` is {lean}`J₀`-holomorphic on {lean}`S`, and its area over
{lean}`S` is at most $`A + 2 (B_0 + B_1 + B_{\infty})`. -/
theorem isComplexLinearMap_and_setIntegral_le_cappedComparison_of_eq
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {R : ℝ} (hR : 0 ≤ R) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S)
    (hstd : ∀ z ∈ S, (∀ x, cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x = 0) ∧
      h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm z) = J₀)
    {u : ℝ × ℝ → M} {A : ℝ} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap)
    (hA : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ))
    (harea : ∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A) :
    (∀ z ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) ∧
    ∫ z in S, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A + 2 * ∑ q, B q := by
  -- On `S` the Floer equation and the energy density are those of the unperturbed problem.
  have hzero {z : ℝ × ℝ} (hz : z ∈ S) (v : ℂ) :
      (fun x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x v) =
        fun _ ↦ 0 := funext fun x ↦ by simp [(hstd z hz).1 x]
  have hdens (z : ℝ × ℝ) (hz : z ∈ S) :
      (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) =
        ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          u z := by
    rw [ω.floerEnergyDensity_congr_perturbation u (Ks' := fun _ _ ↦ 0)
      (Kt' := fun _ _ ↦ 0) (hzero hz 1) (hzero hz Complex.I), floerEnergyDensity_zero]
  refine ⟨fun z hz ↦
    h₀.isComplexLinearMap_perturbedMFDeriv_zero_of_cappedComparison_eq J hJ (hstd z hz) (hfl z), ?_⟩
  · -- The area over `S` is at most the energy, which exceeds the total area by at most
    -- `2 (B₀ + B₁ + B_∞)`.
    exact (setIntegral_congr_fun hS fun z hz ↦ hdens z hz).trans_le
      (hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs hB hR hu
        (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R _ _) hfl
        hA harea S)

/-- *Solutions of the capped comparison family in a manifold near the pole $`\infty`.* Let {lean}`ω`
be a nondegenerate two-form on {lean}`M`, let $`H_q` be period-one $`C^1` Hamiltonians with
$`|H_q| \le B_q`, let {lean}`J₀` be {lean}`ω`-compatible and let $`J_q(t)` be {lean}`ω`-tame end
structures. Fix a compact window $`C \subseteq [0, \infty)` of parameters. There is a radius
$`T > 0` with the following property. Let $`u` be a $`C^1` map of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into {lean}`M` solving the
Floer equation $`(du - X_{K_R})^{0,1} = 0` for the structures $`J_R(z, u)` of the comparison family,
with $`R \in C`, integrable symplectic area density and area $`\int u^* \omega \le A`. Then outside
the disc of radius $`T`, in complex coordinates, $`u` is {lean}`J₀`-holomorphic, and its area there
is at most $`A + 2 (B_0 + B_1 + B_{\infty})`. -/
theorem exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) {C : Set ℝ} (hC : IsCompact C)
    (hC₀ : C ⊆ Ici 0) :
    ∃ T > 0, ∀ ⦃R : ℝ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃A : ℝ⦄, R ∈ C → ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ R
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) →
      (Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) →
      ∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A →
      (∀ z ∈ equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap) ∧
      ∫ z in equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ,
        (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A + 2 * ∑ q, B q := by
  -- Outside the disc of radius `T` the data of the family are standard for every `R ∈ C`.
  obtain ⟨T, hT, hT'⟩ := h₀.exists_pos_forall_cappedComparison_eq_of_lt_norm (H := H) J hJ hC
  have hSm : MeasurableSet (equivRealProdCLM.symm ⁻¹' (closedBall 0 T)ᶜ) :=
    (isClosed_closedBall.isOpen_compl.preimage equivRealProdCLM.symm.continuous).measurableSet
  exact ⟨T, hT, fun R u A hR hu hfl hA harea ↦
    hω.isComplexLinearMap_and_setIntegral_le_cappedComparison_of_eq h₀ hJ hH hHs hB (hC₀ hR) hSm
      (fun z hz ↦ hT' R hR _ (by simpa using hz)) hu hfl hA harea⟩

section Closed

variable [I.Boundaryless] [CompactSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- *Solutions of the capped comparison family in a closed manifold converge off finitely many
bubbling points.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, such as
a closed symplectic manifold, let $`H_q` be period-one $`C^3` Hamiltonians with $`|H_q| \le B_q`,
let {lean}`J₀` be {lean}`ω`-compatible and let $`J_q(t)` be {lean}`ω`-tame end structures. Let the
structures $`J_R(z, x)` of the comparison family, read in the chart at every point of {lean}`M`, be
$`C^2` jointly in $`(R, z)` and the chart coordinate, for $`(R, z)` in an open set {lean}`W`. Let
$`e : M \to F` be injective and differentiable, such as the Whitney embedding of {lean}`M`, fix a
compact window $`C \subseteq [0, \infty)` of parameters and a compact
$`D \subseteq \mathbb{R} \times \mathbb{R}` with $`C \times D \subseteq W`, and over $`C \times D`
let the structures be uniformly tame with respect to {lean}`e`,
$`c \, \|de(v)\|^2 \le \omega(v, J_R v)` with $`c > 0`, and let the pushforwards through {lean}`e`
of the Hamiltonian vector fields of the two components of $`K_R` be at most {lean}`L`. There is a
threshold $`\delta > 0` with the following property. Let $`u_k` be $`C^3` maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into {lean}`M` solving the
Floer equation $`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)` of the comparison
family, with $`R_k \in C`, integrable symplectic area density and area $`\int u^* \omega \le A`, and
let $`\Omega \subseteq D` be open. Then there are a subsequence $`\varphi`, a limit $`R_0 \in C` of
$`R_{\varphi n}`, and a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})` such that, along $`\varphi`, every disc about
a point of $`Z` eventually carries Floer energy at least $`\delta`, the energy densities are
uniformly bounded on every compact subset of $`\Omega \setminus Z`, and the solutions converge on
$`\Omega \setminus Z` to a continuous map $`v`, locally uniformly after applying {lean}`e` and
pointwise in {lean}`M`.

Unlike
{name}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappedComparison`, no
condition is put on where the solutions take their values. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {W : Set (ℝ × (ℝ × ℝ))} (hW : IsOpen W)
    (hJR : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry fun R z ↦
      (h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm z)).almostComplexStructureAt))
      (W ×ˢ (extChartAt I α).target))
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {C : Set ℝ} {D : Set (ℝ × ℝ)} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) (hD : IsCompact D)
    (hCDW : C ×ˢ D ⊆ W) {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ R ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm z)).almostComplexStructureAt
        x v))
    (hLs : ∀ R ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ R ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ ∈ C, Tendsto (fun n ↦ R (φ n)) atTop (𝓝 R₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ L', IsCompact L' → L' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L', ω.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- The Hamiltonian vector fields of the family are `C²` in every chart, over all parameters.
  have hX (w : ℂ) (α : M) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation hH hHs w α).mono
      (prod_mono (subset_univ W) subset_rfl)
  have hJt (R : ℝ) (w : ℂ) (x : M) :=
    h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R w x
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
      (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      (J := fun R z ↦ (h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt)
      he he_inj hW hC hD hCDW hJR
      (hX 1) (hX Complex.I)
      (fun R _ z _ x ↦ hJt R _ x) hc hJc hLs hLt
  refine ⟨δ, hδ, fun Ω R u A hΩ hΩD hRC hu hfl hA harea ↦ ?_⟩
  -- The Floer energy over `Ω` is at most the energy over the plane, which exceeds the area by at
  -- most `2 (B₀ + B₁ + B_∞)`.
  -- A solution of finite area has finite energy.
  have hint (k : ℕ) := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (R k) ((hu k).of_le (by norm_num))).2 (hA k)
  refine hconv hΩ hΩD hRC (fun k ↦ (hu k).contMDiffOn) (fun k z _ ↦ hfl k z)
    (fun k ↦ (hint k).integrableOn) fun k ↦
      hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH
        (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀ (hRC k)) ((hu k).of_le (by norm_num))
        (fun z ↦ hJt _ _ _) (hfl k) (hA k) (harea k) Ω

open TauCeti.Complex (realChart) in
/-- *Solutions of the capped comparison family in a closed manifold converge near the pole
$`\infty`.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let $`H_q` be
period-one $`C^1` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be {lean}`ω`-compatible and let
$`J_q(t)` be {lean}`ω`-tame end structures. Let $`e : M \to F` be injective and differentiable, with
{lean}`J₀` uniformly tame with respect to {lean}`e`, $`c \, \|de(v)\|^2 \le \omega(v, J_0 v)` with
$`c > 0`, and fix a compact window $`C \subseteq [0, \infty)` of parameters. There are a radius
$`\rho > 0` and a threshold $`\delta > 0` with the following property. Let $`u_k` be $`C^1` maps of
the plane chart $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into
{lean}`M` solving the Floer equation $`(du - X_{K_{R_k}})^{0,1} = 0` for the structures
$`J_{R_k}(z, u)` of the comparison family, with $`R_k \in C`, integrable symplectic area density and
area $`\int u^* \omega \le A`. Let $`w_k` be their expressions in the chart $`y \mapsto y^{-1}` at
the pole $`\infty`: $`C^3` maps on an open set $`\Omega` of the disc $`\|y\| < \rho`, with
$`w_k(y) = u_k(y^{-1})` for $`y \ne 0`. Then there are a subsequence $`\varphi` and a finite set
$`Z \subseteq \Omega` with $`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})` such that, along
$`\varphi`, every disc about a point of $`Z` eventually carries area of $`w_k` at least $`\delta`,
the area densities of the $`w_k` are uniformly bounded on every compact subset of
$`\Omega \setminus Z`, and the $`w_k` converge on $`\Omega \setminus Z` to a continuous map $`v`,
locally uniformly after applying {lean}`e` and pointwise in {lean}`M`.

Together with
{name}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison`
in the plane chart, this covers the whole three-pole sphere. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_inv
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ}
    (hc : 0 < c) (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ ρ > 0, ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u w : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 ρ →
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (w k) Ω) →
      (∀ k, ∀ y ∈ Ω, y ≠ 0 → w k y = u k (realChart (fun ζ ↦ ζ⁻¹) y)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω,
          (SmoothBundleForm.eval₂ ω (w (φ n) y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) ∧
        (∀ L', IsCompact L' → L' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L',
          (SmoothBundleForm.eval₂ ω (w (φ n) y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ) ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ w (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨T, hT, hstd⟩ :=
    hω.exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison h₀ hJ hH hHs hB hC
      hC₀
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_inv
    J₀ (fun x ↦ (h₀.compatibleAt x).tames) he he_inj hc hJc T
  refine ⟨T⁻¹, inv_pos.2 hT, δ, hδ,
    fun Ω R u w A hΩ hΩρ hRC hu hfl hA harea hw hwu ↦ ?_⟩
  have h (k : ℕ) := hstd (hRC k) (hu k) (hfl k) (hA k) (harea k)
  exact hconv hΩ hΩρ (fun k z _ ↦ (hu k).mdifferentiableAt one_ne_zero) (fun k ↦ (h k).1)
    (fun k ↦ (hA k).integrableOn) (fun k ↦ (h k).2) hw hwu

open TauCeti.Complex (realChart) in
/-- *Solutions of the capped comparison family in a closed manifold converge near the pole
$`\infty`, the singularity removed.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold
{lean}`M`, let $`H_q` be period-one $`C^1` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be
{lean}`ω`-compatible and let $`J_q(t)` be {lean}`ω`-tame end structures. Let $`e : M \to F` be
injective and differentiable, with {lean}`J₀` uniformly tame with respect to {lean}`e`,
$`c \, \|de(v)\|^2 \le \omega(v, J_0 v)` with $`c > 0`, and fix a compact window
$`C \subseteq [0, \infty)` of parameters. There are a radius $`\rho > 0` and a threshold
$`\delta > 0` with the following property. Let $`u_k` be $`C^1` maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into {lean}`M` solving the
Floer equation $`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)` of the comparison
family, with $`R_k \in C`, integrable symplectic area density and area $`\int u^* \omega \le A`.
Then each $`u_k` has a limit $`q_k \in M` at the pole $`\infty`, and its expression
$`w_k(y) = u_k(y^{-1})` in the chart at $`\infty`, filled with $`q_k` at $`0`, is $`C^3` on the disc
$`\|y\| < \rho`. For every open set $`\Omega` of that disc there are a subsequence $`\varphi` and a
finite set $`Z \subseteq \Omega` with $`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})` such
that, along $`\varphi`, every disc about a point of $`Z` eventually carries area of $`w_k` at least
$`\delta`, the area densities of the $`w_k` are uniformly bounded on every compact subset of
$`\Omega \setminus Z`, and the $`w_k` converge on $`\Omega \setminus Z` to a continuous map $`v`,
locally uniformly after applying {lean}`e` and pointwise in {lean}`M`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_update_inv
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c : ℝ}
    (hc : 0 < c) (hJc : ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      hω.symplecticFormAt x v (J₀.almostComplexStructureAt x v))
    {C : Set ℝ} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) :
    ∃ ρ > 0, ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' ball 0 ρ →
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ (R k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R k) (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) →
      (∀ k, ∫ z, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ) ≤ A) →
      ∃ (q : ℕ → M) (w : ℕ → ℝ × ℝ → M),
        (∀ k, Tendsto (u k) (cocompact (ℝ × ℝ)) (𝓝 (q k))) ∧
        (∀ k, w k = update (fun y ↦ u k (realChart (fun ζ ↦ ζ⁻¹) y)) 0 (q k)) ∧
        (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (w k) (equivRealProdCLM.symm ⁻¹' ball 0 ρ)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
          Z.card * δ ≤ A + 2 * ∑ q, B q ∧
          (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω,
            (SmoothBundleForm.eval₂ ω (w (φ n) y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ)) ∧
          (∀ L', IsCompact L' → L' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L',
            (SmoothBundleForm.eval₂ ω (w (φ n) y)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineReal)
              (mfderiv 𝓘(ℝ, ℝ × ℝ) I (w (φ n)) y stdComplexLineImag) : ℝ) ≤ A') ∧
          ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
            TendstoLocallyUniformlyOn (fun n ↦ e ∘ w (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
            ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ w (φ n) z) atTop (𝓝 (v z)) := by
  obtain ⟨T, hT, hstd⟩ :=
    hω.exists_pos_forall_isComplexLinearMap_and_setIntegral_le_cappedComparison h₀ hJ hH hHs hB hC
      hC₀
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_update_inv J₀
      (fun x ↦ (h₀.compatibleAt x).tames) he he_inj hc hJc T
  refine ⟨T⁻¹, inv_pos.2 hT, δ, hδ, fun Ω R u A hΩ hΩρ hRC hu hfl hA harea ↦ ?_⟩
  have h (k : ℕ) := hstd (hRC k) (hu k) (hfl k) (hA k) (harea k)
  exact hconv hΩ hΩρ (fun k ↦ (hu k).contMDiffOn) (fun k ↦ (h k).1) (fun k ↦ (hA k).integrableOn)
    (fun k ↦ (h k).2)

end Closed

end TauCeti.SmoothTwoForm.IsNondegenerate

namespace TauCeti.SmoothTwoForm.Compatible

open Bundle Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {H : Puncture → ℝ → M → ℝ} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- *The structures of the capped comparison family are $`C^2` in every chart.* For end structures
$`J(q, t)` of period one in $`t` and jointly $`C^2` on $`\mathbb{R} \times M`, the structures
$`J_R(z, \cdot)` of the family, read in the real coordinates
$`(R, z) \in \mathbb{R} \times (\mathbb{R} \times \mathbb{R})` and in the chart of {lean}`M` at
{lean}`α`, are $`C^2` on the whole parameter space times the chart target. -/
theorem contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex (h₀ : σ.Compatible J₀)
    (J : Puncture → ℝ → SmoothAlmostComplexStructure I M) (hJ : ∀ q t, σ.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2))) (α : M) :
    ContDiffOn ℝ 2 (almostComplexInChartAt I α fun q : ℝ × (ℝ × ℝ) ↦
      (h₀.cappedComparisonAlmostComplex J hJ q.1
        (equivRealProdCLM.symm q.2)).almostComplexStructureAt)
      (univ ×ˢ (extChartAt I α).target) :=
  contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
    (J := fun q : ℝ × (ℝ × ℝ) ↦
      h₀.cappedComparisonAlmostComplex J hJ q.1 (equivRealProdCLM.symm q.2))
    (fun _ _ _ ↦ (h₀.contMDiff_cappedComparisonAlmostComplex J hJ hJp hJs
      (contDiff_fst.contMDiff.comp contMDiff_fst)
      ((equivRealProdCLM.symm.contDiff.comp contDiff_snd).contMDiff.comp contMDiff_fst)
      contMDiff_snd).contMDiffAt) α

/-- *Solutions of the capped comparison family in a closed manifold converge off finitely many
bubbling points, for the structures of the family.* Let {lean}`σ` be a two-form on a closed manifold
{lean}`M` compatible with a smooth almost complex structure {lean}`J₀`, and let the end structures
$`J(q, t)` be tamed by {lean}`σ`, of period one in $`t` and jointly $`C^2` on
$`\mathbb{R} \times M`. Take the structures
{name}`TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex` of the comparison family, and
otherwise the hypotheses of
{name}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`, for a compact window
$`C \subseteq [0, \infty)` of parameters and a compact window {lean}`D` of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}`: the structures of the family, read in the charts
of {lean}`M`, are $`C^2` jointly in the parameter, the domain point and the chart coordinate, over
the whole plane including the poles $`0` and $`1`, so only the uniform tameness with respect to
{lean}`e` and the bound on the Hamiltonian vector fields remain as hypotheses. Then there is a
threshold $`\delta > 0` such that every sequence of solutions for parameters in {lean}`C` with
symplectic area at most $`A` has a subsequence whose parameters converge in {lean}`C` and which
converges on an open $`\Omega \subseteq D` off a finite set $`Z` of bubbling points, with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison
    (h₀ : σ.Compatible J₀) (J : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ q t, σ.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {C : Set ℝ} {D : Set (ℝ × ℝ)} (hC : IsCompact C) (hC₀ : C ⊆ Ici 0) (hD : IsCompact D)
    {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ R ∈ C, ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤
      σ.eval₂ x v (h₀.cappedComparisonAlmostComplex J hJ R (equivRealProdCLM.symm z) x v))
    (hLs : ∀ R ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ R ∈ C, ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (σ.hamiltonianVectorField
      (fun y ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, R k ∈ C) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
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
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y) ∧
        (∀ L', IsCompact L' → L' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L', σ.floerEnergyDensity
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H (R (φ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  have hω := h₀.isNondegenerate
  exact
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison
    h₀ hJ hH hHs hB isOpen_univ
    (contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex h₀ J hJ hJp hJs)
    he he_inj hC hC₀ hD (subset_univ _) hc
    (fun R hR z hz x v ↦ by
      simpa only [IsNondegenerate.symplecticFormAt_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hJc R hR z hz x v)
    hLs hLt

end TauCeti.SmoothTwoForm.Compatible
