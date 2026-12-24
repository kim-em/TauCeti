/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Global
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of pairs of pants with core perturbations in a closed manifold

Transversality for the pair-of-pants product perturbs the canonical datum
{forward_lean}`K = TauCeti.Floer.pairOfPantsPerturbation H` on $`S = \mathbb{C} \setminus \{0, 1\}`
by Hamiltonian one-forms $`\delta_p = \delta_{s,p} ds + \delta_{t,p} dt`, depending on a parameter
$`p` of a finite-dimensional space $`P`, supported in a compact set $`D` of the interior of the
core, where $`K` vanishes. The universal moduli space of the transversality argument consists of the
pairs $`(p, u)` with $`u` a solution of $`(du - X_{K + \delta_p})^{0,1} = 0`. This file proves the
interior part of Gromov–Floer compactness for these solutions in a closed manifold $`M`, uniformly
over a compact window $`A` of parameters, with no condition on where the solutions take their
values. The theorems of
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore` assume instead that
the images stay in a compact subset of one symplectic chart.

The compactness theorem over a compact parameter window in a closed manifold,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset)}`IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset`
in the namespace {name}`TauCeti.SmoothTwoForm`
({module}`TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`), applies once its hypotheses are
checked for the family.

* *The data in the charts of $`M`.* The components of $`K + \delta_p` are smooth jointly in the
  parameter, the domain point of $`S` and the target point
  ({name}`TauCeti.Floer.contMDiffAt_uncurry_pairOfPantsPerturbation_add`), so their Hamiltonian
  vector fields read in the chart at any point of $`M` are $`C^2` in $`(p, z, y)`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`).
* *The energy bound.* Since $`M` is compact, the whole of $`M` is a compact target window for the
  core, so there is a constant $`c \ge 0` such that, uniformly in $`p \in A`, the Floer energy over
  $`S` exceeds the topological energy $`\int_S u^*\omega + \sum_q \pm\int_0^1 H_q(t, x_q(t))\, dt`
  by at most $`B_0 + B_1 + B_{\infty} + c`
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_abs_integral_floerEnergyDensity_pairOfPantsPerturbation_add_sub_le)}`IsNondegenerate.exists_abs_integral_floerEnergyDensity_pairOfPantsPerturbation_add_sub_le`
  in the namespace {name}`TauCeti.SmoothTwoForm`). The energy density is integrable once the area
  density is
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_pairOfPantsPerturbation_add)}`IsNondegenerate.integrableOn_floerEnergyDensity_pairOfPantsPerturbation_add`),
  so only the area density is assumed integrable; both facts are combined in
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add)}`IsNondegenerate.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add`.
* *The Hamiltonian vector fields.* On a compact window of parameters and of $`S`, the pushforwards
  through a $`C^1` map $`e : M \to F` of the Hamiltonian vector fields of the components of
  $`K + \delta_p` are bounded, uniformly in the target point, since the components are $`C^1` in
  $`(p, z, x)` there and $`M` is compact
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact)}`IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact`
  in the namespace {name}`TauCeti.SmoothTwoForm`).

As in {module}`TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`, sizes in $`M` are measured
through an injective differentiable map $`e : M \to F` into a normed space, such as the Whitney
embedding of a closed manifold, with the structures uniformly tame with respect to $`e` and the
pushforwards through $`e` of the Hamiltonian vector fields bounded.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPantsPerturbation_add)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPantsPerturbation_add`:
  for any family $`J_p(z, x)` of tame structures which is $`C^2` read in the charts of $`M` near the
  parameter and domain windows, there are a constant $`c \ge 0` and a threshold $`\delta > 0` such
  that every sequence of solutions for parameters $`p_k` in a compact window $`A`, with topological
  energy at most $`E`, has a subsequence whose parameters converge to some $`p_0 \in A` and which
  converges on an open $`\Omega \subseteq D'` off a finite set $`Z` of bubbling points, with
  $`\#Z \cdot \delta \le E + B_0 + B_1 + B_{\infty} + c`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le)}`exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le`:
  the bounds on the pushforwards of the Hamiltonian vector fields that the first theorem takes hold
  for every $`C^1` map $`e`, $`C^1` Hamiltonians $`H_q` and $`C^1` family $`\delta`, over any
  compact set of pairs $`(p, z)` with $`z \in S`, not only over products of windows.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le_and_le)}`exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le_and_le`:
  one such bound for both components of $`K + \delta_p` over a product window $`A \times D'`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_pairOfPantsPerturbation_add_global)}`exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_pairOfPantsPerturbation_add_global`:
  the same on the whole pair of pants, when the structures are cylindrical on the ends,
  $`J_p = J_q(t)` beyond some height for every $`p \in A`: a subsequence converges on all of $`S`
  off a finite set $`Z \subseteq S` with $`\#Z \cdot \delta \le E + B_0 + B_1 + B_{\infty} + c`. A
  core perturbation leaves the ends untouched, so beyond the height $`2` of every end the perturbed
  data are the cylindrical data $`H_q(t) dt`
  ({name}`TauCeti.Floer.pairOfPantsPerturbation_add_eq_smul_endAngularForm`), independent of $`p`.
  This is the situation of the whole-domain compactness theorem for families cylindrical on the
  ends,
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical`,
  applied to the perturbed data written as the one-form $`K + \delta_{s,p} ds + \delta_{t,p} dt` on
  $`\mathbb{C}`.

For smooth solutions the limit is a $`C^1` solution for the limit parameter, in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Regularity`,
and the bubbles at the points of $`Z` are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Bubble`.
Breaking along the three ends is not treated here.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (Hamiltonian perturbations of the
  inhomogeneous equation and their energy).
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the energy estimate for the pair-of-pants product.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- *The Hamiltonian vector fields of the core-perturbed datum are bounded on compact sets.* Let
{lean}`M` be compact, let $`H_q` be period-one $`C^1` Hamiltonians, and let $`\delta_p(z, x)` be
$`C^1` jointly in the parameter $`p`, the real coordinates $`z` of
$`S = \mathbb{C} \setminus \{0, 1\}` and the target point $`x`. Over a compact set {lean}`D` of
pairs $`(p, z)` with $`z \in S`, which need not be a product of a parameter window and a part of
$`S`, the pushforwards through a $`C^1` map $`e : M \to F` of the Hamiltonian vector fields of a
component $`K(z)(w) + \delta_p(z)` of the pair-of-pants perturbation plus $`\delta_p` are bounded,
uniformly in the target point. Over products {forward_lean}`A ×ˢ D'` of windows these are the bounds
that
{forward}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPantsPerturbation_add`
takes, and over the compact subsets of an open set of data those that the bubble theorems take. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {δ : P → ℝ × ℝ → M → ℝ} (hδ : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (P × (ℝ × ℝ)) × M ↦ δ q.1.1 q.1.2 q.2))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {D : Set (P × (ℝ × ℝ))} (hD : IsCompact D)
    (hDS : ∀ q ∈ D, q.2 ∈ thricePuncturedSphereReal) (w : ℂ) :
    ∃ L, ∀ q ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm q.2) y w + δ q.1 q.2 y) x)‖ ≤ L :=
  hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_le_of_isCompact hD he
    (f := fun q y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm q.2) y w + δ q.1 q.2 y)
    fun q hq x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation_add hH hHs hδ (hDS q hq) x w

/-- Over a compact window $`A \times D'` of parameters and points of $`S`, the pushforwards through
{lean}`e` of the Hamiltonian vector fields of both components of the core-perturbed datum are
bounded by one constant, uniformly in the target point. -/
theorem exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le_and_le
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {A : Set P} {D' : Set (ℝ × ℝ)} (hA : IsCompact A)
    (hD' : IsCompact D') (hD'S : D' ⊆ thricePuncturedSphereReal) :
    ∃ L, ∀ p ∈ A, ∀ z ∈ D', ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1 + δs p z y) x)‖ ≤ L ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I + δt p z y)
          x)‖ ≤ L := by
  have hAS : ∀ r ∈ A ×ˢ D', r.2 ∈ thricePuncturedSphereReal := fun r hr ↦ hD'S hr.2
  obtain ⟨Ls, hLs⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le hH hHs
      hδs he (hA.prod hD') hAS 1
  obtain ⟨Lt, hLt⟩ :=
    hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le hH hHs
      hδt he (hA.prod hD') hAS Complex.I
  exact ⟨max Ls Lt, fun p hp z hz x ↦ ⟨(hLs (p, z) ⟨hp, hz⟩ x).trans (le_max_left _ _),
    (hLt (p, z) ⟨hp, hz⟩ x).trans (le_max_right _ _)⟩⟩

omit [CompactSpace M] in
/-- Each component $`K(z)(w) + \delta_p(z)` of the core-perturbed datum is $`C^{n+1}` jointly in the
parameter, the domain point of $`S` and the target point when the Hamiltonians and {lean}`δ` are, so
its Hamiltonian vector field read in the chart at {lean}`α` is $`C^n` on
$`(W \cap P \times S) \times (\text{chart target})`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add {n : ℕ∞}
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n + 1) (uncurry (H q)))
    {δ : P → ℝ × ℝ → M → ℝ} (hδ : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (n + 1)
      (fun q : (P × (ℝ × ℝ)) × M ↦ δ q.1.1 q.1.2 q.2))
    (W : Set (P × (ℝ × ℝ))) (w : ℂ) (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α (uncurry fun p z x ↦
        pairOfPantsPerturbation H (equivRealProdCLM.symm z) x w + δ p z x))
      ((W ∩ univ ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target) :=
  (hω.contDiffOn_hamiltonianVectorFieldInChartAt (U := univ ×ˢ thricePuncturedSphereReal)
    (fun _ hr x ↦ contMDiffAt_uncurry_pairOfPantsPerturbation_add hH hHs hδ hr.2 x w) α).mono
    (prod_mono inter_subset_right subset_rfl)

variable [I.Boundaryless] [FiniteDimensional ℝ P] {B : Puncture → ℝ}

/-- *Floer pairs of pants with core perturbations in a closed manifold converge off finitely many
bubbling points, uniformly over a compact window of parameters.* Let {lean}`ω` be a nondegenerate
two-form on a closed manifold {lean}`M`, let $`K` be the pair-of-pants perturbation of period-one
$`C^3` Hamiltonians $`H_q` with $`|H_q| \le B_q`, and let
$`\delta_p = \delta_{s,p} ds + \delta_{t,p} dt` be a jointly $`C^3` family of perturbations, for
parameters $`p` of a finite-dimensional space {lean}`P`, supported for $`p` in a compact window
{lean}`A` in a common compact set {lean}`D` of the core: {lean}`D` lies in an open set {lean}`U` on
which the signed longitudinal coordinate of every end is at most $`1`. Let $`J_p(z, x)` be
structures on the tangent spaces of {lean}`M`, tamed by {lean}`ω` for $`p \in A` and
$`z \in S = \mathbb{C} \setminus \{0, 1\}` (in real coordinates), which read in the chart at every
point of {lean}`M` are $`C^2` jointly in $`(p, z, y)` on $`W \times (\text{chart target})`, for an
open {lean}`W` containing $`A \times D'` with $`D' \subseteq S` compact. Let $`e : M \to F` be
injective and differentiable, with the structures uniformly tame with respect to {lean}`e` over
$`A \times D'`, $`\kappa \|d e\, v\|^2 \le \omega(v, J_p(z) v)` with $`\kappa > 0`, and the
pushforwards through {lean}`e` of the Hamiltonian vector fields of the two components of
$`K + \delta_p` at most {lean}`L` there. There are a constant $`c \ge 0` and a threshold
$`\delta > 0` with the following property. Let $`u_k` be $`C^3` maps from $`S` to {lean}`M` solving
$`(du - X_{K + \delta_{p_k}})^{0,1} = 0` for the structures $`J_{p_k}(z, u)`, with $`p_k \in A`,
whose end loops $`u_k(\varphi_q(\pm R + i t))` converge pointwise to loops $`x_k q` as
$`R \to \infty`, whose symplectic area densities are integrable over $`S`, and whose topological
energy $`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_k(q)(t))\, dt` is at most {lean}`E`, and
let $`\Omega \subseteq D'` be open. Then there are a subsequence $`\varphi`, a limit $`p_0 \in A` of
the parameters $`p_{\varphi n}` and a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le E + B_0 + B_1 + B_{\infty} + c` such that, along $`\varphi`, every disc about
a point of $`Z` eventually carries energy at least $`\delta`, the energy densities are uniformly
bounded on every compact subset of $`\Omega \setminus Z`, and the solutions converge on
$`\Omega \setminus Z` to a continuous map $`v`, locally uniformly after applying {lean}`e` and
pointwise in {lean}`M`. -/
theorem
  exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {D' : Set (ℝ × ℝ)} (hW : IsOpen W) (hD' : IsCompact D')
    (hD'S : D' ⊆ thricePuncturedSphereReal) (hAD'W : A ×ˢ D' ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {κ L : ℝ} (hκ : 0 < κ)
    (hJc : ∀ p ∈ A, ∀ z ∈ D', ∀ x v,
      κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hLs : ∀ p ∈ A, ∀ z ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1 + δs p z y) x)‖ ≤ L)
    (hLt : ∀ p ∈ A, ∀ z ∈ D', ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I + δt p z y) x)‖ ≤
        L) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, IsOpen Ω → Ω ⊆ D' → (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧ Z.card * δ ≤ E + ((∑ q, B q) + c) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt (p (φ n)) z x) (u (φ n)) y) ∧
        (∀ L', IsCompact L' → L' ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ L', ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt (p (φ n)) z x) (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  set S := thricePuncturedSphereReal
  -- Since `M` is compact, the whole of `M` is a compact target window for the core.
  obtain ⟨c, hc, hbound⟩ :=
    hω.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (hδs.of_le (by norm_num))
      (hδt.of_le (by norm_num)) hA hD isCompact_univ hU hDU hcore hs ht
  have hWS : IsOpen (W ∩ univ ×ˢ S) := hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset
      (Ks := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p z x)
      (Kt := fun p z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p z x)
      he he_inj hWS hA hD' (subset_inter hAD'W (prod_mono (subset_univ _) hD'S))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 2)
        hH hHs hδs W 1)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 2)
        hH hHs hδt W Complex.I)
      (fun p hp z hz ↦ hJt p hp z (hD'S hz)) hκ hJc hLs hLt
  refine ⟨c, hc, δ, hδ, fun Ω p u x E hΩ hΩD hpA hu hfl hx harea htop ↦ ?_⟩
  have hΩS : Ω ⊆ S := hΩD.trans hD'S
  -- The energy density is integrable, and the energy over `Ω` is at most `E + B₀ + B₁ + B_∞ + c`.
  have hE (k : ℕ) := hbound (p k) (hpA k) (u k) ((hu k).of_le (by norm_num))
    (fun _ _ ↦ mem_univ _) (x k) (hx k) (harea k) (fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpA k) z hz _) (hfl k)
  exact hconv hΩ hΩD hpA (fun k ↦ (hu k).mono hΩS) (fun k z hz ↦ hfl k z (hΩS hz))
    (fun k ↦ (hE k).1.mono_set hΩS) fun k ↦ ((hE k).2 Ω hΩS).trans (by linarith [htop k])

/-- *Floer pairs of pants with core perturbations in a closed manifold converge off finitely many
bubbling points on the whole domain.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold
{lean}`M`, let $`K` be the pair-of-pants perturbation of period-one $`C^3` Hamiltonians $`H_q` with
$`|H_q| \le B_q`, and let $`\delta_p = \delta_{s,p} ds + \delta_{t,p} dt` be a jointly $`C^3` family
of perturbations, for parameters $`p` of a finite-dimensional space {lean}`P`, supported for $`p` in
a compact window {lean}`A` in a common compact set {lean}`D` of the core: {lean}`D` lies in an open
set {lean}`U` on which the signed longitudinal coordinate of every end is at most $`1`. Let
$`J_p(z, x)` be structures on the tangent spaces of {lean}`M`, tamed by {lean}`ω` for $`p \in A` and
$`z \in S = \mathbb{C} \setminus \{0, 1\}` (in real coordinates), which read in the chart at every
point of {lean}`M` are $`C^2` jointly in $`(p, z, y)` on $`W \times (\text{chart target})` for an
open $`W \supseteq A \times S`, and which beyond {lean}`T₀` are structures $`J_q(t, x)` independent
of $`p` in the end coordinates of each end $`q`. Let $`e : M \to F` be an injective $`C^1` map into
a normed space, such as the Whitney embedding, and over every compact $`D' \subseteq S` let the
structures $`J_p`, $`p \in A`, be uniformly tame with respect to {lean}`e`. There are a constant
$`c \ge 0` and a threshold $`\delta > 0` with the following property. Let $`u_k` be $`C^3` maps from
$`S` to {lean}`M` solving $`(du - X_{K + \delta_{p_k}})^{0,1} = 0` for the structures
$`J_{p_k}(z, u)`, with $`p_k \in A`, whose end loops $`u_k(\varphi_q(\pm R + i t))` converge
pointwise to loops $`x_k q` as $`R \to \infty`, whose symplectic area densities are integrable over
$`S`, and whose topological energy $`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_k(q)(t))\, dt`
is at most {lean}`E`. Then there are a subsequence $`\varphi`, a limit $`p_0 \in A` of the
parameters $`p_{\varphi n}`, a finite set $`Z \subseteq S` with
$`\#Z \cdot \delta \le E + B_0 + B_1 + B_{\infty} + c` and a map $`v : S \setminus Z \to M`,
continuous, such that along $`\varphi` every disc about a point of $`Z` eventually carries energy at
least $`\delta`, the energy densities are eventually bounded near every point of $`S \setminus Z`,
and the solutions converge to $`v` on $`S \setminus Z`, locally uniformly after applying {lean}`e`
and pointwise in {lean}`M`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_off_finset_pairOfPantsPerturbation_add_global
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q) {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 3
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ A, ∀ z ∈ D',
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (endChart q (q.endSign * s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃E : ℝ⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E + ((∑ q, B q) + c) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z, ∃ N ∈ 𝓝 y, ∃ A', ∀ᶠ n in atTop, ∀ w ∈ N,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) w ≤ A') ∧
        ContinuousOn v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  set S := thricePuncturedSphereReal
  -- Since `M` is compact, the whole of `M` is a compact target window for the core.
  obtain ⟨c, hc, hbound⟩ :=
    hω.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (hδs.of_le (by norm_num))
      (hδt.of_le (by norm_num)) hA hD isCompact_univ hU hDU hcore hs ht
  have hWS : IsOpen (W ∩ univ ×ˢ S) := hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)
  have hAWS : A ×ˢ S ⊆ W ∩ univ ×ˢ S := subset_inter hAW (prod_mono (subset_univ _) subset_rfl)
  -- The perturbed data are the one-form `K + δ_{s,p} ds + δ_{t,p} dt` on `ℂ`, which beyond the
  -- height `2` of every end is `H_q(t) dt`.
  obtain ⟨K, hK1, hKI, hKH⟩ := exists_forall_eq_pairOfPantsPerturbation_add_of_forall_puncture
    (H := H) (fun z hz ↦ hcore z (hDU hz)) hs ht
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_comp_subseq_off_finset_of_cylindrical
      (K := K) (J := J) hWS hA hAWS (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ by
        simp only [uncurry_def, hK1]
        exact hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 2)
          hH hHs hδs W 1 α)
      (fun α ↦ by
        simp only [uncurry_def, hKI]
        exact hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 2)
          hH hHs hδt W Complex.I α) hJt hJc
      (fun D' hD' hD'S ↦ by
        simpa only [hK1, hKI] using
          exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le_and_le
            hω hH (fun q ↦ (hHs q).of_le (by norm_num)) (hδs.of_le (by norm_num))
            (hδt.of_le (by norm_num)) he hA hD' hD'S)
      (T₀ := max T₀ 2) (fun p hp q w x hw ↦ hKH p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs ↦ hJe p hp q s t x ((le_max_left _ _).trans hs)) he he_inj
  simp only [hK1, hKI] at hconv
  refine ⟨c, hc, δ, hδ, fun p u x E hpA hu hfl hx harea htop ↦ ?_⟩
  -- The energy density is integrable, and the energy over `S` is at most
  -- `E + B₀ + B₁ + B_∞ + c`.
  have hE (k : ℕ) := hbound (p k) (hpA k) (u k) ((hu k).of_le (by norm_num))
    (fun _ _ ↦ mem_univ _) (x k) (hx k) (harea k) (fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpA k) z hz _) (hfl k)
  exact hconv (p := p) (E := E + ((∑ q, B q) + c)) hpA hu hfl (fun k ↦ (hE k).1)
    fun k ↦ ((hE k).2 S subset_rfl).trans (by linarith [htop k])

end TauCeti.SmoothTwoForm.IsNondegenerate
