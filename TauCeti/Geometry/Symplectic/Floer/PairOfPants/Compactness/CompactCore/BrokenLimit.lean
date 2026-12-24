/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Closed
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairs of pants with core perturbations converge to a broken configuration

The pair-of-pants product counts the rigid solutions $`u` on $`S = \mathbb{C} \setminus \{0, 1\}` of
the Floer equation $`(du - X_{K + \delta_p})^{0,1} = 0`, where
{forward_lean}`K = TauCeti.Floer.pairOfPantsPerturbation H` is the pair-of-pants perturbation of the
end Hamiltonians $`H_q` and $`\delta_p = \delta_{s,p} ds + \delta_{t,p} dt` is a core perturbation,
depending on a parameter $`p` of a finite-dimensional space $`P` and supported in a compact set $`D`
of the core, which the transversality argument chooses generically. This file proves Gromov–Floer
compactness up to bubble trees for these solutions, with fixed asymptotic orbits at the three ends:
a sequence $`u_k` of such solutions for parameters $`p_k` in a compact window $`A`, all asymptotic
to the same orbit $`x_q` of $`H_q` at each end $`q` and of topological energy at most $`E`, has a
subsequence which converges to a broken configuration. In the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate` this is
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add)}`exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add`.

* *The limit on $`S`.* The parameters converge to some $`p_0 \in A`, and the solutions converge off
  a finite set $`Z \subseteq S` of bubbling points, at each of which energy at least $`\delta`
  concentrates, to a $`C^1` solution $`v` of the Floer equation of $`K + \delta_{p_0}` and
  $`J_{p_0}` on $`S \setminus Z`.
* *The chains of levels.* Along each end $`q`, read in its positive end chart $`\varphi'_q`, a chain
  of Floer cylinders $`w i` of the end data $`H'_q(t) dt` and $`J_q(t)` breaks off at heights
  escaping along the end and drifting apart, each level carrying energy at least $`\delta'_q`; the
  levels run between orbits $`\gamma 0, \ldots, \gamma m` of $`H'_q`. No level is missed: far out
  along the end and away from all the heights, every window of length $`\mathcal{l}_q` eventually
  carries energy less than $`\delta'_q`.
* *The matching.* The chain along $`q` starts at the end orbit of $`v` at $`q`, and ends at the
  orbit $`t \mapsto x_q(\pm t)` of $`H'_q`, the common asymptotic orbit of the solutions read in
  $`\varphi'_q`.

This is the theorem on families of data cylindrical on the ends,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical)}`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical`
in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit`, for the data
$`K + \delta_p`. Its hypotheses on the data hold for them:

* beyond the height $`2` of every end, $`K + \delta_p` is the cylindrical datum $`H_q(t) dt`,
  whatever the parameter ({name}`TauCeti.Floer.pairOfPantsPerturbation_add_eq_smul_endAngularForm`);
* the components of $`K + \delta_p` are $`C^4` jointly in the parameter, the point of $`S` and the
  target point, so their Hamiltonian vector fields are $`C^3` in the charts of $`M` and, $`M` being
  compact, bounded over every compact window of parameters and points of $`S` (in the namespace
  {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add)}`contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add`
  and
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le)}`exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le`).

The bound on the energies over $`S`, and their integrability, which that theorem takes, is the
energy identity with core perturbations (in the namespace {name}`TauCeti.SmoothTwoForm`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add)}`IsNondegenerate.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add`):
a topological energy at most $`E` bounds the energy by $`E + B_0 + B_1 + B_{\infty} + c`, for bounds
$`|H_q| \le B_q` and a constant $`c \ge 0` controlling the curvature of the core perturbations. The
convergence of the solutions along each end to the orbit $`x_q`, pointwise in the end coordinates,
gives at $`t = 0` the convergence in the positive end chart which the chains of levels take.

The bubble trees at the points of $`Z` and at the bubbling points of the levels
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Bubble`)
are not joined to this configuration here, and the energy carried by the necks, between $`v` and the
first levels as well as between consecutive levels, is not accounted for.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add)}`exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate`): pairs of pants with core perturbations, of
  bounded topological energy and with fixed asymptotic orbits, converge to a broken configuration.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 8.1
  (Hamiltonian perturbations of the inhomogeneous equation).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {B : Puncture → ℝ}

/-- *Pairs of pants with core perturbations converge to a broken configuration.* Let {lean}`ω` be a
nondegenerate two-form on a closed smooth manifold {lean}`M`, let $`K` be the pair-of-pants
perturbation of period-one $`C^4` Hamiltonians $`H_q` with $`|H_q| \le B_q`, every one-periodic
orbit of $`H_q` and of the Hamiltonian $`H'_q` of the positive end
({name}`TauCeti.Floer.positiveEndHamiltonian`) being nondegenerate, and let
$`\delta_p = \delta_{s,p} ds + \delta_{t,p} dt` be a jointly $`C^4` family of perturbations, for
parameters $`p` of a finite-dimensional space {lean}`P`, supported for $`p` in a compact window
{lean}`A` in a common compact set {lean}`D` of the core: {lean}`D` lies in an open set {lean}`U` on
which the signed longitudinal coordinate of every end is at most $`1`. Let $`J_p(z, x)` be
structures on the tangent spaces of {lean}`M`, tamed by {lean}`ω` for $`p \in A` and
$`z \in S = \mathbb{C} \setminus \{0, 1\}`, which read in the chart at every point of {lean}`M` are
$`C^3` jointly in $`(p, z, y)` on $`W \times (\text{chart target})` for an open
$`W \supseteq A \times S`, which over every compact part of $`S` are uniformly tame with respect to
{lean}`e` for $`p \in A`, and which beyond the height {lean}`T₀` are structures $`J_q(t)`
independent of $`p` in the positive end chart $`\varphi'_q` of each end $`q`. Let $`e : M \to F` be
an injective $`C^1` map with injective differential into a finite-dimensional normed space, such as
the Whitney embedding. Then there are constants $`c \ge 0` and $`\delta > 0`, and $`\delta'_q > 0`,
$`\mathcal{l}_q > 0` and $`\kappa_q > 0` for the ends, with the following property.

Let $`u_k` be smooth solutions on $`S` of $`(du - X_{K + \delta_{p_k}})^{0,1} = 0` for
$`J_{p_k}(z, u)`, with $`p_k \in A`, whose end loops $`u_k(\varphi_q(\pm R + i t))` converge
pointwise to a one-periodic orbit $`x_q` of $`H_q` as $`R \to \infty`, the same for every $`k`,
whose symplectic area densities are integrable over $`S`, and whose topological energy
$`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_q(t)) \, dt` is at most {lean}`E`. Then along a
subsequence $`\varphi`:

* the parameters converge to some $`p_0 \in A`, and the solutions converge, locally uniformly after
  applying {lean}`e` and pointwise in {lean}`M`, to a $`C^1` solution $`v` of the Floer equation of
  $`K + \delta_{p_0}` and $`J_{p_0}` on $`S \setminus Z`, of integrable energy density, for a finite
  set $`Z \subseteq S` with $`\#Z \cdot \delta \le E + B_0 + B_1 + B_{\infty} + c`, every disc about
  a point of $`Z` eventually carrying energy at least $`\delta`;
* along every end $`q` there are heights $`\sigma i n`, $`i < m`, above {lean}`max T₀ 2 + 1`,
  escaping along the end and drifting apart, at which the energy of
  $`u_{\varphi n} \circ \varphi'_q` concentrates: every window
  $`(\sigma i n, \sigma i n + \mathcal{l}_q)` carries energy at least $`\delta'_q` for the datum
  $`H'_q(t) dt`, and far out along the end every window of length $`\mathcal{l}_q` away from all
  heights carries less;
* there are levels $`w i`, Floer cylinders of $`H'_q(t) dt` and $`J_q(t)` of energy at most
  $`E + B_0 + B_1 + B_{\infty} + c` off finite sets $`Z i` with
  $`\#(Z i) \cdot \kappa_q \le E + B_0 + B_1 + B_{\infty} + c`, to which the ends translated by the
  heights converge locally uniformly after applying {lean}`e`;
* the levels run between orbits $`\gamma 0, \ldots, \gamma m` of $`H'_q`, the chain ends at the
  orbit $`\gamma m = (t \mapsto x_q(\pm t))` of the solutions read in $`\varphi'_q`, and it starts
  at the end orbit of the limit: the loops $`t \mapsto v(\varphi'_q(s, t))` converge to $`\gamma 0`
  as $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying {lean}`e`.

On the output end the orbits of $`H'_{\infty} = -H_{\infty}(-t)` are those of $`H_{\infty}` run
backwards
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit")}`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).
-/
theorem
    exists_pos_forall_exists_strictMono_levels_and_tendsto_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hB : ∀ q t x, |H q t x| ≤ B q)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {δs δt : P → ℝ × ℝ → M → ℝ}
    (hδs : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δs q.1.1 q.1.2 q.2))
    (hδt : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 4
      (fun q : (P × (ℝ × ℝ)) × M ↦ δt q.1.1 q.1.2 q.2))
    {A : Set P} {D U : Set (ℝ × ℝ)} (hA : IsCompact A) (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) (hcore : ∀ z ∈ U, ∀ q : Puncture, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ p ∈ A, ∀ z ∉ D, δs p z = 0) (ht : ∀ p ∈ A, ∀ z ∉ D, δt p z = 0)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hAW : A ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D', IsCompact D' → D' ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ A, ∀ z ∈ D',
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃E : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ A) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p k) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p k) z x) (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ E) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ A, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ E + ((∑ q, B q) + c) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs (p (φ n)) z x)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
              δt (p (φ n)) z x) (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
              (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
                δt p₀ z x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs p₀ z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I + δt p₀ z x)
          v) (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ q, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ x q (q.endSign * t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ q ≤ E + ((∑ q, B q) + c) ∧
              ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (w i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ s t, w i (s, t + 1) = w i (s, t)) ∧
              TendstoLocallyUniformlyOn
                (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ w i)
                atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i} ∧
              (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Zq i},
                IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq q y.2 (w i y))
                  (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
                    (w i) y).toLinearMap) ∧
              IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i)) (univ ×ˢ Ico 0 1) ∧
              ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i) y ≤ E + ((∑ q, B q) + c) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  set S := thricePuncturedSphereReal
  -- The perturbed data as one-forms on `ℂ`, whose `ds` and `dt` components are those of
  -- `K + δ_p`, and which beyond the height `2` of every end are `H_q(t) dt` for `p ∈ A`. The
  -- theorems for one-forms are stated with the one-form applied to `1` and `i`, which `hK1` and
  -- `hKI` rewrite back to the components of `K + δ_p` throughout.
  obtain ⟨K, hK1, hKI, hKH⟩ := exists_forall_eq_pairOfPantsPerturbation_add_of_forall_puncture
    (H := H) (fun z hz ↦ hcore z (hDU hz)) hs ht
  -- The broken limit of the family of data `K + δ_p`, cylindrical beyond `max T₀ 2`, whose
  -- data are smooth on the open set `W ∩ P × S ⊇ A × S`, where `K + δ_p` is `C⁴`.
  obtain ⟨δ, hδ, δ', ℓ, κ, hpos, hlim⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical
      (K := K) (J := J) (T₀ := max T₀ 2) (Jq := Jq)
      (hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)) hA
      (subset_inter hAW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      -- The lemma gives the order `(3 : ℕ∞)`, which `exact` identifies with `(3 : ℕ∞ω)`.
      (fun α ↦ by
        simp only [hK1]
        exact hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 3) hH
          hHs hδs W 1 α)
      (fun α ↦ by
        simp only [hKI]
        exact hω.contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation_add (n := 3) hH
          hHs hδt W Complex.I α) hJt hJc
      (fun D' hD' hD'S ↦ by
        simpa only [hK1, hKI] using
          exists_forall_norm_mvfderiv_hamiltonianVectorField_pairOfPantsPerturbation_add_le_and_le
            hω hH (fun q ↦ (hHs q).of_le (by norm_num)) (hδs.of_le (by norm_num))
            (hδt.of_le (by norm_num)) he hA hD' hD'S)
      (fun p hp q w x hw ↦ hKH p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs' ↦ hJe p hp q s t x ((le_max_left _ _).trans hs')) he he_inj hde hnd
      hnd'
  -- Since `M` is compact, the whole of `M` is a compact target window for the core, and the
  -- energy identity bounds the energies by the topological energy plus `B₀ + B₁ + B_∞ + c`.
  obtain ⟨c, hc, hbound⟩ :=
    hω.exists_integrableOn_and_setIntegral_le_pairOfPantsPerturbation_add hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (hδs.of_le (by norm_num))
      (hδt.of_le (by norm_num)) hA hD isCompact_univ hU hDU hcore hs ht
  refine ⟨c, hc, δ, hδ, δ', ℓ, κ, hpos, fun p u E x hpA hu hfl hx hux harea htop ↦ ?_⟩
  have hE (k : ℕ) := hbound (p k) (hpA k) (u k) ((hu k).of_le (by norm_num))
    (fun _ _ ↦ mem_univ _) x (hux k) (harea k) (fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpA k) z hz _) (hfl k)
  -- Read in the positive end chart, the common end orbit `x_q` is the orbit `t ↦ x_q(±t)` of
  -- `H'_q`, and at `t = 0` the end loops converge to it.
  have hx' (q : Puncture) : (fun t ↦ x q (q.endSign * t)) ∈
      periodicSolutions (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 :=
    mem_periodicSolutions_positiveEndHamiltonian_iff.2 (by
      simpa only [endSign_mul_endSign_mul] using hx q)
  have hux' (k : ℕ) (q : Puncture) : Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop
      (𝓝 (e (x q (q.endSign * 0)))) := by
    refine (he.continuous.tendsto _).comp ?_
    simpa only [mul_zero, positiveEndChart_mk, endChart_mk, ofReal_zero, zero_mul, add_zero]
      using hux k q 0
  have h := hlim (p := p) (u := u) (E := E + ((∑ q, B q) + c))
    (x := fun q t ↦ x q (q.endSign * t)) hpA hu
    (fun k z hz ↦ by simpa only [hK1, hKI] using hfl k z hz)
    (fun k ↦ by simpa only [hK1, hKI] using (hE k).1)
    (fun k ↦ by simpa only [hK1, hKI] using ((hE k).2 S subset_rfl).trans (by linarith [htop k]))
    hx' hux'
  -- The heights lie above `max (max T₀ 2) 2 + 1`, which is `max T₀ 2 + 1`.
  simpa only [hK1, hKI, max_assoc, max_self] using h

end TauCeti.SmoothTwoForm.IsNondegenerate
