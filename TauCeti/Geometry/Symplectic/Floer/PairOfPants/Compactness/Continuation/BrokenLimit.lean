/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Closed
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairs of pants with continuation necks converge to a broken configuration

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians, and the
homotopy that proves it counts the pairs of pants with continuation necks on their ends: the
solutions $`u` on $`S = \mathbb{C} \setminus \{0, 1\}` of the Floer equation of the perturbations
$`K_{L(p)}`, given by {name}`TauCeti.Floer.pairOfPantsContinuationPerturbation` of $`G`, $`H` and
$`L(p)`, with necks at the positions $`L(p)` from the inner Hamiltonians $`G_q` to the outer ones
$`H_q`, for parameters $`p` in a finite-dimensional space $`P`, and structures $`J_p`. This file
proves Gromov–Floer compactness up to bubble trees for these solutions over a compact window of
parameters, with fixed asymptotic orbits at the three ends: a sequence $`u_k` of such solutions for
parameters $`p_k` in a compact window $`C`, all asymptotic to the same orbit $`x_q` of $`H_q` at
each end $`q` and of topological energy at most $`A`, has a subsequence which converges to a broken
configuration. In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate` this is
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation)}`exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation`.

* *The limit on $`S`.* The parameters converge to some $`p_0 \in C`, and the solutions converge off
  a finite set $`Z \subseteq S` of bubbling points, at each of which energy at least $`\delta`
  concentrates, to a $`C^1` solution $`v` of the Floer equation of $`K_{L(p_0)}` and $`J_{p_0}` on
  $`S \setminus Z`.
* *The chains of levels.* Along each end $`q`, read in its positive end chart $`\varphi'_q`, a chain
  of Floer cylinders $`w(i)` of the end data $`H'_q(t) dt` and $`J_q(t)` of the outer Hamiltonian
  breaks off at heights escaping along the end and drifting apart: the window of length
  $`\mathcal{l}_q` starting at each height carries energy at least $`\delta'_q`, and far out along
  the end every window of length $`\mathcal{l}_q` away from all heights carries less. The levels run
  between orbits $`\gamma 0, \ldots, \gamma m` of $`H'_q`.
* *The matching.* The chain along $`q` starts at the end orbit of $`v` at $`q`, and ends at the
  orbit $`t \mapsto x_q(\pm t)` of $`H'_q`, the common asymptotic orbit of the solutions read in
  $`\varphi'_q`.

This is the theorem on families of data cylindrical on the ends,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical)}`exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical`
in {module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.BrokenLimit`, for the data
$`K_{L(p)}`. Its hypotheses on the data hold for them:

* over the compact window $`C` the neck positions are bounded, so beyond a fixed height $`T` of
  every end each $`K_{L(p)}` with $`p \in C` is the cylindrical datum $`H_q(t) dt` of the outer
  Hamiltonians
  ({name}`TauCeti.Floer.exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm`);
* for $`C^4` Hamiltonians and neck positions, the components of $`K_{L(p)}` are $`C^4` jointly in
  the parameter, the point of $`S` and the target point, so their Hamiltonian vector fields are
  $`C^3` in the charts of $`M` and, $`M` being compact, bounded over every compact window of
  parameters and points of $`S` (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation)}`contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation`
  and
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le)}`exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le`).

The bound on the energies over $`S`, and their integrability, which that theorem takes, is the
energy identity of the family (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Continuation")}`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation`
and
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Continuation")}`TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le`):
if $`|G_q|, |H_q| \le B_q` and $`|H_q - G_q| \le \Delta_q`, a topological energy at most $`A` bounds
the energy by $`A + \sum_q (B_q + \Delta_q)`, whatever the neck positions. The convergence of the
solutions along each end to the orbit $`x_q`, pointwise in the end coordinates, gives at $`t = 0`
the convergence in the positive end chart which the chains of levels take.

The bubble trees at the points of $`Z` and at the bubbling points of the levels
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.Bubble`)
are not joined to this configuration here, and neither is the energy carried by the necks between
$`v` and the first levels. The window $`C` is compact, so the neck positions stay bounded; the
breaking along the necks as the neck positions go to infinity is a different limit.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation)}`exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation`
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate`): pairs of pants with continuation necks, over a
  compact window of neck positions, of bounded topological energy and with fixed asymptotic orbits,
  converge to a broken configuration.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps and
  the compactness of its moduli spaces.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E X M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace X M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M} {G H : Puncture → ℝ → M → ℝ} {e : M → F}

/-- *Pairs of pants with continuation necks converge to a broken configuration.* Let {lean}`ω` be a
nondegenerate two-form on a closed smooth manifold {lean}`M`, let $`G_q` and $`H_q` be period-one
$`C^4` inner and outer Hamiltonians with $`|G_q|, |H_q| \le B_q` and $`|H_q - G_q| \le \Delta_q`,
every one-periodic orbit of $`H_q` and of the Hamiltonian $`H'_q` of the positive end
({name}`TauCeti.Floer.positiveEndHamiltonian`) being nondegenerate, and let the neck positions
$`L(p)` depend $`C^4` on a parameter $`p` of a finite-dimensional space {lean}`P`. Let $`J_p(z, x)`
be structures on the tangent spaces of {lean}`M`, tamed by {lean}`ω` for $`p` in a compact window
{lean}`C` and $`z \in S = \mathbb{C} \setminus \{0, 1\}`, which read in the chart at every point of
{lean}`M` are $`C^3` jointly in $`(p, z, y)` on $`W \times (\text{chart target})` for an open
$`W \supseteq C \times S`, which over every compact part of $`S` are uniformly tame with respect to
{lean}`e` for $`p \in C`, and which beyond the height {lean}`T₀` are structures $`J_q(t)`
independent of $`p` in the positive end chart $`\varphi'_q` of each end $`q`. Let $`e : M \to F` be
an injective $`C^1` map with injective differential into a finite-dimensional normed space, such as
the Whitney embedding. Then there are a height $`T \ge T_0` and constants $`\delta > 0`, and
$`\delta'_q > 0`, $`\mathcal{l}_q > 0` and $`\kappa_q > 0` for the ends, with the following
property.

Let $`u_k` be smooth solutions on $`S` of the Floer equation of $`K_{L(p_k)}` for $`J_{p_k}(z, u)`,
with $`p_k \in C`, whose end loops $`u_k(\varphi_q(\pm R + i t))` converge pointwise to a
one-periodic orbit $`x_q` of $`H_q` as $`R \to \infty`, the same for every $`k`, whose symplectic
area densities are integrable over $`S`, and whose topological energy
$`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_q(t))\, dt` is at most $`A`. Then along a
subsequence $`\varphi`:

* the parameters converge to some $`p_0 \in C`, and the solutions converge, locally uniformly after
  applying {lean}`e` and pointwise in {lean}`M`, to a $`C^1` solution $`v` of the Floer equation of
  $`K_{L(p_0)}` and $`J_{p_0}` on $`S \setminus Z`, of integrable energy density, for a finite set
  $`Z \subseteq S` with $`\#Z \cdot \delta \le A + \sum_q (B_q + \Delta_q)`, every disc about a
  point of $`Z` eventually carrying energy at least $`\delta`;
* along every end $`q` there are heights $`\sigma i n`, $`i < m`, above {forward_lean}`max T 2 + 1`,
  escaping along the end and drifting apart, at which the energy of
  $`u_{\varphi n} \circ \varphi'_q` concentrates: every window
  $`(\sigma i n, \sigma i n + \mathcal{l}_q)` carries energy at least $`\delta'_q` for the datum
  $`H'_q(t) dt`, and far out along the end every window of length $`\mathcal{l}_q` away from all
  heights carries less;
* there are levels $`w(i)`, Floer cylinders of $`H'_q(t) dt` and $`J_q(t)` of energy at most
  $`A + \sum_q (B_q + \Delta_q)` off finite sets $`Z(i)` with
  $`\#Z(i) \cdot \kappa_q \le A + \sum_q (B_q + \Delta_q)`, to which the ends translated by the
  heights converge locally uniformly after applying {lean}`e`;
* the levels run between orbits $`\gamma 0, \ldots, \gamma m` of $`H'_q`, the chain ends at the
  orbit $`\gamma m = (t \mapsto x_q(\pm t))` of the solutions read in $`\varphi'_q`, and it starts
  at the end orbit of the limit: the loops $`t \mapsto v(\varphi'_q(s, t))` converge to $`\gamma 0`
  as $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying {lean}`e`.

The statement records of the height $`T` only that $`T_0 \le T` and that the heights $`\sigma i n`
of the levels lie above {forward_lean}`max T 2 + 1`. The proof chooses $`T` so large, depending on
the window {lean}`C` through the neck positions, that the data are cylindrical beyond it; this
cylindricity is not part of the conclusion. -/
theorem exists_pos_forall_exists_strictMono_levels_and_tendsto_pantsContinuation
    (hω : ω.IsNondegenerate) (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q)
    (hnd : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (y 0))
    (hnd' : ∀ q, ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {L : P → Puncture → ℝ} (hL : ContDiff ℝ 4 L)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {W : Set (P × (ℝ × ℝ))} {C : Set P} (hW : IsOpen W) (hC : IsCompact C)
    (hCW : C ×ˢ thricePuncturedSphereReal ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ thricePuncturedSphereReal → ∃ κ > 0, ∀ p ∈ C, ∀ z ∈ D,
      ∀ x v, κ * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    {T₀ : ℝ} {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ p ∈ C, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hde : ∀ x, Injective (mvfderiv I e x)) :
    ∃ T, T₀ ≤ T ∧ ∃ δ > 0, ∃ δ' ℓ κ : Puncture → ℝ, (∀ q, 0 < δ' q ∧ 0 < ℓ q ∧ 0 < κ q) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄ ⦃x : Puncture → ℝ → M⦄, (∀ k, p k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p k)) (equivRealProdCLM.symm z)
              x Complex.I)
            (u k) z).toLinearMap) →
      (∀ q, x q ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p₀ ∈ C, Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) ∧
        ∃ (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), ↑Z ⊆ thricePuncturedSphereReal ∧
        Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ thricePuncturedSphereReal,
          ω.floerEnergyDensity
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L (p (φ n)))
              (equivRealProdCLM.symm z) x Complex.I)
            (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (thricePuncturedSphereReal \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop
          (thricePuncturedSphereReal \ ↑Z) ∧
        (∀ z ∈ thricePuncturedSphereReal \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        (∀ y ∈ thricePuncturedSphereReal \ ↑Z,
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p₀ y (v y))
            (ω.perturbedMFDeriv
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x 1)
              (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z)
                x Complex.I)
              v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H (L p₀) (equivRealProdCLM.symm z) x
            Complex.I) v)
          (thricePuncturedSphereReal \ ↑Z) ∧
        ∀ q, ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
          (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
          (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T 2 + 1 < σ i n) ∧
          (∀ i n, ENNReal.ofReal (δ' q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
          (∃ D : ℝ, ∀ n s, max T 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
            ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
              ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
                (fun w ↦ positiveEndHamiltonian H q w.2) (u (φ n) ∘ positiveEndChart q) z) <
              ENNReal.ofReal (δ' q)) ∧
          ∃ (γ : Fin (m + 1) → ℝ → M) (Zq : Fin m → Finset (ℝ × ℝ)) (w : Fin m → ℝ × ℝ → M),
            γ (Fin.last m) = (fun t ↦ x q (q.endSign * t)) ∧
            (∀ j, γ j ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) ∧
            (∀ i, (Zq i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧
              (Zq i).card * κ q ≤ A + ∑ q, (B q + Δ q) ∧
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
                (fun w ↦ positiveEndHamiltonian H q w.2) (w i) y ≤ A + ∑ q, (B q + Δ q) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.castSucc) atBot ∧
              (∀ t, Tendsto (fun s ↦ w i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
              TendstoUniformly (fun s t ↦ e (w i (s, t))) (e ∘ γ i.succ) atTop ∧
              ∀ t, Tendsto (fun s ↦ w i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
            TendstoUniformly (fun s t ↦ e (v (positiveEndChart q (s, t)))) (e ∘ γ 0) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (positiveEndChart q (s, t))) atTop (𝓝 (γ 0 t)) := by
  set S := thricePuncturedSphereReal
  -- Over the compact window the necks stay below a height `T₁`, beyond which every datum of the
  -- family is the cylindrical datum `H_q(t) dt` of the outer Hamiltonians.
  obtain ⟨T₁, hKH⟩ :=
    exists_forall_pairOfPantsContinuationPerturbation_eq_smul_endAngularForm G H hC
      hL.continuous.continuousOn
  -- The broken limit of the family of data `K_{L(p)}`, cylindrical beyond `max T₀ T₁`, whose
  -- data are smooth on the open set `W ∩ P × S ⊇ C × S`.
  obtain ⟨δ, hδ, δ', ℓ, κ, hpos, hlim⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_and_tendsto_positiveEndChart_of_cylindrical
      (K := fun p ↦ pairOfPantsContinuationPerturbation G H (L p)) (J := J) (T₀ := max T₀ T₁)
      (Jq := Jq) (hW.inter (isOpen_univ.prod isOpen_thricePuncturedSphereReal)) hC
      (subset_inter hCW (prod_mono (subset_univ _) subset_rfl))
      (fun α ↦ (hJ α).mono (prod_mono inter_subset_left subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 3) hG hH
        hGs hHs hL 1 α).mono (prod_mono inter_subset_right subset_rfl))
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt_pantsContinuation (n := 3) hG hH
        hGs hHs hL Complex.I α).mono (prod_mono inter_subset_right subset_rfl)) hJt hJc
      (fun D hD hDS ↦ by
        obtain ⟨L', hL'⟩ :=
          hω.exists_forall_norm_mvfderiv_hamiltonianVectorField_pantsContinuation_le hG hH
            (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num))
            (hL.of_le (by norm_num)) (hC.prod hD) (fun r hr ↦ hDS hr.2) he
        exact ⟨L', fun p hp z hz x ↦ hL' (p, z) ⟨hp, hz⟩ x⟩)
      (fun p hp q w x hw ↦ hKH p hp q w x ((le_max_right _ _).trans hw)) hH hHs
      (fun p hp q s t x hs ↦ hJe p hp q s t x ((le_max_left _ _).trans hs)) he he_inj hde hnd
      hnd'
  refine ⟨max T₀ T₁, le_max_left _ _, δ, hδ, δ', ℓ, κ, hpos,
    fun p u A x hpC hu hfl hx hux harea htop ↦ ?_⟩
  -- The energy identity of the family bounds the energies over `S` by the topological energy
  -- plus `∑ q, (B_q + Δ_q)`, whatever the neck positions, and gives their integrability.
  have hint (k : ℕ) := hω.integrableOn_floerEnergyDensity_pairOfPantsContinuationPerturbation hG
    hH (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hHB
    ((hu k).of_le (by norm_num)) (hux k) (harea k) (J := fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k)
  have hE (k : ℕ) := hω.setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le hG
    hH (fun q ↦ (hGs q).of_le (by norm_num)) (fun q ↦ (hHs q).of_le (by norm_num)) hGB hHB hΔ
    ((hu k).of_le (by norm_num)) (hux k) (harea k) (J := fun z ↦ J (p k) z (u k z))
    (fun z hz ↦ hJt _ (hpC k) z hz _) (hfl k) (htop k) (subset_refl S)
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
  exact hlim (p := p) (u := u) (E := A + ∑ q, (B q + Δ q))
    (x := fun q t ↦ x q (q.endSign * t)) hpC hu hfl hint hE hx' hux'

end TauCeti.SmoothTwoForm.IsNondegenerate
