/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CompactCore
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
import scripts.DocRoles

set_option doc.verso true

/-!
# Matching the levels along the ends of pairs of pants with core perturbations

The pair-of-pants product counts solutions $`u` on $`S = \mathbb{C} \setminus \{0, 1\}` of the Floer
equation $`(du - X_{K + \delta})^{0,1} = 0`, where
{forward_lean}`K = TauCeti.Floer.pairOfPantsPerturbation H` is the pair-of-pants perturbation of the
end Hamiltonians $`H_q`, and $`\delta = \delta_s ds + \delta_t dt` is a core perturbation, used for
transversality, supported in a set $`D` on which the signed longitudinal coordinate of the end $`q`
is at most $`1`. Along a subsequence, a bounded-energy sequence $`u_k` of such solutions converges
off finitely many bubbling points to a limit $`v` on $`S`
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Regularity`),
and at heights $`R_k \to \infty` of an end $`q`, read in the positive end chart $`\varphi'_q`
({name}`TauCeti.Floer.positiveEndChart`), the translated ends converge to a level $`g`, a Floer
cylinder of the end datum $`H'_q(t) dt` ({name}`TauCeti.Floer.positiveEndHamiltonian`) between two
orbits
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.CompactCore.Breaking`).
For the limit configuration to be a broken solution, the levels must be joined at orbits. This file
proves the matching conditions at the end $`q`, in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`, assuming that every one-periodic orbit of $`H'_q` is
nondegenerate.

* *The first level starts at the end orbit of the limit.* If no energy is lost along the neck
  between the pair of pants and the level, over $`\varphi'_q((\rho, R_k - \rho) \times [0, 1])` for
  large $`\rho`, and the loops $`t \mapsto v(\varphi'_q(s, t))` converge to an orbit $`x` as
  $`s \to \infty`, then the loops of $`g` converge to $`x` as $`s \to -\infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add)}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add`);
  conversely, if the loops of $`g` converge to $`x` as $`s \to -\infty`, then so do the loops of
  $`v` along the end as $`s \to \infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_tendstoUniformlyOn_atBot)}`tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_tendstoUniformlyOn_atBot`).
* *The last level ends at the end orbit of the solutions.* If every $`u_k` converges along the end
  to the same orbit $`x`, and no energy is lost beyond the level, over
  $`\varphi'_q((R_k + \rho, \infty) \times [0, 1])` for large $`\rho`, then the loops of $`g`
  converge to $`x` as $`s \to \infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_pairOfPantsPerturbation_add)}`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_pairOfPantsPerturbation_add`).
* *Without breaking the limit keeps the end orbit.* If every $`u_k` converges along the end to the
  same orbit $`x`, and no energy is lost along the whole end, over
  $`\varphi'_q((\rho, \infty) \times [0, 1])` for large $`\rho`, then the loops of $`v` converge to
  $`x` along the end
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_forall_tendstoUniformlyOn)}`tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_forall_tendstoUniformlyOn`).

The core perturbations may differ from one solution to the next, as long as they all vanish off the
same set $`D`. Beyond the height $`2` of the end the datum $`K + \delta_k` is the cylindrical datum
$`H_q(t) dt` ({name}`TauCeti.Floer.exists_forall_eq_pairOfPantsPerturbation_add`), so beyond
$`\max T_0 2`, where the structures are also cylindrical, the solutions are Floer half-cylinders of
the end data, and the matching conditions for pairs of pants with cylindrical ends,
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`, apply. Convergence
is uniform in $`t \in [0, 1]` after applying an injective immersion $`e : M \to F` into a
finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to $`v` and to $`g` is only assumed pointwise at heights far enough out.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

/-! ### The first level of the end -/

/-- *The first level along an end of pairs of pants with core perturbations starts at the end orbit
of the limit.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let $`H_q`
be $`C^3` and of period one for the end {lean}`q` of $`S = \mathbb{C} \setminus \{0, 1\}`, with
every one-periodic orbit of the end Hamiltonian $`H'_q` of the positive end chart $`\varphi'_q`
nondegenerate, and let $`J_q(t)` be structures on the tangent spaces of {lean}`M`, of period one,
tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`. Let $`e : M \to F` be an injective $`C^1`
map with injective differential into a finite-dimensional normed space.

Let $`\delta_k = \delta_{s,k} ds + \delta_{t,k} dt` be core perturbations vanishing off a set
{lean}`D` on which the signed longitudinal coordinate of the end {lean}`q` is at most $`1`, and let
$`u_k` be $`C^3` solutions on $`S` of the Floer equation of $`K + \delta_k`, for the pair-of-pants
perturbation $`K` of the Hamiltonians {lean}`H`, and structures $`J_k`, which beyond the height
{lean}`T₀` are $`J_q(t)` in $`\varphi'_q`. Let $`R_k \to \infty`, and suppose that no energy is lost
along the necks between the heights $`\rho` and $`R_k - \rho` of the end: for every $`\delta > 0`
there is $`\rho` such that the energy of $`u_k \circ \varphi'_q` for the datum $`H'_q(t) dt` over
$`(\rho, R_k - \rho) \times [0, 1]` is eventually less than $`\delta`. Let
$`e(u_k(\varphi'_q(s, t))) \to e(v(\varphi'_q(s, t)))` for all large $`s`, and
$`e(u_k(\varphi'_q(s + R_k, t))) \to e(g(s, t))` for all $`s` close enough to $`-\infty`, for
$`t \in [0, 1]`. If the loops of {lean}`v` along the end converge uniformly to $`e \circ x` as
$`s \to \infty`, then the loops of the level {lean}`g` converge uniformly to $`e \circ x` as
$`s \to -\infty`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {D : Set (ℝ × ℝ)} {δs δt : ℕ → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ k, ∀ z ∉ D, δs k z = 0) (ht : ∀ k, ∀ z ∉ D, δt k z = 0)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt k z x) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M} (hvx : TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨K, hK1, hKI, hKH⟩ :=
    exists_forall_eq_pairOfPantsPerturbation_add (le_max_right T₀ 2) hcore hs ht
  exact tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt hJqp he
    he_inj hde hnd hKH (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs')) hu
    (fun k ↦ by rw [hK1 k, hKI k]; exact hfl k) hR hE hv hg hvx

/-- *The limit along an end of pairs of pants with core perturbations ends at the start of the first
level.* Under the hypotheses of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add`,
if the loops of the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to -\infty`, then the
loops $`t \mapsto v(\varphi'_q(s, t))` of the limit along the end converge uniformly to $`e \circ x`
as $`s \to \infty`. -/
theorem tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {D : Set (ℝ × ℝ)} {δs δt : ℕ → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ k, ∀ z ∉ D, δs k z = 0) (ht : ∀ k, ∀ z ∉ D, δt k z = 0)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt k z x) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨K, hK1, hKI, hKH⟩ :=
    exists_forall_eq_pairOfPantsPerturbation_add (le_max_right T₀ 2) hcore hs ht
  exact tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot hω hH hHs hJq hJqt hJqp he
    he_inj hde hnd hKH (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs')) hu
    (fun k ↦ by rw [hK1 k, hKI k]; exact hfl k) hR hE hv hg hgx

/-! ### The end orbit of the solutions -/

/-- *The last level along an end of pairs of pants with core perturbations ends at the end orbit of
the solutions.* Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add`,
let $`u_k` be $`C^3` solutions on $`S` of the Floer equation of $`K + \delta_k`, with core
perturbations $`\delta_k` vanishing off {lean}`D`, whose structures are $`J_q(t)` beyond the height
{lean}`T₀` of the end {lean}`q`, and whose loops $`t \mapsto u_k(\varphi'_q(s, t))` along the end
all converge uniformly to $`e \circ x` as $`s \to \infty`. Let $`R_k \to \infty`, and suppose that
no energy is lost beyond the heights $`R_k`: for every $`\delta > 0` there is $`\rho` such that the
energy of $`u_k \circ \varphi'_q` over $`(R_k + \rho, \infty) \times [0, 1]` is eventually less than
$`\delta`. If $`e(u_k(\varphi'_q(s + R_k, t))) \to e(g(s, t))` for all large $`s` and
$`t \in [0, 1]`, then the loops of the level {lean}`g` converge uniformly to $`e \circ x` as
$`s \to \infty`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_pairOfPantsPerturbation_add
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {D : Set (ℝ × ℝ)} {δs δt : ℕ → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ k, ∀ z ∉ D, δs k z = 0) (ht : ∀ k, ∀ z ∉ D, δt k z = 0)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt k z x) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨K, hK1, hKI, hKH⟩ :=
    exists_forall_eq_pairOfPantsPerturbation_add (le_max_right T₀ 2) hcore hs ht
  exact tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq hJqt
    hJqp he he_inj hde hnd hKH (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs')) hu
    (fun k ↦ by rw [hK1 k, hKI k]; exact hfl k) hux hR hE hg

/-- *Without breaking along an end, the limit of pairs of pants with core perturbations keeps the
end orbit.* Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add`,
let $`u_k` be $`C^3` solutions on $`S` of the Floer equation of $`K + \delta_k`, with core
perturbations $`\delta_k` vanishing off {lean}`D`, whose structures are $`J_q(t)` beyond the height
{lean}`T₀` of the end {lean}`q`, and whose loops $`t \mapsto u_k(\varphi'_q(s, t))` along the end
all converge uniformly to $`e \circ x` as $`s \to \infty`. Suppose that no energy is lost along the
end: for every $`\delta > 0` there is $`\rho` such that the energy of $`u_k \circ \varphi'_q` over
$`(\rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If
$`e(u_k(\varphi'_q(s, t))) \to e(v(\varphi'_q(s, t)))` for all large $`s` and $`t \in [0, 1]`, then
the loops $`t \mapsto v(\varphi'_q(s, t))` of the limit along the end converge uniformly to
$`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_positiveEndChart_pairOfPantsPerturbation_add_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ : ℝ} {D : Set (ℝ × ℝ)} {δs δt : ℕ → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hcore : ∀ z ∈ D, (positiveEndCoord q z).1 ≤ 1)
    (hs : ∀ k, ∀ z ∉ D, δs k z = 0) (ht : ∀ k, ∀ z ∉ D, δt k z = 0)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1 + δs k z x)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I +
            δt k z x) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t)))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨K, hK1, hKI, hKH⟩ :=
    exists_forall_eq_pairOfPantsPerturbation_add (le_max_right T₀ 2) hcore hs ht
  exact tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart hω hH hHs
    hJq hJqt hJqp he he_inj hde hnd hKH
    (fun k s t x hs' ↦ hJe k s t x ((le_max_left T₀ 2).trans hs')) hu
    (fun k ↦ by rw [hK1 k, hKI k]; exact hfl k) hux hE hv

end TauCeti.SmoothTwoForm.IsNondegenerate
