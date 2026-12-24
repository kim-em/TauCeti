/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Exchange
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Exchange
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of the input-exchange family

Graded commutativity of the pair-of-pants product compares the product with the product of the
exchanged inputs through the input-exchange family of Floer data on
$`S = \mathbb{C} \setminus \{0, 1\}`: the perturbations $`K_c` =
{forward_lean}`TauCeti.Floer.exchangePerturbation H c`, whose output end is the end at $`\infty`
recentred at $`c`, together with almost complex structures $`J_c`, for $`c` in the parameter
interval $`[0, 1]`. The member $`c = 0` is the pair-of-pants problem, and the member $`c = 1` is the
problem with exchanged inputs pulled back along $`w \mapsto 1 - w`. This file proves the interior
part of Gromov–Floer compactness for the solutions of the whole family, for a symplectic vector
space target $`(V, \omega)`, and for a manifold target on the part of the domain mapped into a
symplectic chart.

The input is the energy bound of the family
({name}`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_exchangePerturbation_le`): for
period-one Hamiltonians with $`|H_q| \le B_q` and every $`c \in [0, 1]`, a Floer solution for
$`(K_c, J_c)` on $`S` whose input loops and recentred output loops have limiting actions $`a_q` has
energy at most $`a_0 + a_1 - a_{\infty} + B_0 + B_1 + B_{\infty}`. The data $`K_c` are smooth
jointly in $`c`, in the domain point of $`S` and in the target point
({name}`TauCeti.Floer.contDiffAt_exchangePerturbation_apply`). Hence compactness over a compact
parameter window
({name}`TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset`)
applies on every compact window $`D` of $`S`.

* {forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchange)}`SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchange`
  is the statement for any family $`J_c(z, x)` of $`\omega`-tame structures which is $`C^2` jointly
  in $`(c, z, x)` near the parameter window.
* {forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchangeAlmostComplex)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchangeAlmostComplex`,
  in the same namespace, applies it to the almost complex structures
  {name}`TauCeti.Floer.exchangeAlmostComplex` of the family, built from an $`\omega`-compatible base
  structure and period-one $`C^2` end structures
  ({name}`TauCeti.Floer.contDiffAt_exchangeAlmostComplex`).

Both give a threshold $`\delta > 0` such that every sequence of solutions for parameters $`c_k` in a
compact window $`C \subseteq [0, 1]`, with action differences $`a_k(0) + a_k(1) - a_k(\infty) \le A`
and images of an open $`\Omega \subseteq D` in a compact $`K \subseteq V`, has a subsequence whose
parameters converge to some $`c_0 \in C` and which converges locally uniformly on $`\Omega` off a
finite set $`Z` of bubbling points, with $`\#Z \cdot \delta \le A + B_0 + B_1 + B_{\infty}`. The
regularity of the limit, the bubbles at the points of $`Z`, and breaking along the three ends are
not treated here.

*Manifold targets.* For a target manifold $`M` with a nondegenerate two-form $`\omega`, such as a
closed symplectic manifold, the energy bound of the family (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_exchangePerturbation_sub_le)}`abs_integral_floerEnergyDensity_exchangePerturbation_sub_le`)
says that, uniformly in $`c \in [0, 1]`, the Floer energy over $`S` exceeds the topological energy
$`\int_S u^*\omega + \sum_q \pm\int_0^1 H_q(t, x_q(t))\,dt`, the symplectic area plus the
Hamiltonian terms at the asymptotic orbits $`x_q`, by at most $`B_0 + B_1 + B_{\infty}`. The data
$`K_c` are smooth jointly in $`c`, the domain point and the target point of $`M`
({name}`TauCeti.Floer.contMDiffAt_exchangePerturbation`), so the Hamiltonians read in a symplectic
chart $`\varphi : M \supseteq U \to V`, such as a Darboux chart, are $`C^3` in $`(c, z, y)`. The
compactness theorem over a compact parameter window in a symplectic chart (in the same namespace,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset`)
then applies to solutions with topological energy at most $`A` whose images of $`\Omega` stay in a
compact subset $`K` of the chart source (in the same namespace,
{forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchange`).
The structures $`J_c(z, x)` on the tangent spaces of $`M` are any family tamed by $`\omega` on $`S`,
read in the chart by a family $`J'_c(z, y)` with
$`d\varphi_x \circ J_c(z, x) = J'_c(z, \varphi(x)) \circ d\varphi_x` that is $`C^2` in $`(c, z, y)`.
The limit is read in $`M`: the coordinate maps converge locally uniformly off the bubbling points,
and the maps themselves converge pointwise. Solutions in a closed manifold with arbitrary images,
covered by several charts, are treated in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Exchange.Closed`.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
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
  {H : Puncture → ℝ → V → ℝ}

/-- *Solutions of the input-exchange family converge off finitely many bubbling points.* Let $`K_c`
be the input-exchange family of period-one $`C^3` Hamiltonians $`H_q` with $`|H_q| \le B_q`, and let
$`J_c(z, x)` be almost complex structures which are $`C^2` jointly in $`(c, z, x)` on
$`U \times S \times V`, for an open set $`U \subseteq \mathbb{R}` of parameters and
$`S = \mathbb{C} \setminus \{0, 1\}` read in real coordinates. Fix compact sets
$`C \subseteq U \cap [0, 1]`, $`D \subseteq S` and $`K \subseteq V`, with $`J_c(z, x)` tamed by
{lean}`ω` for $`c \in C` and $`z \in S`. There is a threshold $`\delta > 0` with the following
property. Let $`u_k` be $`C^3` solutions of $`(du - X_{K_{c_k}})^{0,1} = 0` on $`S` for
$`J_{c_k}(z, u)`, with $`c_k \in C`, limiting actions $`a_k(q)` of the input loops
$`u_k(\varphi_q(R + i t))` and of the recentred output loops
$`u_k(c_k + \varphi_{\infty}(-R + i t))` satisfying $`a_k(0) + a_k(1) - a_k(\infty) \le A`, and
$`u_k(\Omega) \subseteq K` for an open $`\Omega \subseteq D`. Then there are a subsequence
$`\varphi`, a limit $`c_0 \in C` of $`c_{\varphi n}`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + B_0 + B_1 + B_{\infty}`, and a continuous $`v : \Omega \setminus Z \to K`
such that along $`\varphi` every disc about a point of $`Z` eventually carries energy at least
$`\delta`, the differentials are uniformly bounded on every compact subset of $`\Omega \setminus Z`,
and $`u_{\varphi n} \to v` locally uniformly on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchange
    (ω : SymplecticForm V) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q))) {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {U : Set ℝ} (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2
      (fun p : ℝ × ((ℝ × ℝ) × V) ↦ (J p.1 p.2.1 p.2.2).toLinearMap.toContinuousLinearMap)
      (U ×ˢ (thricePuncturedSphereReal ×ˢ univ)))
    {C : Set ℝ} {D : Set (ℝ × ℝ)} {K : Set V} (hC : IsCompact C) (hCU : C ⊆ U)
    (hC₀₁ : C ⊆ Icc 0 1) (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x, ω.Tames (J c z x))
    (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) (hK : IsCompact K) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃a : ℕ → Puncture → ℝ⦄
      ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ k, c k ∈ C) →
      (∀ k, ContDiffOn ℝ 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x I)
            (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H .zero) (fun t ↦ u k (equivRealProdCLM
        (Puncture.zero.cylindricalEndLift (↑R + ↑t * I))))) atTop (𝓝 (a k .zero))) →
      (∀ k, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H .one) (fun t ↦ u k (equivRealProdCLM
        (Puncture.one.cylindricalEndLift (↑R + ↑t * I))))) atTop (𝓝 (a k .one))) →
      (∀ k, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H .inf) (fun t ↦ u k (equivRealProdCLM
        (↑(c k) + Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * I))))) atTop (𝓝 (a k .inf))) →
      (∀ k, a k .zero + a k .one - a k .inf ≤ A) →
      (∀ k, MapsTo (u k) Ω K) →
      ∃ (φ : ℕ → ℕ) (c₀ : ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧ c₀ ∈ C ∧
        Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧ ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x I)
          (u (φ n)) y) ∧
        (∀ C', IsCompact C' → C' ⊆ Ω \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C', ‖fderiv ℝ (u (φ n)) y‖ ≤ M) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) := by
  have hW : IsOpen (U ×ˢ (thricePuncturedSphereReal ×ˢ (univ : Set V))) :=
    hU.prod (isOpen_thricePuncturedSphereReal.prod isOpen_univ)
  have hK' (v : ℂ) : ContDiffOn ℝ 3 (fun p : ℝ × ((ℝ × ℝ) × V) ↦
      exchangePerturbation H p.1 (equivRealProdCLM.symm p.2.1) p.2.2 v)
      (U ×ˢ (thricePuncturedSphereReal ×ˢ univ)) := by
    rintro ⟨c, z, x⟩ ⟨-, hz, -⟩
    exact (contDiffAt_exchangePerturbation_apply (n := 3) hH hHs c hz x v).contDiffWithinAt
  obtain ⟨δ, hδ, hconv⟩ := ω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset
    (Ks := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
    (Kt := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x I)
    hW (hK' 1) (hK' I) hJ hC hD hK (prod_mono hCU (prod_mono hDS (subset_univ K)))
    fun c hc z hz x _ ↦ hJt c hc z (hDS hz) x
  refine ⟨δ, hδ, fun Ω c u a A hΩ hΩD hcC hu hfl ha₀ ha₁ ha hA huK ↦ ?_⟩
  have hΩS : Ω ⊆ thricePuncturedSphereReal := hΩD.trans hDS
  have hHs₁ (q : Puncture) : ContDiff ℝ 1 (uncurry (H q)) := (hHs q).of_le (by norm_num)
  have hJk (k : ℕ) : ∀ z ∈ thricePuncturedSphereReal, ω.Tames (J (c k) z (u k z)) :=
    fun z hz ↦ hJt _ (hcC k) z hz _
  have hKc (k : ℕ) (v : ℂ) : ContDiffOn ℝ 1
      (uncurry fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x v)
      (thricePuncturedSphereReal ×ˢ univ) :=
    contDiffOn_uncurry_exchangePerturbation hH hHs₁ (c k) v
  -- The action bound `a_∞ ≤ a_0 + a_1 + B_0 + B_1 + B_∞` makes the energy bound nonnegative.
  have hE0 : 0 ≤ A + ∑ q, B q := by
    linarith [hA 0, le_add_add_sum_of_tendsto_hamiltonianAction_exchangePerturbation ω hH hHs₁ hB
      (hC₀₁ (hcC 0)).1 (hC₀₁ (hcC 0)).2 ((hu 0).of_le (by norm_num)) (hJk 0) (hfl 0) (ha₀ 0)
      (ha₁ 0) (ha 0)]
  -- The energy over `Ω` is at most the energy over `S`, hence at most `A + B_0 + B_1 + B_∞`.
  have hE (k : ℕ) := ω.integrableOn_and_setIntegral_floerEnergyDensity_le
    isOpen_thricePuncturedSphereReal hΩS ((hu k).of_le (by norm_num)) (hKc k 1)
    (hKc k I) (fun z hz ↦ ω.floerEnergyDensity_nonneg (hJk k z (hΩS hz)) (hfl k z (hΩS hz)))
    hE0 <| (lintegral_floerEnergyDensity_exchangePerturbation_le ω hH hHs₁ hB (hC₀₁ (hcC k)).1
      (hC₀₁ (hcC k)).2 ((hu k).of_le (by norm_num)) (hJk k) (hfl k) (ha₀ k) (ha₁ k)
      (ha k)).trans (ENNReal.ofReal_le_ofReal (by linarith [hA k]))
  exact hconv hΩ hΩD hcC (fun k ↦ (hu k).mono hΩS) (fun k z hz ↦ hfl k z (hΩS hz)) huK
    (fun k ↦ (hE k).1) fun k ↦ (hE k).2

/-- *Solutions of the input-exchange family converge off finitely many bubbling points*, for the
almost complex structures {name}`TauCeti.Floer.exchangeAlmostComplex` of the family. Let $`H_q` be
period-one $`C^3` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be {lean}`ω`-compatible, and
let $`J_q(t, x)` be period-one $`C^2` families of {lean}`ω`-tame structures on the three ends. Fix
compact sets $`C \subseteq [0, 1]`, $`D \subseteq S = \mathbb{C} \setminus \{0, 1\}` (in real
coordinates) and $`K \subseteq V`. There is a threshold $`\delta > 0` such that every sequence of
$`C^3` solutions $`u_k` on $`S` of the Floer equation for the members $`c_k \in C` of the family,
with limiting end actions satisfying $`a_k(0) + a_k(1) - a_k(\infty) \le A` and
$`u_k(\Omega) \subseteq K` for an open $`\Omega \subseteq D`, has a subsequence with parameters
converging in {lean}`C`, converging locally uniformly on $`\Omega` off a finite set $`Z` of bubbling
points with $`\#Z \cdot \delta \le A + B_0 + B_1 + B_{\infty}`, as in
{name}`SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchange`.
-/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchangeAlmostComplex
    (ω : SymplecticForm V) {J₀ : AlmostComplexStructure V}
    {J : Puncture → ℝ → V → AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t x, ω.Tames (J q t x)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContDiff ℝ 2 fun p : ℝ × V ↦ (J q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContDiff ℝ 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    {C : Set ℝ} {D : Set (ℝ × ℝ)} {K : Set V} (hC : IsCompact C) (hC₀₁ : C ⊆ Icc 0 1)
    (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) (hK : IsCompact K) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃a : ℕ → Puncture → ℝ⦄
      ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ k, c k ∈ C) →
      (∀ k, ContDiffOn ℝ 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (exchangeAlmostComplex h₀ J hJ (c k) (equivRealProdCLM.symm z) (u k z))
          (ω.perturbedFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x I)
            (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H .zero) (fun t ↦ u k (equivRealProdCLM
        (Puncture.zero.cylindricalEndLift (↑R + ↑t * I))))) atTop (𝓝 (a k .zero))) →
      (∀ k, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H .one) (fun t ↦ u k (equivRealProdCLM
        (Puncture.one.cylindricalEndLift (↑R + ↑t * I))))) atTop (𝓝 (a k .one))) →
      (∀ k, Tendsto (fun R : ℝ ↦ ω.hamiltonianAction (H .inf) (fun t ↦ u k (equivRealProdCLM
        (↑(c k) + Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * I))))) atTop (𝓝 (a k .inf))) →
      (∀ k, a k .zero + a k .one - a k .inf ≤ A) →
      (∀ k, MapsTo (u k) Ω K) →
      ∃ (φ : ℕ → ℕ) (c₀ : ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧ c₀ ∈ C ∧
        Tendsto (fun n ↦ c (φ n)) atTop (𝓝 c₀) ∧ ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c (φ n)) (equivRealProdCLM.symm z) x I)
          (u (φ n)) y) ∧
        (∀ C', IsCompact C' → C' ⊆ Ω \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C', ‖fderiv ℝ (u (φ n)) y‖ ≤ M) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) := by
  -- The structures of the family, read in real coordinates, are jointly `C²` in `(c, z, x)` for
  -- `-1 < c < 2` and `z ∈ S`.
  have hJ' : ContDiffOn ℝ 2 (fun p : ℝ × ((ℝ × ℝ) × V) ↦ (exchangeAlmostComplex h₀ J hJ p.1
      (equivRealProdCLM.symm p.2.1) p.2.2).toLinearMap.toContinuousLinearMap)
      (Ioo (-1) 2 ×ˢ (thricePuncturedSphereReal ×ˢ univ)) := by
    rintro ⟨c, z, x⟩ ⟨hc, hz, -⟩
    exact (contDiffAt_exchangeAlmostComplex h₀ hJp hJs hc hz x).contDiffWithinAt
  exact ω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchange hH hHs hB
    (J := fun c z x ↦ exchangeAlmostComplex h₀ J hJ c (equivRealProdCLM.symm z) x)
    (U := Ioo (-1) 2) isOpen_Ioo hJ' hC
    (fun c hc ↦ ⟨by linarith [(hC₀₁ hc).1], by linarith [(hC₀₁ hc).2]⟩) hC₀₁
    (fun c _ z _ x ↦ tames_exchangeAlmostComplex h₀ c _ x) hD hDS hK

end TauCeti.SymplecticForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V} {H : Puncture → ℝ → M → ℝ}

/-- *Solutions of the input-exchange family in a symplectic chart of a manifold converge off
finitely many bubbling points.* Let {lean}`ω` be a nondegenerate two-form on {lean}`M` and let
$`H_q` be period-one $`C^3` Hamiltonians on {lean}`M` with $`|H_q| \le B_q`. Let {lean}`φ` be a
smooth partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V` pulling the symplectic
form {lean}`ω₀` back to {lean}`ω` on a compact set {lean}`K ⊆ φ.source`, such as a Darboux chart.
Let $`J_c(z, x)` be structures on the tangent spaces of {lean}`M`, tamed by {lean}`ω` for $`c` in a
compact window $`C \subseteq [0, 1]` of parameters and $`z \in S = \mathbb{C} \setminus \{0, 1\}`
(in real coordinates), and let $`J'_c(z, y)` be these structures read in the chart,
$`d\varphi_x \circ J_c(z, x) = J'_c(z, \varphi(x)) \circ d\varphi_x` for $`c \in C`, $`z \in D` and
$`x \in K`, which are $`C^2` jointly in $`(c, z, y)` on an open set {lean}`W` containing
$`C \times D \times \varphi(K)`, for a compact $`D \subseteq S`. There is a threshold $`\delta > 0`
with the following property. Let $`u_k` be $`C^3` maps from $`S` to {lean}`M` solving the Floer
equation $`(du - X_{K_{c_k}})^{0,1} = 0` for the structures $`J_{c_k}(z, u)`, with $`c_k \in C`,
whose input loops $`u_k(\varphi_q(R + i t))` and recentred output loops
$`u_k(c_k + \varphi_{\infty}(-R + i t))` converge pointwise to loops $`x_k q` as $`R \to \infty`,
whose Floer energy and symplectic area densities are integrable over $`S`, whose topological energy
$`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_k(q, t))\,dt` is at most $`A`, and with
$`u_k(\Omega) \subseteq K` for an open $`\Omega \subseteq D`. Then there are a subsequence $`\psi`,
a limit $`c_0 \in C` of $`c_{\psi n}`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + B_0 + B_1 + B_{\infty}`, and a map $`v`, continuous on
$`\Omega \setminus Z` with values in {lean}`K`, such that along $`\psi` every disc about a point of
$`Z` eventually carries Floer energy at least $`\delta`, the differentials of the coordinate maps
$`\varphi \circ u_{\psi n}` are uniformly bounded on every compact subset of $`\Omega \setminus Z`,
the coordinate maps converge to $`\varphi \circ v` locally uniformly on $`\Omega \setminus Z`, and
$`u_{\psi n} \to v` pointwise on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_exchange
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {J : ℝ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {J' : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {C : Set ℝ} {D : Set (ℝ × ℝ)} {K : Set M}
    (hφ : ∀ x ∈ K, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJJ' : ∀ c ∈ C, ∀ z ∈ D, ∀ x ∈ K,
      IsComplexLinearMap (J c z x) (J' c z (φ x)) (mvfderiv I φ x).toLinearMap)
    {W : Set (ℝ × ((ℝ × ℝ) × V))} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun q : ℝ × ((ℝ × ℝ) × V) ↦ (J' q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W)
    (hC : IsCompact C) (hC₀₁ : C ⊆ Icc 0 1) (hD : IsCompact D)
    (hDS : D ⊆ thricePuncturedSphereReal) (hK : IsCompact K) (hKφ : K ⊆ φ.source)
    (hCDKW : C ×ˢ (D ×ˢ (φ '' K)) ⊆ W)
    (hJt : ∀ c ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x,
      (hω.symplecticFormAt x).Tames (J c z x)) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄
      ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D → (∀ k, c k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (c k) z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k, ∀ q ≠ Puncture.inf, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑R + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, ∀ t : ℝ, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (↑(c k) + Puncture.inf.cylindricalEndLift (↑(-R) + ↑t * Complex.I)))) atTop
          (𝓝 (x k Puncture.inf t))) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ exchangePerturbation H (c k) (equivRealProdCLM.symm z) x Complex.I) (u k))
        thricePuncturedSphereReal) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      (∀ k, MapsTo (u k) Ω K) →
      ∃ (ψ : ℕ → ℕ) (c₀ : ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧ c₀ ∈ C ∧
        Tendsto (fun n ↦ c (ψ n)) atTop (𝓝 c₀) ∧ ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ exchangePerturbation H (c (ψ n)) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ exchangePerturbation H (c (ψ n)) (equivRealProdCLM.symm z) x Complex.I)
          (u (ψ n)) y) ∧
        (∀ L, IsCompact L → L ⊆ Ω \ ↑Z →
          ∃ M', ∀ n, ∀ y ∈ L, ‖fderiv ℝ (φ ∘ u (ψ n)) y‖ ≤ M') ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ φ ∘ u (ψ n)) (φ ∘ v) atTop (Ω \ ↑Z) ∧
        ∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (ψ n) y) atTop (𝓝 (v y)) := by
  set S := thricePuncturedSphereReal
  -- Read in the chart, the Hamiltonians are `C³` in `(c, z, y)`.
  have hK' (w : ℂ) : ContDiffOn ℝ 3 (fun q : ℝ × ((ℝ × ℝ) × V) ↦
      exchangePerturbation H q.1 (equivRealProdCLM.symm q.2.1) (φ.symm q.2.2) w)
      (univ ×ˢ (S ×ˢ φ.target)) :=
    (contDiffOn_comp_prodMap_equivRealProdCLM_symm_symm
      (F := fun p : ℝ × (ℂ × M) ↦ exchangePerturbation H p.1 p.2.1 p.2.2)
      (fun c z hz x ↦ contMDiffAt_exchangePerturbation hH hHs c
        ⟨_, mem_thricePuncturedSphereReal_iff.1 hz⟩ x) contDiff_id φ).clm_apply contDiffOn_const
  have hWt : IsOpen (W ∩ univ ×ˢ (S ×ˢ φ.target)) :=
    hW.inter (isOpen_univ.prod (isOpen_thricePuncturedSphereReal.prod φ.open_target))
  have hDKW : C ×ˢ (D ×ˢ (φ '' K)) ⊆ W ∩ univ ×ˢ (S ×ˢ φ.target) :=
    subset_inter hCDKW (prod_mono (subset_univ _)
      (prod_mono hDS (φ.toPartialEquiv.mapsTo.mono_left hKφ).image_subset))
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset
    φ (Ks := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x 1)
    (Kt := fun c z x ↦ exchangePerturbation H c (equivRealProdCLM.symm z) x Complex.I) (J := J)
    hφ hJJ' hWt ((hK' 1).mono inter_subset_right) ((hK' Complex.I).mono inter_subset_right)
    (hJ'.mono inter_subset_left) hC hD hK hKφ hDKW fun c hc z hz x _ ↦ hJt c hc z (hDS hz) x
  refine ⟨δ, hδ, fun Ω c u x A hΩ hΩD hcC hu hfl hx hxinf hint harea htop huK ↦ ?_⟩
  have hΩS : Ω ⊆ S := hΩD.trans hDS
  -- The Floer energy over `Ω` is at most the energy over `S`, which exceeds the topological energy
  -- by at most `B₀ + B₁ + B_∞`.
  exact hconv hΩ hΩD hcC (fun k ↦ (hu k).mono hΩS) (fun k z hz ↦ hfl k z (hΩS hz)) huK
    (fun k ↦ (hint k).mono_set hΩS) fun k ↦
      hω.setIntegral_floerEnergyDensity_exchangePerturbation_le hH
        (fun q ↦ (hHs q).of_le (by norm_num)) hB (hC₀₁ (hcC k)).1 (hC₀₁ (hcC k)).2
        ((hu k).of_le (by norm_num)) (hx k) (hxinf k) (hint k) (harea k)
        (fun z hz ↦ hJt _ (hcC k) z hz _) (hfl k) (htop k) hΩS

end TauCeti.SmoothTwoForm.IsNondegenerate
