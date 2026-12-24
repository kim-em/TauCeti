/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Plane.Action
public import TauCeti.Geometry.Symplectic.Floer.Plane.CappedAction
import TauCeti.MeasureTheory.Integral.Bochner.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of PSS planes with bounded end action

The Piunikhin–Salamon–Schwarz maps, and the unit cycle of the pair-of-pants product, count solutions
$`u : \mathbb{C} \to X` of the perturbed Cauchy–Riemann equation $`(du - X_K)^{0,1} = 0` for the
perturbation {forward_lean}`K = TauCeti.Floer.PSSPlane.perturbation` of a PSS plane $`p`, built from
a period-one Hamiltonian $`H` with $`|H| \le B`. Let $`\varepsilon = \pm1` be the sign of the end of
$`p`. If the actions of the end loops of $`u` converge to $`a`, the energy of $`u` is at most
$`\varepsilon a + B`. So a sequence of solutions whose signed end actions $`\varepsilon a_k` are
bounded above by $`A` has energy at most $`A + B`, and the compactness theorems for Floer solutions
of bounded energy apply on every compact window of the plane. This file proves the resulting
interior part of Gromov–Floer compactness for PSS planes.

* *Vector-space targets.* For a symplectic vector space $`(V, \omega)` and almost complex structures
  $`J(z, x)` tamed by $`\omega` and $`C^2` near $`D \times K`, for compact
  $`D \subseteq \mathbb{R} \times \mathbb{R}` and $`K \subseteq V`, there is a threshold
  $`\delta > 0` such that every sequence of $`C^3` solutions with $`\varepsilon a_k \le A` and with
  image of an open $`\Omega \subseteq D` in $`K` has a subsequence converging locally uniformly on
  $`\Omega` off a finite set $`Z` of bubbling points, with $`\#Z \cdot \delta \le A + B`,
  derivatives bounded on compact subsets of $`\Omega \setminus Z`, and energy at least $`\delta`
  concentrating at each point of $`Z` (the PSS-plane compactness theorem in the namespace
  {name}`TauCeti.SymplecticForm`). The energy bound is
  {name (full := TauCeti.SymplecticForm.lintegral_floerEnergyDensity_pssPlanePerturbation_le)}`SymplecticForm.lintegral_floerEnergyDensity_pssPlanePerturbation_le`,
  and the compactness theorem is
  {name (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset)}`SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset`.
* *Symplectic charts of a manifold.* For a nondegenerate two-form $`\omega` on a finite-dimensional
  manifold $`M`, the action of an end loop is its capped action, capped by the disc of the plane
  that it bounds ({name}`TauCeti.Floer.PSSPlane.endDisc`), and the energy bound is
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_pssPlanePerturbation_le)}`SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_pssPlanePerturbation_le`.
  Read in a smooth partial diffeomorphism $`\varphi` from $`M` to $`V`, the perturbation has the
  Hamiltonians $`K(z, \varphi^{-1} y)`, which are $`C^n` for a $`C^n` Hamiltonian
  ({forward}`TauCeti.Floer.PSSPlane.contDiffOn_perturbation_comp_symm`). For a symplectic chart, the
  compactness theorem in a chart,
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset)}`SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset`,
  then gives the same conclusion for solutions whose image of $`\Omega` stays in a compact subset
  $`C` of the source of $`\varphi`: the coordinate maps $`\varphi \circ u` converge locally
  uniformly on $`\Omega \setminus Z`, and the maps converge pointwise in $`M` (the PSS-plane
  compactness theorem in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`).

Both statements hold for the positive and for the negative plane. Since $`\varepsilon a \ge -B` for
every solution, the bound $`A + B` on the energy is nonnegative. On a manifold, the energy density
of a $`C^1` solution is moreover integrable over the plane, with integral at most $`A + B`:
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.integrable_and_integral_floerEnergyDensity_pssPlanePerturbation_le)}`SmoothTwoForm.IsNondegenerate.integrable_and_integral_floerEnergyDensity_pssPlanePerturbation_le`.
Windows that move off to $`\infty` along the end, where Floer cylinders break off, are treated in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.End`. In a closed manifold,
with no condition on the images of the solutions, both are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Closed`. The bubbles at the
points of $`Z` and the assembly of broken configurations are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points), Section 8.1 (the energy of solutions of the
  inhomogeneous equation) and Chapter 12 (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ}

/-- *PSS planes with bounded end action converge off finitely many bubbling points.* Let {lean}`p`
be a PSS plane with end sign $`\varepsilon`, let {lean}`H` be a period-one $`C^3` Hamiltonian with
$`|H| \le B`, and let $`J(z, x)` be almost complex structures on {lean}`V`, tamed by {lean}`ω` and
$`C^2` on an open set $`W \supseteq D \times K` for compact
$`D \subseteq \mathbb{R} \times \mathbb{R}` and $`K \subseteq V`. There is a threshold $`\delta > 0`
with the following property. Let $`u_k` be $`C^3` solutions on the plane of the Floer equation for
$`J(z, u)` and the perturbation of {lean}`p` given by {lean}`H`, whose end loops along the circles
$`\|w\| = \exp(2\pi R)` have actions converging to $`a_k` as $`R \to \infty`, with
$`\varepsilon a_k \le A`, and with $`u_k(\Omega) \subseteq K` for an open $`\Omega \subseteq D`.
Then there are a subsequence $`\psi`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + B`, and a continuous $`v : \Omega \setminus Z \to K` such that along
$`\psi` every disc about a point of $`Z` eventually carries energy at least $`\delta`, the
differentials are uniformly bounded on every compact subset of $`\Omega \setminus Z`, and
$`u_{\psi n} \to v` locally uniformly on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pssPlanePerturbation
    (ω : SymplecticForm V) (p : PSSPlane) (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    {B : ℝ} (hB : ∀ t x, |H t x| ≤ B) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {K : Set V} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hJt : ∀ z x, ω.Tames (J z x)) (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, ContDiff ℝ 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x I) (u k) z
          : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, Tendsto (fun R ↦ ω.hamiltonianAction H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * I))))) atTop (𝓝 (a k))) →
      (∀ k, p.endSign * a k ≤ A) → (∀ k, MapsTo (u k) Ω K) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + B ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x I) (u (ψ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C, ‖fderiv ℝ (u (ψ n)) y‖ ≤ M) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (ψ n)) v atTop (Ω \ ↑Z) := by
  set Ks : ℝ × ℝ → V → ℝ := fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1
  set Kt : ℝ × ℝ → V → ℝ := fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x I
  have hK₃ (v : ℂ) := contDiff_uncurry_perturbation (p := p) hH hHs v
  obtain ⟨δ, hδ, hconv⟩ := ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset
    (Ks := Ks) (Kt := Kt) hW (hK₃ 1).contDiffOn (hK₃ I).contDiffOn hJ hD hK hDKW
    fun z _ x _ ↦ hJt z x
  refine ⟨δ, hδ, fun Ω u a A hΩ hΩD hu hfl ha hA huK ↦ ?_⟩
  have hu₂ (k : ℕ) : ContDiff ℝ 2 (u k) := (hu k).of_le (by norm_num)
  have hf0 (k : ℕ) (z : ℝ × ℝ) : 0 ≤ ω.floerEnergyDensity Ks Kt (u k) z :=
    ω.floerEnergyDensity_nonneg (hJt z _) (hfl k z)
  -- The energy over the plane is at most `ε aₖ + B ≤ A + B`, and `-B ≤ ε a₀` makes `A + B ≥ 0`.
  have hE0 : 0 ≤ A + B := by
    linarith [hA 0, neg_le_endSign_mul_of_tendsto_hamiltonianAction_pssPlanePerturbation ω hH
      (hHs.of_le (by norm_num)) hB (hu₂ 0) (fun z ↦ hJt z _) (hfl 0) (ha 0)]
  have hlin (k : ℕ) : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u k) z) ≤
      ENNReal.ofReal (A + B) :=
    (lintegral_floerEnergyDensity_pssPlanePerturbation_le ω hH (hHs.of_le (by norm_num)) hB
      (hu₂ k) (fun z ↦ hJt z _) (hfl k) (ha k)).trans
      (ENNReal.ofReal_le_ofReal (by linarith [hA k]))
  have hint (k : ℕ) : IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω :=
    ((continuousOn_univ.1 (ω.continuousOn_floerEnergyDensity isOpen_univ
      ((hu₂ k).of_le one_le_two).contDiffOn ((hK₃ 1).of_le (by norm_num)).contDiffOn
      ((hK₃ I).of_le (by norm_num)).contDiffOn)).continuousOn.integrableOn_compact hD).mono_set
      hΩD
  exact hconv hΩ hΩD (fun k ↦ (hu k).contDiffOn) (fun k z _ ↦ hfl k z) huK hint fun k ↦
    (integrableOn_and_setIntegral_le_of_setLIntegral_ofReal_le (hint k).aestronglyMeasurable
      (ae_of_all _ (hf0 k)) (subset_univ Ω) hE0 ((setLIntegral_univ _).trans_le (hlin k))).2

end SymplecticForm

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [NormedAddCommGroup V]
  {H : ℝ → M → ℝ}

namespace Floer.PSSPlane

variable [NormedSpace ℝ V]

/-- *The perturbation of a PSS plane read in a chart is smooth.* For a period-one Hamiltonian which
is $`C^n` on $`\mathbb{R} \times M` and a $`C^m` partial diffeomorphism {lean}`φ` from {lean}`M` to
a normed space {lean}`V`, with $`n \le m`, each component $`K(z, \varphi^{-1} y)(v)` of the
perturbation of a PSS plane read in the chart is $`C^n` jointly in the real coordinates $`z` of the
plane and the chart coordinate $`y` in the target of {lean}`φ`. -/
theorem contDiffOn_perturbation_comp_symm (p : PSSPlane) {n : ℕ∞} {m : WithTop ℕ∞}
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry H))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V m) (hnm : (n : WithTop ℕ∞) ≤ m) (v : ℂ) :
    ContDiffOn ℝ n (fun q : (ℝ × ℝ) × V ↦
        p.perturbation H (equivRealProdCLM.symm q.1) (φ.symm q.2) v) (univ ×ˢ φ.target) :=
  (φ.contDiffOn_comp_symm_of_contMDiffOn
    (K := fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x) isOpen_univ
    ((contMDiff_perturbation (p := p) hH hHs).comp
      ((equivRealProdCLM.symm.contDiff.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)).contMDiffOn hnm).clm_apply contDiffOn_const

end Floer.PSSPlane

namespace SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J' : ℝ × ℝ → V → AlmostComplexStructure V}

/-- *The energy density of a PSS plane with bounded end action is integrable.* Let {lean}`ω` be a
nondegenerate two-form on {lean}`M`, let $`K` be the perturbation of a PSS plane {lean}`p` with end
sign $`\varepsilon` given by a period-one $`C^1` Hamiltonian {lean}`H` with $`|H| \le B`, and let
$`J(z, x)` be structures on the tangent spaces of {lean}`M` tamed by {lean}`ω`. Let {lean}`u` be a
$`C^1` solution of $`(du - X_K)^{0,1} = 0` on the plane for $`J(z, u)` whose end loops along the
circles $`\|w\| = \exp(2\pi R)`, each capped by the disc {forward_lean}`u ∘ endDisc R` of the plane
that it bounds, have capped actions converging to {lean}`a` as $`R \to \infty`, with
$`\varepsilon a \le A`. Then the energy density of {lean}`u` is integrable over the plane, with
integral at most $`A + B`. -/
theorem integrable_and_integral_floerEnergyDensity_pssPlanePerturbation_le
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {B : ℝ} (hB : ∀ t x, |H t x| ≤ B)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x)) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {a A : ℝ} (ha : Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u (equivRealProdCLM
      (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u ∘ p.endDisc R)) atTop
        (𝓝 a))
    (hA : p.endSign * a ≤ A) :
    Integrable (ω.floerEnergyDensity (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) u) ∧
    ∫ z, ω.floerEnergyDensity (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) u z ≤ A + B := by
  -- The energy density is continuous and nonnegative, with energy at most `A + B ≥ 0` by the
  -- energy identity of a PSS plane.
  have hXc (w : ℂ) := hω.continuous_hamiltonianVectorField_pssPlanePerturbation (p := p) hH hHs w
  have hEb := hω.nonneg_and_lintegral_floerEnergyDensity_pssPlanePerturbation_le hH hHs hB hJt hu
    hfl ha hA
  have h := ω.integrableOn_and_setIntegral_floerEnergyDensity_le isOpen_univ subset_rfl
    hu.contMDiffOn (hXc 1).continuousOn (hXc Complex.I).continuousOn
    (fun z _ ↦ floerEnergyDensity_nonneg hω (hJt z _) (hfl z)) hEb.1
    ((setLIntegral_univ _).trans_le hEb.2)
  rwa [integrableOn_univ, setIntegral_univ] at h

/-- Each component $`z \mapsto K_z(w)` of the perturbation of a PSS plane given by a period-one
$`C^3` Hamiltonian is $`C^3` jointly in the point of the plane and the target point, so its
Hamiltonian vector field read in the chart at any point of {lean}`M` is $`C^2`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_pssPlanePerturbation (hω : ω.IsNondegenerate)
    (p : PSSPlane) (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (w : ℂ) (α : M) :
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
      fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x w) (univ ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (U := univ)
    (fun _ _ _ ↦ (contMDiff_uncurry_perturbation (p := p) hH hHs w).contMDiffAt) α

/-- *PSS planes in a symplectic chart of a manifold converge off finitely many bubbling points.* Let
$`K` be the perturbation of a PSS plane {lean}`p` with end sign $`\varepsilon`, given by a
period-one $`C^3` Hamiltonian {lean}`H` on {lean}`M` with $`|H| \le B`, let $`J(z, x)` be structures
on the tangent spaces of {lean}`M` tamed by {lean}`ω`, and let {lean}`φ` be a smooth partial
diffeomorphism from {lean}`M` onto an open subset of {lean}`V`. Let
$`D \subseteq \mathbb{R} \times \mathbb{R}` and {lean}`C ⊆ φ.source` be compact, let {lean}`φ` pull
the symplectic form {lean}`ω₀` back to {lean}`ω` at the points of {lean}`C`, and let {lean}`J'` be
the family {lean}`J` read in the chart,
$`d\varphi_x \circ J(z, x) = J'(z, \varphi(x)) \circ d\varphi_x` for $`z \in D` and $`x \in C`, and
$`C^2` on an open set containing $`D \times \varphi(C)`. There is a threshold $`\delta > 0` with the
following property. Let $`u_k` be $`C^3` solutions of $`(du - X_K)^{0,1} = 0` on the plane for
$`J(z, u)`, whose end loops along the circles $`\|w\| = \exp(2\pi R)`, each capped by the disc
{forward_lean}`uₖ ∘ endDisc R` of the plane that it bounds, have capped actions converging to $`a_k`
as $`R \to \infty`, with $`\varepsilon a_k \le A`, and with $`u_k(\Omega) \subseteq C` for an open
$`\Omega \subseteq D`. Then there are a subsequence $`\psi`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + B`, and a map $`v`, continuous on $`\Omega \setminus Z` with values in
{lean}`C`, such that along $`\psi` every disc about a point of $`Z` eventually carries energy at
least $`\delta`, the differentials of the coordinate maps $`\varphi \circ u_{\psi n}` are uniformly
bounded on every compact subset of $`\Omega \setminus Z`, the coordinate maps converge to
$`\varphi \circ v` locally uniformly on $`\Omega \setminus Z`, and $`u_{\psi n} \to v` pointwise on
$`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pssPlanePerturbation
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {B : ℝ}
    (hB : ∀ t x, |H t x| ≤ B)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {C : Set M}
    (hφ : ∀ x ∈ C, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJJ' : ∀ z ∈ D, ∀ x ∈ C,
      IsComplexLinearMap (J z x) (J' z (φ x)) (mvfderiv I φ x).toLinearMap) (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hD : IsCompact D) (hC : IsCompact C) (hCφ : C ⊆ φ.source) (hDCW : D ×ˢ (φ '' C) ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃a : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      (∀ k, Tendsto (fun R ↦ cappedLoopAction ω.val H (fun t ↦ u k (equivRealProdCLM
        (p.cylindricalEndLift (↑(p.endSign * R) + ↑t * Complex.I)))) (u k ∘ p.endDisc R)) atTop
          (𝓝 (a k))) →
      (∀ k, p.endSign * a k ≤ A) → (∀ k, MapsTo (u k) Ω C) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + B ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u (ψ n)) y) ∧
        (∀ K, IsCompact K → K ⊆ Ω \ ↑Z →
          ∃ L, ∀ n, ∀ y ∈ K, ‖fderiv ℝ (φ ∘ u (ψ n)) y‖ ≤ L) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) C ∧
        TendstoLocallyUniformlyOn (fun n ↦ φ ∘ u (ψ n)) (φ ∘ v) atTop (Ω \ ↑Z) ∧
        ∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (ψ n) y) atTop (𝓝 (v y)) := by
  set Ks : ℝ × ℝ → M → ℝ := fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1
  set Kt : ℝ × ℝ → M → ℝ := fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I
  have hHs₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H) := hHs.of_le (by norm_num)
  -- Read in the chart, the perturbation is `C³` on `ℝ² × φ(U)`, which contains `D × φ(C)`.
  have hW' : IsOpen (W ∩ univ ×ˢ φ.target) := hW.inter (isOpen_univ.prod φ.open_target)
  have hDCW' : D ×ˢ (φ '' C) ⊆ W ∩ univ ×ˢ φ.target := by
    refine subset_inter hDCW (prod_mono (subset_univ D) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact φ.toPartialEquiv.map_source (hCφ hx)
  have hK (v : ℂ) := (contDiffOn_perturbation_comp_symm p hH hHs φ
    (WithTop.coe_le_coe.2 le_top) v).mono (inter_subset_right (s := W))
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset φ
    (Ks := Ks) (Kt := Kt) hφ hJJ' hW' (hK 1) (hK Complex.I) (hJ'.mono inter_subset_left) hD hC
    hCφ hDCW' fun z _ x _ ↦ hJt z x
  refine ⟨δ, hδ, fun Ω u a A hΩ hΩD hu hfl ha hA huC ↦ ?_⟩
  have hu₁ (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u k) := (hu k).of_le (by norm_num)
  have hf0 (k : ℕ) (z : ℝ × ℝ) : 0 ≤ ω.floerEnergyDensity Ks Kt (u k) z :=
    floerEnergyDensity_nonneg hω (hJt z _) (hfl k z)
  -- The energy density is integrable over the plane, with integral at most `A + B`.
  have h (k : ℕ) := hω.integrable_and_integral_floerEnergyDensity_pssPlanePerturbation_le p hH
    hHs₁ hB hJt (hu₁ k) (hfl k) (ha k) (hA k)
  exact hconv hΩ hΩD (fun k ↦ (hu k).contMDiffOn) (fun k z _ ↦ hfl k z) huC
    (fun k ↦ (h k).1.integrableOn) fun k ↦
      (setIntegral_le_integral (h k).1 (ae_of_all _ (hf0 k))).trans (h k).2

end SmoothTwoForm.IsNondegenerate

end TauCeti
