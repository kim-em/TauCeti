/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.ContDiff.Pi
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Action
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CappedCylinder.Energy
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of the capping family

The unit of the pair-of-pants product is the count of negative PSS planes, and its unit property is
proved with the _capping family_: plumbing the negative plane with Hamiltonian $`H_1` and end
structure $`J_1` into the input end at $`1` of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` with Hamiltonians $`H_0`, $`H_1`, $`H_{\infty}` and end
structures $`J_0`, $`J_1`, $`J_{\infty}`, along a neck of length $`L`, gives the datum
$`K_L = \operatorname{plumbedPerturbation}(\operatorname{single}(\infty, H_1), H, 1, L)` and
structures $`J_L` ({name}`TauCeti.Floer.plumbedAlmostComplex`, over a compatible base structure
$`J_0` on both pieces) on the capped plane $`\mathbb{C} \setminus \{0\}`, a cylinder with the
remaining input at $`0` and the output at $`\infty`.

This file proves the interior part of Gromov–Floer compactness for this family over a compact window
$`C \subseteq (4, \infty)` of neck lengths, for a symplectic vector space target $`(V, \omega)`, on
compact windows $`D` of the capped plane, in real coordinates. The capped puncture $`1` is an
interior point of the capped plane, where $`K_L` vanishes and $`J_L` is $`J_0`.

The inputs are:

* the energy bound of the family
  ({name}`TauCeti.SymplecticForm.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le`):
  for $`|H_r| \le B_r`, a solution whose loops in the coordinates of the end at $`0` have limiting
  actions $`a_0` for $`H_0` as $`s \to \infty` and $`a_{\infty}` for $`H_{\infty}` as
  $`s \to -\infty` has Floer energy at most $`a_0 - a_{\infty} + B_1 + (B_0 + B_1 + B_{\infty})`
  over every compact window of the capped plane, for every neck length $`L > 4`;
* the joint smoothness of $`K_L` and $`J_L` in $`L`, the domain point and the target point
  ({name}`TauCeti.Floer.contDiffAt_uncurry_plumbedPerturbation_single_inf_family`,
  {name}`TauCeti.Floer.contMDiffAt_plumbedAlmostComplex_update_inf`), with $`J_L` tamed by
  $`\omega`;
* compactness over a compact parameter window
  ({name}`TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset`).

The main result, in the namespace {name}`TauCeti.SymplecticForm`,
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_capping)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_capping`)
takes any family $`J_L(z, x)` of structures that is $`C^2` jointly in $`(L, z, x)` near
$`C \times D \times K` and tamed by $`\omega` on the capped plane for $`L \in C`. It gives a
threshold $`\delta > 0` such that every sequence of solutions for neck lengths $`L_k \in C`, with
action differences $`a_0 - a_{\infty} \le A` and images of an open $`\Omega \subseteq D` in a
compact $`K \subseteq V`, has a subsequence whose neck lengths converge to some $`L_0 \in C` and
which converges locally uniformly on $`\Omega` off a finite set $`Z` of bubbling points, with
$`\#Z \cdot \delta \le A + B_1 + (B_0 + B_1 + B_{\infty})`.
{forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappingAlmostComplex)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappingAlmostComplex`
applies it to the structures of the capping family.

*The long-neck end.* As $`L \to \infty` the capped plane breaks into the pair of pants and the
inserted negative plane. Let $`\psi_L` be the plumbing chart of the end at $`1`, which carries the
plane into the capped plane. Its pole $`0` goes to the capped puncture $`1`, and the point $`1` of
the plane is filled in as well, since the plane datum vanishes on the pole disc
$`\|w\| \le 2 \exp (2\pi)`. Outside the circle $`s_{\infty} = -L/2` of the end of the plane, the
pullback of $`K_L` along $`\psi_L` is the negative plane datum of $`\operatorname{Hb}(1)`
({name}`TauCeti.Floer.perturbationPullback_realChart_plumbedPerturbation_single_inf`). This region
contains the pole, and it exhausts the plane as $`L \to \infty`. Since $`\psi_L` is holomorphic,
$`u \circ \psi_L` solves the Floer equation of the plane there
({name (full := TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf)}`SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf`),
and its energy over a region is the energy of $`u` over the image
({name (full := TauCeti.SymplecticForm.integral_floerEnergyDensity_image_plumbingMap_single_inf)}`SymplecticForm.integral_floerEnergyDensity_image_plumbingMap_single_inf`).
Hence, for solutions with Floer energy at most $`E` and any neck lengths $`L_k` that are large
enough for a compact window $`D'` of the plane, the maps $`u_k \circ \psi_{L_k}` converge on $`D'`
off finitely many bubbling points, the pole included
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_capping_plane)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_capping_plane`).
Together with the convergence on a truncation of the pair of pants, which is the plumbed case
{name}`TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_plumbedPerturbation`,
this gives one subsequence converging on both pieces
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_capping_longNeck)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_capping_longNeck`).

The regularity of the limits, the bubbles at the points of $`Z`, breaking at the two ends and the
Floer cylinders that break off along the neck are not treated here.

*Manifold targets.* For a target manifold $`M` with a nondegenerate two-form $`\omega`, such as a
closed symplectic manifold, the family is built from the structures
{name}`TauCeti.SmoothTwoForm.Compatible.cappingAlmostComplex` on the tangent bundle. The limiting
actions of loops are not defined on $`M`; their role is played by the change of capped action. Read
a solution $`u` in the coordinates $`(s, t)` of the end at $`0`, with asymptotic loops $`x_0` as
$`s \to \infty` and $`x_{\infty}` as $`s \to -\infty`. In the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`, its Floer energy over every measurable subset of the
capped plane is at most
$`\int (u \circ \varphi_0)^*\omega + \int_0^1 H_0(t, x_0(t))\,dt - \int_0^1 H_{\infty}(t, x_{\infty}(t))\,dt + B_1 + (B_0 + B_1 + B_{\infty})`
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le`),
whose first three terms are the capped action of the input minus that of the output, for caps
related by $`u`. The compactness theorem over a compact parameter window in a symplectic chart
$`\varphi : M \supseteq U \to V`, such as a Darboux chart
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset`,
in the same namespace), then applies to solutions whose images of $`\Omega` stay in a compact subset
$`K` of the chart source
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappingAlmostComplex)}`exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappingAlmostComplex`),
with $`\#Z \cdot \delta` bounded by the change of capped action plus
$`B_1 + (B_0 + B_1 + B_{\infty})`. The Hamiltonians read in the chart are $`C^3` in $`(L, z, y)` by
the smoothness of the family; the structures read in the chart are supplied, as for fixed data, by
any family $`J'_L` with $`d\varphi_x \circ J_L(z, x) = J'_L(z, \varphi(x)) \circ d\varphi_x` that is
$`C^2` in $`(L, z, y)` on an open set containing $`C \times D \times \varphi(K)`. The limit is read
in $`M`: the coordinate maps converge locally uniformly off the bubbling points, and the maps
themselves converge pointwise to a continuous limit with values in $`K`. Covering $`M` by several
charts is not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on capping inputs of the pair of pants.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Hb : Puncture → ℝ → V → ℝ}

/-- *Solutions of the capping family converge off finitely many bubbling points.* Let {lean}`Hb` be
period-one $`C^3` Hamiltonians with {lean}`∀ r t x, |Hb r t x| ≤ Bb r`. Fix compact sets
$`C \subseteq (4, \infty)` of neck lengths, {lean}`D` in the capped plane
$`\mathbb{C} \setminus \{0\}`, in real coordinates, and $`K \subseteq V`. Let $`J_L(z, x)` be a
family of structures that is $`C^2` jointly in the neck length $`L`, the point $`z` and $`x \in V`
on an open set {lean}`W` containing $`C \times D \times K`, and tamed by {lean}`ω` for $`L \in C`
and $`z` in the capped plane. There is a threshold $`\delta > 0` with the following property. Let
$`u_k` be $`C^3` maps on the capped plane solving the Floer equation $`(du - X_{K_{L_k}})^{0,1} = 0`
for the structures $`J_{L_k}(z, u)` and the datum $`K_{L_k}` obtained by plumbing the negative plane
with Hamiltonian $`\operatorname{Hb}(1)` into the input end at $`1` of the pair of pants with
Hamiltonians {lean}`Hb`, along a neck of length $`L_k \in C`. Suppose that in the coordinates
$`(s, t)` of the end at $`0` the actions for $`\operatorname{Hb}(0)` of the loops of $`u_k` tend to
$`a_{0k}` as $`s \to \infty` and their actions for $`\operatorname{Hb}(\infty)` tend to
$`a_{\infty k}` as $`s \to -\infty`, with $`a_{0k} - a_{\infty k} \le A`, and that
$`u_k(\Omega) \subseteq K` for an open $`\Omega \subseteq D`. Then there are a subsequence
$`\varphi`, a limit $`L_0 \in C` of $`L_{\varphi n}`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + \operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`, and a continuous
$`v : \Omega \setminus Z \to K` such that along $`\varphi` every disc about a point of $`Z`
eventually carries Floer energy at least $`\delta`, the differentials are uniformly bounded on every
compact subset of $`\Omega \setminus Z`, and $`u_{\varphi n} \to v` locally uniformly on
$`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_capping
    (ω : SymplecticForm V) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 3 (uncurry (Hb r))) {Bb : Puncture → ℝ}
    (hBb : ∀ r t x, |Hb r t x| ≤ Bb r) {J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V}
    {W : Set (ℝ × ((ℝ × ℝ) × V))} {C : Set ℝ} {D : Set (ℝ × ℝ)} {K : Set V} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2
      (fun p : ℝ × ((ℝ × ℝ) × V) ↦ (J p.1 p.2.1 p.2.2).toLinearMap.toContinuousLinearMap) W)
    (hC : IsCompact C) (hC₄ : C ⊆ Ioi 4) (hD : IsCompact D)
    (hDS : ∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) (hK : IsCompact K)
    (hCDKW : C ×ˢ (D ×ˢ K) ⊆ W)
    (hJt : ∀ L ∈ C, ∀ z, equivRealProdCLM.symm z ≠ 0 → ∀ x, ω.Tames (J L z x)) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃a₀ a_inf : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, L k ∈ C) →
      (∀ k, ContDiffOn ℝ 3 (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (L k) z (u k z))
          (ω.perturbedFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x I)
            (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, Tendsto (fun s ↦ ω.hamiltonianAction (Hb zero)
        (fun t ↦ u k (endChart zero (s, t)))) atTop (𝓝 (a₀ k))) →
      (∀ k, Tendsto (fun s ↦ ω.hamiltonianAction (Hb inf)
        (fun t ↦ u k (endChart zero (s, t)))) atBot (𝓝 (a_inf k))) →
      (∀ k, a₀ k - a_inf k ≤ A) →
      (∀ k, MapsTo (u k) Ω K) →
      ∃ (φ : ℕ → ℕ) (L₀ : ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧ L₀ ∈ C ∧
        Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧ ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + Bb one + ∑ r, Bb r ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
            (equivRealProdCLM.symm z) x I) (u (φ n)) y) ∧
        (∀ C', IsCompact C' → C' ⊆ Ω \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C', ‖fderiv ℝ (u (φ n)) y‖ ≤ M) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) := by
  set S : Set (ℝ × ℝ) := {z | equivRealProdCLM.symm z ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hW' : IsOpen (W ∩ Ioi (4 : ℝ) ×ˢ (S ×ˢ (univ : Set V))) :=
    hW.inter (isOpen_Ioi.prod (hS.prod isOpen_univ))
  -- The capped datum, read in real coordinates, is smooth jointly in the neck length.
  have hKf (v : ℂ) : ContDiffOn ℝ 3 (fun p : ℝ × ((ℝ × ℝ) × V) ↦ plumbedPerturbation
      (Pi.single inf (Hb one)) Hb one p.1 (equivRealProdCLM.symm p.2.1) p.2.2 v)
      (W ∩ Ioi 4 ×ˢ (S ×ˢ univ)) := by
    rintro ⟨L, z, x⟩ ⟨-, hL, hz, -⟩
    exact (contDiffAt_uncurry_plumbedPerturbation_single_inf_family (by simp) hHb hHbs hL
      (eq_endCenter_one_or_of_ne_zero hz) x v).contDiffWithinAt
  obtain ⟨δ, hδ, hconv⟩ := ω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset
    (Ks := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
      (equivRealProdCLM.symm z) x 1)
    (Kt := fun L z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
      (equivRealProdCLM.symm z) x I)
    hW' (hKf 1) (hKf I) (hJ.mono inter_subset_left) hC hD hK
    (subset_inter hCDKW (prod_mono hC₄ (prod_mono hDS (subset_univ K))))
    fun L hL z hz x _ ↦ hJt L hL z (hDS z hz) x
  refine ⟨δ, hδ, fun Ω L u a₀ a_inf A hΩ hΩD hLC hu hfl h₀ hinf hA huK ↦ ?_⟩
  have hΩS : Ω ⊆ S := fun z hz ↦ hDS z (hΩD hz)
  -- The Floer energy density is continuous on the capped plane, hence integrable on `D`.
  have hEc (k : ℕ) : ContinuousOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
        (equivRealProdCLM.symm z) x I) (u k)) S :=
    ω.continuousOn_floerEnergyDensity_plumbedPerturbation_single_inf hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC k)) ((hu k).of_le (by norm_num))
  have hintD (k : ℕ) : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
        (equivRealProdCLM.symm z) x I) (u k)) D :=
    ((hEc k).mono hDS).integrableOn_compact hD
  -- The energy over `Ω` is at most the energy over `D`, hence at most `A + Bb 1 + ∑ r, Bb r`.
  refine hconv hΩ hΩD hLC (fun k ↦ (hu k).mono hΩS) (fun k z hz ↦ hfl k z (hΩS hz)) huK
    (fun k ↦ (hintD k).mono_set hΩD) fun k ↦ ?_
  have hE := setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le ω hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC k)) hBb ((hu k).of_le (by norm_num))
    (fun z hz ↦ hJt _ (hLC k) z hz _) (hfl k) (h₀ k) (hinf k) hD hDS
  refine (ω.setIntegral_floerEnergyDensity_mono_set hΩD hD.isClosed.measurableSet (hintD k)
    (fun z hz ↦ hJt _ (hLC k) z (hDS z hz) _) fun z hz ↦ hfl k z (hDS z hz)).trans ?_
  linarith [hA k]

/-- *Solutions of the capping family converge off finitely many bubbling points*, for the structures
of the capping family. Let {lean}`J₀` be {lean}`ω`-compatible and let $`\operatorname{Jb}(r)(t, x)`
be period-one $`C^2` families of {lean}`ω`-tame structures on the three ends, and let the structures
$`J_L` be obtained by plumbing the negative plane with end structure $`\operatorname{Jb}(1)` into
the input end at $`1` of the pair of pants with end structures {lean}`Jb`, along a neck of length
$`L`, over the base structure {lean}`J₀`. Then the conclusion of
{name}`SymplecticForm.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_capping`
holds for the solutions of the Floer equations of the capping family $`(K_L, J_L)`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappingAlmostComplex
    (ω : SymplecticForm V) {J₀ : AlmostComplexStructure V} (h₀ : ω.Compatible J₀)
    {Jb : Puncture → ℝ → V → AlmostComplexStructure V} (hJb : ∀ r t x, ω.Tames (Jb r t x))
    (hJbp : ∀ r, Periodic (Jb r) 1)
    (hJbs : ∀ r, ContDiff ℝ 2 fun p : ℝ × V ↦ (Jb r p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHb : ∀ r, Periodic (Hb r) 1) (hHbs : ∀ r, ContDiff ℝ 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    {C : Set ℝ} {D : Set (ℝ × ℝ)} {K : Set V} (hC : IsCompact C) (hC₄ : C ⊆ Ioi 4)
    (hD : IsCompact D) (hDS : ∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) (hK : IsCompact K) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃a₀ a_inf : ℕ → ℝ⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, L k ∈ C) →
      (∀ k, ContDiffOn ℝ 3 (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (plumbedAlmostComplex h₀ h₀ (update (fun _ _ _ ↦ J₀) inf (Jb one)) Jb
            (tames_update_inf h₀.tames (hJb one)) hJb one (L k) (equivRealProdCLM.symm z)
            (u k z))
          (ω.perturbedFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x I)
            (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, Tendsto (fun s ↦ ω.hamiltonianAction (Hb zero)
        (fun t ↦ u k (endChart zero (s, t)))) atTop (𝓝 (a₀ k))) →
      (∀ k, Tendsto (fun s ↦ ω.hamiltonianAction (Hb inf)
        (fun t ↦ u k (endChart zero (s, t)))) atBot (𝓝 (a_inf k))) →
      (∀ k, a₀ k - a_inf k ≤ A) →
      (∀ k, MapsTo (u k) Ω K) →
      ∃ (φ : ℕ → ℕ) (L₀ : ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧ L₀ ∈ C ∧
        Tendsto (fun n ↦ L (φ n)) atTop (𝓝 L₀) ∧ ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + Bb one + ∑ r, Bb r ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (φ n))
            (equivRealProdCLM.symm z) x I) (u (φ n)) y) ∧
        (∀ C', IsCompact C' → C' ⊆ Ω \ ↑Z →
          ∃ M, ∀ n, ∀ y ∈ C', ‖fderiv ℝ (u (φ n)) y‖ ≤ M) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) := by
  refine ω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_capping hHb hHbs
    hBb (J := fun L z x ↦ plumbedAlmostComplex h₀ h₀ (update (fun _ _ _ ↦ J₀) inf (Jb one)) Jb
      (tames_update_inf h₀.tames (hJb one)) hJb one L (equivRealProdCLM.symm z) x)
    (isOpen_Ioi.prod ((isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const).prod
      isOpen_univ)) ?_ hC hC₄ hD hDS hK (prod_mono hC₄ (prod_mono hDS (subset_univ K)))
    fun _ _ _ _ _ ↦ tames_plumbedAlmostComplex h₀ h₀ _ _
  -- The structures of the family, read in real coordinates, are smooth jointly in the neck length.
  rintro ⟨L, z, x⟩ ⟨hL, hz, -⟩
  have hfam := contMDiffAt_plumbedAlmostComplex_update_inf h₀ (n := 2) (q := one)
    (hJa := tames_update_inf h₀.tames (hJb one)) (hJb := hJb) (by simp) hJbp
    (fun r ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hJbs r).contMDiff) hL
    (eq_endCenter_one_or_of_ne_zero hz) x
  exact (hfam.comp (L, z, x)
    contMDiff_prodMap_id_prodMap_equivRealProdCLM_symm.contMDiffAt).contDiffAt.contDiffWithinAt

/-! ### The long-neck end of the capping family -/

section LongNeck

open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart realChart_injective)
open scoped NNReal Real
open TauCeti.MeasureTheory

/-- *The plane piece at the long-neck end of the capping family.* Let {lean}`Hb` be period-one
$`C^3` Hamiltonians, and let $`K_L` be the capping datum obtained by plumbing the negative plane
with Hamiltonian $`\operatorname{Hb}(1)` into the input end at $`1` of the pair of pants with
Hamiltonians {lean}`Hb`, along a neck of length $`L`; let $`\psi_L` be the plumbing chart, from the
plane into the capped plane $`\mathbb{C} \setminus \{0\}`. Fix a compact window {lean}`D'` of the
plane inside the disc $`\|w\| \le 2 \exp(2\pi\rho)`, a compact $`K \subseteq V` and a $`C^2` family
{lean}`J'` of structures on the plane, tamed by {lean}`ω` on $`D' \times K`. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be $`C^3` solutions on the capped plane of the
Floer equation of $`K_{L_k}`, for structures $`J_k`, with Floer energy at most $`E` and neck lengths
$`L_k > 4` with $`L_k \ge 2\rho`, and let $`\Omega' \subseteq D'` be open, with
$`J_k \circ \psi_{L_k} = J'` and $`u_k(\psi_{L_k}(\Omega')) \subseteq K` there. Then the maps
$`u_k \circ \psi_{L_k}`, which solve the Floer equation of the negative plane datum of
$`\operatorname{Hb}(1)`, have a subsequence which converges locally uniformly on $`\Omega'` off a
finite set $`Z'` of bubbling points, with $`\#Z' \cdot \delta \le E`, every disc about a point of
$`Z'` eventually carrying energy at least $`\delta`, and differentials uniformly bounded on every
compact subset of $`\Omega' \setminus Z'`. The window {lean}`D'` may contain the pole $`0` of the
plane and the point $`1`, where the capping fills in the punctures of the inserted piece. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_capping_plane
    (ω : SymplecticForm V) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 3 (uncurry (Hb r))) {ρ : ℝ}
    {D' : Set (ℝ × ℝ)} (hD' : IsCompact D')
    (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {K : Set V} (hK : IsCompact K) {J' : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ' : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ't : ∀ w ∈ D', ∀ x ∈ K, ω.Tames (J' w x)) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → V⦄
      ⦃Jk : ℕ → ℝ × ℝ → V → AlmostComplexStructure V⦄ ⦃E : ℝ≥0⦄,
      IsOpen Ω' → Ω' ⊆ D' → (∀ k, 4 < L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContDiffOn ℝ 3 (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x I)
            (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (one.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x I) (u k) z) ≤ E) →
      (∀ k, MapsTo (u k ∘ realChart (one.plumbingMap (L k))) Ω' K) →
      ∃ (φ : ℕ → ℕ) (Z' : Finset (ℝ × ℝ)) (v' : ℝ × ℝ → V), StrictMono φ ∧
        ↑Z' ⊆ Ω' ∧ Z'.card * δ ≤ E ∧
        (∀ z ∈ Z', ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω', ω.floerEnergyDensity
          (fun z x ↦ negativePlanePerturbation (Hb one) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ negativePlanePerturbation (Hb one) (equivRealProdCLM.symm z) x I)
          (u (φ n) ∘ realChart (one.plumbingMap (L (φ n)))) y) ∧
        (∀ C', IsCompact C' → C' ⊆ Ω' \ ↑Z' → ∃ M, ∀ n, ∀ y ∈ C',
          ‖fderiv ℝ (u (φ n) ∘ realChart (one.plumbingMap (L (φ n)))) y‖ ≤ M) ∧
        ContinuousOn v' (Ω' \ ↑Z') ∧ MapsTo v' (Ω' \ ↑Z') K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n) ∘ realChart (one.plumbingMap (L (φ n)))) v'
          atTop (Ω' \ ↑Z') := by
  -- The plane datum is smooth on the whole plane, including the pole.
  have hKp (v : ℂ) : ContDiffOn ℝ 3
      (uncurry fun z x ↦ negativePlanePerturbation (Hb one) (equivRealProdCLM.symm z) x v) univ :=
    (contDiff_negativePlanePerturbation_apply (hHb one) (hHbs one) v).contDiffOn
  obtain ⟨δ, hδ, hconv⟩ := ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset
    isOpen_univ (hKp 1) (hKp I) hJ'.contDiffOn hD' hK (subset_univ _) hJ't
  refine ⟨δ, hδ, fun Ω' L u Jk E hΩ' hΩ'D hL4 hLρ hu hfl hJΩ' hE huK' ↦ ?_⟩
  set P : Set (ℝ × ℝ) := {z | equivRealProdCLM.symm z ≠ 0}
  set ψ : ℕ → ℝ × ℝ → ℝ × ℝ := fun k ↦ realChart (one.plumbingMap (L k))
  have hψs (k : ℕ) : ContDiff ℝ 3 (ψ k) := contDiff_realChart_plumbingMap one (L k)
  -- The window `D'` lies outside the circle `s_∞ = -Lₖ/2`, and `ψₖ` carries it into `ℂ ∖ {0}`.
  have hwL (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D') :
      inf.endSign * (inf.endCoord (equivRealProdCLM.symm w)).re ≤ L k / 2 :=
    endSign_mul_re_endCoord_inf_le (by linarith [hL4 k]) (hLρ k) (hD'ρ w hw)
  have hψP (k : ℕ) {w : ℝ × ℝ} (hw : w ∈ D') : ψ k w ∈ P := by
    simp only [P, ψ, mem_ofPred_eq, equivRealProdCLM_symm_realChart]
    exact plumbingMap_ne_zero_of_endSign_mul_re_endCoord_le (by linarith [hL4 k]) (hwL k hw)
  have hPo : IsOpen P := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  refine hconv hΩ' hΩ'D (fun k ↦ (hu k).comp (hψs k).contDiffOn fun _ hw ↦ hψP k (hΩ'D hw))
    (fun k w hw ↦ ?_) huK' (fun k ↦ ?_) fun k ↦ ?_
  · -- `uₖ ∘ ψₖ` solves the Floer equation of the plane datum.
    have h := hfl k (ψ k w) (hψP k (hΩ'D hw))
    rw [hJΩ' k w hw] at h
    exact ω.isComplexLinearMap_perturbedFDeriv_comp_realChart_plumbingMap_single_inf (by simp) hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k) (hwL k (hΩ'D hw))
      (((hu k).differentiableOn (by norm_num)).differentiableAt (hPo.mem_nhds (hψP k (hΩ'D hw))))
      h
  · -- Its energy density is continuous on a neighbourhood of `D'`, hence integrable on `Ω'`.
    refine (((ω.continuousOn_floerEnergyDensity (hPo.preimage (hψs k).continuous)
      (((hu k).comp (hψs k).contDiffOn fun _ hw ↦ hw).of_le (by norm_num))
      (((hKp 1).mono (subset_univ _)).of_le (by norm_num))
      (((hKp I).mono (subset_univ _)).of_le (by norm_num))).mono
        fun w hw ↦ hψP k hw).integrableOn_compact hD').mono_set hΩ'D
  · -- Its energy over `Ω'` is the energy of `uₖ` over `ψₖ(Ω')`, at most `E`.
    rw [← ω.integral_floerEnergyDensity_image_plumbingMap_single_inf (by simp) hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (hL4 k) hΩ'.measurableSet
      (fun w hw ↦ hwL k (hΩ'D hw)) (((hu k).differentiableOn (by norm_num)).mono
        fun z hz ↦ hz.elim
          (fun h ↦ by simp only [P, mem_ofPred_eq, h, endCenter_one]; exact one_ne_zero) And.left)]
    exact (ENNReal.ofReal_le_ofReal_iff E.coe_nonneg).1 (ofReal_integral_le_lintegral_ofReal.trans
      ((setLIntegral_le_lintegral _ _).trans ((hE k).trans_eq ENNReal.ofReal_coe_nnreal.symm)))

/-- *Compactness at the long-neck end of the capping family.* In the setting of
{name}`SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_capping_plane`,
fix moreover a truncation $`S_R` of the pair of pants and a $`C^2` family {lean}`J` of structures on
it, tamed by {lean}`ω` on $`S_R \times K`. There is a threshold $`\delta > 0` with the following
property. Let $`u_k` be as there, with also $`L_k \ge 2R + 2`, and let $`\Omega \subseteq S_R` be
open with $`J_k = J` and $`u_k(\Omega) \subseteq K` there. Then along a single subsequence $`u_k`
converges locally uniformly on $`\Omega` off a finite set $`Z`, and $`u_k \circ \psi_{L_k}`
converges locally uniformly on $`\Omega'` off a finite set $`Z'`, with $`\#Z \cdot \delta \le E` and
$`\#Z' \cdot \delta \le E`. As the necks stretch, the capping family thus converges on the pair of
pants and on the inserted plane, including its pole. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_capping_longNeck
    (ω : SymplecticForm V) (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContDiff ℝ 3 (uncurry (Hb r))) (R : ℝ) {ρ : ℝ}
    {D' : Set (ℝ × ℝ)} (hD' : IsCompact D')
    (hD'ρ : ∀ w ∈ D', ‖equivRealProdCLM.symm w‖ ≤ 2 * Real.exp (2 * π * ρ))
    {K : Set V} (hK : IsCompact K) {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ equivRealProdCLM.symm ⁻¹' truncation R, ∀ x ∈ K, ω.Tames (J z x))
    (hJ' : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ't : ∀ w ∈ D', ∀ x ∈ K, ω.Tames (J' w x)) :
    ∃ δ > (0 : ℝ), ∀ ⦃Ω Ω' : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → V⦄
      ⦃Jk : ℕ → ℝ × ℝ → V → AlmostComplexStructure V⦄ ⦃E : ℝ≥0⦄,
      IsOpen Ω → Ω ⊆ equivRealProdCLM.symm ⁻¹' truncation R → IsOpen Ω' → Ω' ⊆ D' →
      (∀ k, 4 < L k) → (∀ k, 2 * R + 2 ≤ L k) → (∀ k, 2 * ρ ≤ L k) →
      (∀ k, ContDiffOn ℝ 3 (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jk k z (u k z))
          (ω.perturbedFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x I)
            (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, ∀ z ∈ Ω, Jk k z = J z) →
      (∀ k, ∀ w ∈ Ω', Jk k (realChart (one.plumbingMap (L k)) w) = J' w) →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x I) (u k) z) ≤ E) →
      (∀ k, MapsTo (u k) Ω K) →
      (∀ k, MapsTo (u k ∘ realChart (one.plumbingMap (L k))) Ω' K) →
      ∃ (φ : ℕ → ℕ) (Z Z' : Finset (ℝ × ℝ)) (v v' : ℝ × ℝ → V), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧ ↑Z' ⊆ Ω' ∧ Z'.card * δ ≤ E ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) ∧
        ContinuousOn v' (Ω' \ ↑Z') ∧ MapsTo v' (Ω' \ ↑Z') K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n) ∘ realChart (one.plumbingMap (L (φ n)))) v'
          atTop (Ω' \ ↑Z') := by
  -- On the receiving pair of pants, the plumbed theorem applies with no inserted window.
  obtain ⟨δ₁, hδ₁, hconv₁⟩ :=
    ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_plumbedPerturbation
      (Ha := Pi.single inf (Hb one)) (q := one) (by simp) (fun r ↦ (hHb one).piSingle_apply inf r)
      hHb (fun r ↦ (hHbs one).uncurry_piSingle_apply inf r) hHbs (by simp) R hK hJ hJt hJ hJt
  obtain ⟨δ₂, hδ₂, hconv₂⟩ :=
    ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_capping_plane hHb hHbs hD' hD'ρ
      hK hJ' hJ't
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Ω Ω' L u Jk E hΩ hΩT hΩ' hΩ'D hL4 hLR hLρ hu hfl hJΩ
    hJΩ' hE huK huK' ↦ ?_⟩
  obtain ⟨φ, Z, -, v, -, hφ, hZΩ, hZE, -, -, hvc, hvK, hlim, -⟩ := hconv₁ hΩ hΩT isOpen_empty
    (empty_subset _) hL4 hLR (fun k ↦ (hu k).mono fun _ hz ↦ hz.1.1)
    (fun k z hz ↦ hfl k z hz.1.1) hJΩ (fun _ _ h ↦ h.elim) hE huK fun _ ↦ mapsTo_empty _ _
  -- On the inserted plane, along the same subsequence.
  obtain ⟨φ', Z', v', hφ', hZΩ', hZE', -, -, hvc', hvK', hlim'⟩ := hconv₂ hΩ' hΩ'D
    (fun n ↦ hL4 (φ n)) (fun n ↦ hLρ (φ n)) (fun n ↦ hu (φ n)) (fun n ↦ hfl (φ n))
    (fun n ↦ hJΩ' (φ n)) (fun n ↦ hE (φ n)) fun n ↦ huK' (φ n)
  refine ⟨φ ∘ φ', Z, Z', v, v', hφ.comp hφ', hZΩ,
    (mul_le_mul_of_nonneg_left (min_le_left δ₁ δ₂) (Nat.cast_nonneg _)).trans hZE, hZΩ',
    (mul_le_mul_of_nonneg_left (min_le_right δ₁ δ₂) (Nat.cast_nonneg _)).trans hZE', hvc, hvK,
    hlim.comp_tendsto hφ'.tendsto_atTop, hvc', hvK', hlim'⟩

end LongNeck

end TauCeti.SymplecticForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V} {Hb : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {Jb : Puncture → ℝ → SmoothAlmostComplexStructure I M}

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] [FiniteDimensional ℝ V] in
/-- The capping datum read in a chart {lean}`φ` of the target is $`C^3` jointly in the neck length
$`L > 4`, the point $`z` of the capped plane and the chart coordinate $`y`: it is the smooth datum
on $`\mathbb{R} \times (\mathbb{C} \times M)` composed with
$`(L, z, y) \mapsto (L, (z, \varphi^{-1} y))`. -/
private theorem contDiffOn_plumbedPerturbation_single_inf_symm (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (w : ℂ) :
    ContDiffOn ℝ 3 (fun q : ℝ × ((ℝ × ℝ) × V) ↦
      plumbedPerturbation (Pi.single inf (Hb one)) Hb one q.1 (equivRealProdCLM.symm q.2.1)
        (φ.symm q.2.2) w) (Ioi 4 ×ˢ ({z | equivRealProdCLM.symm z ≠ 0} ×ˢ φ.target)) := by
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × ((ℝ × ℝ) × V)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod I)) 3
      (fun q : ℝ × ((ℝ × ℝ) × V) ↦ (q.1, (equivRealProdCLM.symm q.2.1, φ.symm q.2.2)))
      (univ ×ˢ (univ ×ˢ φ.target)) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((equivRealProdCLM.symm.contDiff.comp (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
        |>.prodMk ((φ.symm.contMDiffOn.of_le (WithTop.coe_le_coe.2 le_top)).comp
          (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn fun _ hq ↦ hq.2.2))
  rintro ⟨l, z, y⟩ ⟨hl, hz, hy⟩
  have hK := contMDiffAt_plumbedPerturbation_single_inf_family (n := 3) (q := one) (by simp) hHb
    hHbs hl (eq_endCenter_one_or_of_ne_zero hz) (φ.symm y)
  exact contMDiffWithinAt_iff_contDiffWithinAt.1 ((hK.comp_contMDiffWithinAt (l, z, y)
    ((hg (l, z, y) ⟨trivial, trivial, hy⟩).mono (prod_mono (subset_univ _)
      (prod_mono (subset_univ _) subset_rfl)))).clm_apply contMDiffWithinAt_const)

/-- *Solutions of the capping family in a symplectic chart of a manifold converge off finitely many
bubbling points.* Let {lean}`ω` be a nondegenerate two-form on {lean}`M`, let {lean}`Hb` be
period-one $`C^3` Hamiltonians with {lean}`∀ r t x, |Hb r t x| ≤ Bb r`, let {lean}`J₀` be
{lean}`ω`-compatible and let $`\operatorname{Jb}(r, t)` be {lean}`ω`-tame end structures. The
structures $`J_L` of the capping family plumb the negative plane with end structure
$`\operatorname{Jb}(1)` into the input end at $`1` of the pair of pants with end structures
{lean}`Jb`, along a neck of length $`L`, over the base structure {lean}`J₀`. Let {lean}`φ` be a
smooth partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V` pulling the symplectic
form {lean}`ω₀` back to {lean}`ω` on a compact set {lean}`K ⊆ φ.source`, such as a Darboux chart,
and let $`J'_L(z, y)` be the structures $`J_L` read in the chart,
$`d\varphi_x \circ J_L(z, x) = J'_L(z, \varphi(x)) \circ d\varphi_x` for $`L \in C`, $`z \in D` and
$`x \in K`, and $`C^2` jointly in $`(L, z, y)` on an open set {lean}`W` containing
$`C \times D \times \varphi(K)`, where $`C \subseteq (4, \infty)` is a compact window of neck
lengths and {lean}`D` is a compact subset of the capped plane $`\mathbb{C} \setminus \{0\}`, in real
coordinates. There is a threshold $`\delta > 0` with the following property.

Let $`u_k` be $`C^3` maps on the capped plane into {lean}`M` solving the Floer equation
$`(du - X_{K_{L_k}})^{0,1} = 0` there for the structures $`J_{L_k}(z, u)` and the datum $`K_{L_k}`
obtained by plumbing the negative plane with Hamiltonian $`\operatorname{Hb}(1)` into the input end
at $`1` of the pair of pants with Hamiltonians {lean}`Hb`, with $`L_k \in C`. Read $`u_k` in the
coordinates $`(s, t)` of the end at $`0`, and suppose that its loops converge pointwise to $`x_{0k}`
as $`s \to \infty` and to $`x_{\mathrm{inf}\,k}` as $`s \to -\infty`, that its area density in these
coordinates is integrable over the strip $`\mathbb{R} \times [0, 1]`, that the change of capped
action
$`\int (u_k \circ \varphi_0)^*\omega + \int_0^1 \operatorname{Hb}(0)(t, x_{0k}(t))\,dt - \int_0^1 \operatorname{Hb}(\infty)(t, x_{\mathrm{inf}\,k}(t))\,dt`
is at most $`A`, and that $`u_k(\Omega) \subseteq K` for an open $`\Omega \subseteq D`. Then there
are a subsequence $`\psi`, a limit $`L_0 \in C` of $`L_{\psi n}`, a finite set $`Z \subseteq \Omega`
with $`\#Z \cdot \delta \le A + \operatorname{Bb}(1) + \sum_r \operatorname{Bb}(r)`, and a map $`v`,
continuous on $`\Omega \setminus Z` with values in {lean}`K`, such that along $`\psi` every disc
about a point of $`Z` eventually carries Floer energy at least $`\delta`, the differentials of the
coordinate maps $`\varphi \circ u_{\psi n}` are uniformly bounded on every compact subset of
$`\Omega \setminus Z`, the coordinate maps converge to $`\varphi \circ v` locally uniformly on
$`\Omega \setminus Z`, and $`u_{\psi n} \to v` pointwise on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset_cappingAlmostComplex
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJb : ∀ r t, ω.Tames (Jb r t))
    (hHb : ∀ r, Periodic (Hb r) 1)
    (hHbs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    {Bb : Puncture → ℝ} (hBb : ∀ r t x, |Hb r t x| ≤ Bb r)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {J' : ℝ → ℝ × ℝ → V → AlmostComplexStructure V} {C : Set ℝ} {D : Set (ℝ × ℝ)} {K : Set M}
    (hφ : ∀ x ∈ K, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJJ' : ∀ L ∈ C, ∀ z ∈ D, ∀ x ∈ K, IsComplexLinearMap
      ((h₀.cappingAlmostComplex Jb hJb one L (equivRealProdCLM.symm z)).almostComplexStructureAt x)
      (J' L z (φ x)) (mvfderiv I φ x).toLinearMap)
    {W : Set (ℝ × ((ℝ × ℝ) × V))} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun q : ℝ × ((ℝ × ℝ) × V) ↦ (J' q.1 q.2.1 q.2.2).toLinearMap.toContinuousLinearMap) W)
    (hC : IsCompact C) (hC₄ : C ⊆ Ioi 4) (hD : IsCompact D)
    (hDS : ∀ z ∈ D, equivRealProdCLM.symm z ≠ 0) (hK : IsCompact K) (hKφ : K ⊆ φ.source)
    (hCDKW : C ×ˢ (D ×ˢ (φ '' K)) ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x₀ x_inf : ℕ → ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, L k ∈ C) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappingAlmostComplex Jb hJb one (L k)
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atTop (𝓝 (x₀ k t))) →
      (∀ k t, Tendsto (fun s ↦ u k (endChart zero (s, t))) atBot (𝓝 (x_inf k t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ))
        (univ ×ˢ Icc 0 1)) →
      (∀ k, (∫ z in univ ×ˢ Icc 0 1, (SmoothBundleForm.eval₂ ω ((u k ∘ endChart zero) z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k ∘ endChart zero) z stdComplexLineImag) : ℝ)) +
        (∫ t in 0..1, Hb zero t (x₀ k t)) - (∫ t in 0..1, Hb inf t (x_inf k t)) ≤ A) →
      (∀ k, MapsTo (u k) Ω K) →
      ∃ (ψ : ℕ → ℕ) (L₀ : ℝ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧ L₀ ∈ C ∧
        Tendsto (fun n ↦ L (ψ n)) atTop (𝓝 L₀) ∧ ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + Bb one + ∑ r, Bb r ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (ψ n))
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L (ψ n))
            (equivRealProdCLM.symm z) x Complex.I) (u (ψ n)) y) ∧
        (∀ L', IsCompact L' → L' ⊆ Ω \ ↑Z →
          ∃ M', ∀ n, ∀ y ∈ L', ‖fderiv ℝ (φ ∘ u (ψ n)) y‖ ≤ M') ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ φ ∘ u (ψ n)) (φ ∘ v) atTop (Ω \ ↑Z) ∧
        ∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (ψ n) y) atTop (𝓝 (v y)) := by
  set S : Set (ℝ × ℝ) := {z | equivRealProdCLM.symm z ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hJt (l : ℝ) (w : ℂ) (x : M) : (hω.symplecticFormAt x).Tames
      ((h₀.cappingAlmostComplex Jb hJb one l w).almostComplexStructureAt x) :=
    hω.tames_iff.1 (h₀.tames_cappingAlmostComplex Jb hJb w) x
  set W' : Set (ℝ × ((ℝ × ℝ) × V)) := W ∩ Ioi 4 ×ˢ (S ×ˢ φ.target)
  have hW' : IsOpen W' := hW.inter (isOpen_Ioi.prod (hS.prod φ.open_target))
  have hCDKW' : C ×ˢ (D ×ˢ (φ '' K)) ⊆ W' := by
    intro q hq
    obtain ⟨x, hx, hxq⟩ := hq.2.2
    exact ⟨hCDKW hq, hC₄ hq.1, hDS _ hq.2.1, hxq ▸ φ.toPartialEquiv.map_source (hKφ hx)⟩
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset
    φ (Ks := fun l z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one l
      (equivRealProdCLM.symm z) x 1)
    (Kt := fun l z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one l
      (equivRealProdCLM.symm z) x Complex.I)
    (J := fun l z x ↦
      (h₀.cappingAlmostComplex Jb hJb one l (equivRealProdCLM.symm z)).almostComplexStructureAt x)
    hφ hJJ' hW' ((contDiffOn_plumbedPerturbation_single_inf_symm hHb hHbs φ 1).mono
      inter_subset_right)
    ((contDiffOn_plumbedPerturbation_single_inf_symm hHb hHbs φ Complex.I).mono inter_subset_right)
    (hJ'.mono inter_subset_left) hC hD hK hKφ hCDKW' fun l _ z _ x _ ↦ hJt l _ x
  refine ⟨δ, hδ, fun Ω L u x₀ x_inf A hΩ hΩD hLC hu hfl hx₀ hx_inf hA hAc huK ↦ ?_⟩
  have hΩS : ∀ z ∈ Ω, equivRealProdCLM.symm z ≠ 0 := fun z hz ↦ hDS z (hΩD hz)
  -- The Floer energy over `Ω` is at most the change of capped action plus the curvature
  -- allowance `Bb 1 + ∑ r, Bb r`.
  refine hconv hΩ hΩD hLC (fun k ↦ (hu k).mono hΩS) (fun k z hz ↦ hfl k z (hΩS z hz)) huK
    (fun k ↦ ω.integrableOn_floerEnergyDensity_plumbedPerturbation_single_inf hHb
      (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC k)) hΩ.measurableSet hΩS
      (fun z hz ↦ ((hu k).contMDiffAt (hS.mem_nhds (hΩS z hz))).mdifferentiableAt (by norm_num))
      (hω.integrableOn_floerEnergyDensity_cappedCylinderComponent_comp_endChart hHb
        (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC k)) hBb ((hu k).of_le (by norm_num))
        (fun z _ ↦ hJt _ _ _) (hfl k) (hA k))) fun k ↦ ?_
  have hEk := hω.setIntegral_floerEnergyDensity_plumbedPerturbation_single_inf_le hHb
    (fun r ↦ (hHbs r).of_le (by norm_num)) (hC₄ (hLC k)) hBb ((hu k).of_le (by norm_num))
    (fun z _ ↦ hJt _ _ _) (hfl k) (hx₀ k) (hx_inf k) (hA k) hΩ.measurableSet hΩS
  linarith [hAc k]

end TauCeti.SmoothTwoForm.IsNondegenerate
