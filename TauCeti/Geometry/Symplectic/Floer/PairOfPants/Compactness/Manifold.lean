/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic
import TauCeti.Order.Interval.Set.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of pairs of pants in a symplectic chart of a manifold

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M`, such as a closed
symplectic manifold, and let $`K` be the pair-of-pants perturbation
{name}`TauCeti.Floer.pairOfPantsPerturbation` of period-one $`C^3` Hamiltonians $`H_q` with
$`|H_q| \le B_q` on the three ends of $`S = \mathbb{C} \setminus \{0, 1\}`. This file proves the
interior part of Gromov–Floer compactness for solutions $`u : S \to M` of $`(du - X_K)^{0,1} = 0`,
on a part of the domain whose image stays in a compact subset of the source of a symplectic chart
$`\varphi : M \supseteq U \to V`. It is the manifold-target counterpart of the vector-space theorem
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPantsPerturbation)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPantsPerturbation`
in the namespace {name}`TauCeti.SymplecticForm`.

Two inputs combine.

* *The energy bound.* For a solution $`u` with asymptotic loops $`x_q` at the ends and integrable
  area density, the energy density is integrable
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.integrableOn_floerEnergyDensity_pairOfPantsPerturbation`),
  and the energy identity on the pair of pants
  ({name}`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_pairOfPantsPerturbation`)
  bounds the energy over $`S` by its topological part
  $`\int_S u^*\omega + \sum_q \pm\int_0^1 H_q(t, x_q(t))\,dt` plus $`B_0 + B_1 + B_{\infty}`. Since
  the energy density of a solution is nonnegative where the structures are tamed, this bounds the
  energy over every part of $`S`.
* *Compactness in a symplectic chart.* Read in the chart, the perturbation has the Hamiltonians
  $`K(z, \varphi^{-1} y)`, which are $`C^3` on $`S \times \varphi(U)`
  ({forward}`TauCeti.Floer.contDiffOn_pairOfPantsPerturbation_comp_symm`). The compactness theorem
  for Floer solutions of bounded energy in a symplectic chart,
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset`
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`, then applies.

The main result, in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`, is
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPantsPerturbation)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPantsPerturbation`.
It fixes compact sets $`D \subseteq S` and $`C \subseteq U`, and gives a threshold $`\delta > 0`.
For every open $`\Omega \subseteq D` and every sequence of solutions with topological energy at most
$`A` and image of $`\Omega` in $`C`, a subsequence converges off a finite set $`Z \subseteq \Omega`
of bubbling points with $`\#Z \cdot \delta \le A + B_0 + B_1 + B_{\infty}`: the coordinate maps
$`\varphi \circ u` converge locally uniformly on $`\Omega \setminus Z`, with locally bounded
derivatives, the maps converge pointwise in $`M`, and every disc about a point of $`Z` eventually
carries energy at least $`\delta`.

Its first step, also in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`, is
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPants_of_setIntegral_le)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPants_of_setIntegral_le`:
the same conclusion with $`\#Z \cdot \delta \le A` for solutions on $`\Omega` alone whose energy
over $`\Omega` is at most $`A`, for structures tamed only over $`D \times C`. It serves pieces of
other domains, such as the two pairs of pants of a plumbed four-punctured sphere, where the energy
bound comes from elsewhere.

*Along the ends.* Breaking along an end $`q` concerns windows that move off to the puncture: a
sequence of solutions $`u_k` is read at heights $`R_k` through the translated ends
$`v_k(z) = u_k(\varphi'_q(z + (R_k, 0)))` of the positive end chart
{name}`TauCeti.Floer.positiveEndChart`. For a perturbation $`K` equal to $`H_q(t) dt` beyond a
height $`T_0` on the end $`q`, and structures $`J` equal to $`J_q(t, x)` on the end $`q` beyond
$`T_0`, every translated end solves the same cylindrical Floer equation for the datum $`H'_q(t) dt`
of the positive end, whatever the height
({name}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add`), with
energy over a window of angular width one at most the energy of $`u_k`
({name}`TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le`). The
compactness theorem in a symplectic chart therefore applies to the $`v_k` on a fixed window
$`D \subseteq (\max T_0 0, \infty) \times (t_0, t_0 + 1)`, with a threshold $`\delta` that does not
depend on the heights
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_positiveEndChart`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). It is the manifold-target
counterpart of
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_positiveEndChart`
in the namespace {name}`TauCeti.SymplecticForm`. When $`R_k \to \infty` the limits of the $`v_k` are
the Floer cylinders that break off at the end $`q`. For smooth solutions the coordinate maps
converge in $`C^1`, and the limit is a $`C^1` solution of the Floer equation of the positive end
with energy at most $`E`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_comp_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_comp_positiveEndChart`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`), by the $`C^1` compactness theorem
in a symplectic chart.

When the image of the whole positive end chart lies in the domain of a smooth solution, its reading
$`u \circ \varphi'_q` is a Floer half-cylinder of the datum $`H'_q(t) dt` beyond the height where
the datum and the structures are cylindrical, with energy over the half-strip beyond that height at
most the energy of $`u`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart)}`contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart`
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). These are the hypotheses of the
breaking of Floer half-cylinders,
{module -checked}`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`.

For compactness on the whole of $`S`, the interiors of the truncations $`S_{(L_k - 2)/2}` exhaust
$`S` as $`L_k \to \infty` ({forward}`TauCeti.Floer.exhaustion_interior_truncation`).

Here the image of $`\Omega`, or of the translated window, is assumed to stay in one chart. On a
closed manifold this assumption is removed in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Closed`. The bubbles at
the points of $`Z` and the assembly of the levels at the ends into a broken configuration are not
treated here.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 8.1 (the energy of solutions of the
  inhomogeneous equation).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [NormedAddCommGroup V]
  {H : Puncture → ℝ → M → ℝ}

namespace Floer

variable [NormedSpace ℝ V]

/-- *The perturbation read in a chart is smooth.* For period-one Hamiltonians which are $`C^n` on
$`\mathbb{R} \times M` and a $`C^n` partial diffeomorphism {lean}`φ` from {lean}`M` to a normed
space {lean}`V`, each component $`K(z, \varphi^{-1} y)(v)` of the pair-of-pants perturbation read in
the chart is $`C^n` jointly in the real coordinates $`z` of $`S = \mathbb{C} \setminus \{0, 1\}` and
the chart coordinate $`y` in the target of {lean}`φ`. -/
theorem contDiffOn_pairOfPantsPerturbation_comp_symm {n : ℕ∞} {m : WithTop ℕ∞}
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q)))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V m) (hnm : (n : WithTop ℕ∞) ≤ m) (v : ℂ) :
    ContDiffOn ℝ n (fun p : (ℝ × ℝ) × V ↦
        pairOfPantsPerturbation H (equivRealProdCLM.symm p.1) (φ.symm p.2) v)
      (thricePuncturedSphereReal ×ˢ φ.target) := by
  refine φ.contDiffOn_comp_symm_of_contMDiffOn
    (K := fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x v)
    isOpen_thricePuncturedSphereReal ?_ hnm
  rintro ⟨z, x⟩ ⟨hz, -⟩
  exact (contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x v).contMDiffWithinAt

/-- *The end Hamiltonian read in a chart is smooth.* For a period-one Hamiltonian $`H_q` which is
$`C^n` on $`\mathbb{R} \times M` and a $`C^n` partial diffeomorphism {lean}`φ` from {lean}`M` to a
normed space {lean}`V`, the Hamiltonian $`H'_q(t, \varphi^{-1} y)` of the positive end {lean}`q`
read in the chart is $`C^n` jointly in the time $`t` and the chart coordinate $`y` in the target of
{lean}`φ`. -/
theorem contDiffOn_positiveEndHamiltonian_comp_symm {n : ℕ∞} {m : WithTop ℕ∞} {q : Puncture}
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) n (uncurry (H q)))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V m) (hnm : (n : WithTop ℕ∞) ≤ m) :
    ContDiffOn ℝ n (fun p : ℝ × V ↦ positiveEndHamiltonian H q p.1 (φ.symm p.2))
      (univ ×ˢ φ.target) :=
  φ.contDiffOn_comp_symm_of_contMDiffOn (K := positiveEndHamiltonian H q) isOpen_univ
    (contMDiff_uncurry_positiveEndHamiltonian hHs).contMDiffOn hnm

/-- *The end datum read in a chart.* Read in a chart {lean}`φ`, the cylindrical datum $`H'_q(t) dt`
of the positive end {lean}`q` is $`C^3`, and the structures $`J'_q(\pm t)` are $`C^2`, on an open
set containing $`D \times \varphi(C)`, when $`J'_q` is $`C^2` on an open set containing
$`\mathbb{R} \times \varphi(C)`. -/
private theorem exists_isOpen_and_contDiffOn_positiveEndHamiltonian_comp_symm
    [FiniteDimensional ℝ V] {q : Puncture}
    (hHq : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) {Jq' : ℝ → V → AlmostComplexStructure V}
    {W : Set (ℝ × V)} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Jq' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    {D : Set (ℝ × ℝ)} {C : Set M} (hCφ : C ⊆ φ.source) (hCW : univ ×ˢ (φ '' C) ⊆ W) :
    ∃ Wc : Set ((ℝ × ℝ) × V), IsOpen Wc ∧ D ×ˢ (φ '' C) ⊆ Wc ∧
      ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × V ↦ positiveEndHamiltonian H q p.1.2 (φ.symm p.2)) Wc ∧
      ContDiffOn ℝ 2 (fun p : (ℝ × ℝ) × V ↦
        (Jq' (q.endSign * p.1.2) p.2).toLinearMap.toContinuousLinearMap) Wc := by
  have hσ : ContDiff ℝ 2 fun p : (ℝ × ℝ) × V ↦ (q.endSign * p.1.2, p.2) :=
    (contDiff_const.mul (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  refine ⟨(fun p : (ℝ × ℝ) × V ↦ (q.endSign * p.1.2, p.2)) ⁻¹' W ∩ univ ×ˢ φ.target,
    (hW.preimage hσ.continuous).inter (isOpen_univ.prod φ.open_target), ?_,
    (contDiffOn_positiveEndHamiltonian_comp_symm hHq φ (WithTop.coe_le_coe.2 le_top)).comp
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hp ↦ ⟨mem_univ _, hp.2.2⟩, hJ'.comp hσ.contDiffOn fun _ hp ↦ hp.1⟩
  rintro ⟨z, _⟩ ⟨-, x, hx, rfl⟩
  exact ⟨hCW ⟨mem_univ _, x, hx, rfl⟩, mem_univ _, φ.toPartialEquiv.map_source (hCφ hx)⟩

/-- A translated end $`v(z) = u(\varphi'_q(z + (R, 0)))`, on a window {lean}`Ω` whose translate lies
in a band $`(a, \infty) \times (t_0, t_0 + 1)` of the positive end, is $`C^n` on {lean}`Ω` when
{lean}`u` is $`C^n` on a set {lean}`U` containing the part $`s > a` of the positive end chart. -/
private theorem contMDiffOn_comp_positiveEndChart_add {n : WithTop ℕ∞} {q : Puncture}
    {Ω U : Set (ℝ × ℝ)} {u : ℝ × ℝ → M} {R a t₀ : ℝ}
    (hΩT : ∀ z ∈ Ω, z + (R, 0) ∈ Ioi a ×ˢ Ioo t₀ (t₀ + 1))
    (haU : ∀ ζ : ℝ × ℝ, a < ζ.1 → positiveEndChart q ζ ∈ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u U) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n (fun z ↦ u (positiveEndChart q (z + (R, 0)))) Ω :=
  hu.comp ((contDiff_positiveEndChart q n).comp
    (contDiff_id.add contDiff_const)).contMDiff.contMDiffOn fun z hz ↦ haU _ (hΩT z hz).1

/-- *The truncations exhaust the pair of pants.* As $`L_k \to \infty`, the interiors $`U_k` of the
truncations $`S_{(L_k - 2)/2}`, read in real coordinates, exhaust $`S`: they are open subsets of the
truncations, hence of $`S`, they eventually contain every compact subset of $`S`, and
$`2 \cdot ((L_k - 2) / 2) + 2 \le L_k`. -/
theorem exhaustion_interior_truncation {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) :
    (∀ k, IsOpen (equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2)))) ∧
      (∀ k, equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2)) ⊆
        equivRealProdCLM.symm ⁻¹' truncation ((L k - 2) / 2)) ∧
      (∀ k, equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2)) ⊆
        thricePuncturedSphereReal) ∧
      (∀ C, IsCompact C → C ⊆ thricePuncturedSphereReal → ∀ᶠ k in atTop,
        C ⊆ equivRealProdCLM.symm ⁻¹' interior (truncation ((L k - 2) / 2))) ∧
      ∀ k, 2 * ((L k - 2) / 2) + 2 ≤ L k := by
  refine ⟨fun _ ↦ isOpen_interior.preimage equivRealProdCLM.symm.continuous,
    fun _ ↦ preimage_mono interior_subset,
    fun _ ↦ (preimage_mono interior_subset).trans
      (preimage_truncation_subset_thricePuncturedSphereReal _),
    fun C hC hCS ↦ ?_, fun _ ↦ by linarith⟩
  have hT : Tendsto (fun k ↦ (L k - 2) / 2) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-2) hL).atTop_div_const two_pos
  exact (eventually_subset_interior_truncation hT
    (hC.image equivRealProdCLM.symm.continuous) (image_subset_iff.2 hCS)).mono
    fun _ ↦ image_subset_iff.1

end Floer

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J' : ℝ × ℝ → V → AlmostComplexStructure V}

omit ω [IsManifold I (⊤ : ℕ∞) M] in
/-- *The Hamiltonian vector fields of the perturbation are $`C^2` in every chart.* For period-one
$`C^3` Hamiltonians $`H_q`, the Hamiltonian vector field of each component $`z \mapsto K_z(w)` of
the pair-of-pants perturbation, read in the real coordinates of $`S = \mathbb{C} \setminus \{0, 1\}`
and in the chart of {lean}`M` at {lean}`α`, is $`C^2` on $`S` times the chart target. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_pairOfPantsPerturbation
    [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q))) (w : ℂ) (α : M) :
    ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α
        fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x w)
      (thricePuncturedSphereReal ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt
    (fun _ hz x ↦ (contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x w).of_le
      (by norm_num)) α

/-- *Floer pairs of pants in a symplectic chart converge off finitely many bubbling points, for an
energy bound over the part of the domain considered.* This is the compactness theorem for Floer
solutions in a symplectic chart
({name}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset`) for the pair-of-pants
perturbation $`K` of period-one $`C^3` Hamiltonians $`H_q` on {lean}`M`. Let $`D \subseteq S` and
{lean}`C ⊆ φ.source` be compact, let {lean}`φ` pull the symplectic form {lean}`ω₀` back to {lean}`ω`
at the points of {lean}`C`, let the structures $`J(z, x)` be tamed by {lean}`ω` over $`D \times C`,
and let {lean}`J'` be the family {lean}`J` read in the chart, $`C^2` on an open set containing
$`D \times \varphi(C)`. There is a threshold $`\delta > 0` such that for every open
$`\Omega \subseteq D` and every sequence of $`C^3` solutions $`u_k` of $`(du - X_K)^{0,1} = 0` on
$`\Omega` with $`u_k(\Omega) \subseteq C`, integrable energy density and energy over $`\Omega` at
most $`A`, a subsequence converges off a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A`, in the sense of the chart theorem. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPants_of_setIntegral_le
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {C : Set M}
    (hφ : ∀ x ∈ C, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJJ' : ∀ z ∈ D, ∀ x ∈ C,
      IsComplexLinearMap (J z x) (J' z (φ x)) (mvfderiv I φ x).toLinearMap) (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) (hC : IsCompact C)
    (hCφ : C ⊆ φ.source) (hDCW : D ×ˢ (φ '' C) ⊆ W)
    (hJt : ∀ z ∈ D, ∀ x ∈ C, (hω.symplecticFormAt x).Tames (J z x)) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) Ω) →
      (∀ k, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u k) z).toLinearMap) →
      (∀ k, MapsTo (u k) Ω C) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (u k)) Ω) →
      (∀ k, ∫ z in Ω, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        (u k) z ≤ A) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (ψ n)) y) ∧
        (∀ K, IsCompact K → K ⊆ Ω \ ↑Z →
          ∃ L, ∀ n, ∀ y ∈ K, ‖fderiv ℝ (φ ∘ u (ψ n)) y‖ ≤ L) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) C ∧
        TendstoLocallyUniformlyOn (fun n ↦ φ ∘ u (ψ n)) (φ ∘ v) atTop (Ω \ ↑Z) ∧
        ∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (ψ n) y) atTop (𝓝 (v y)) := by
  -- Read in the chart, the perturbation is `C³` on `S × φ(U)`, which contains `D × φ(C)`.
  have hW' : IsOpen (W ∩ thricePuncturedSphereReal ×ˢ φ.target) :=
    hW.inter (isOpen_thricePuncturedSphereReal.prod φ.open_target)
  have hDCW' : D ×ˢ (φ '' C) ⊆ W ∩ thricePuncturedSphereReal ×ˢ φ.target := by
    refine subset_inter hDCW (prod_mono hDS ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact φ.toPartialEquiv.map_source (hCφ hx)
  have hK (v : ℂ) := (contDiffOn_pairOfPantsPerturbation_comp_symm hH hHs φ
    (WithTop.coe_le_coe.2 le_top) v).mono (inter_subset_right (s := W))
  exact hω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset φ hφ hJJ' hW' (hK 1)
    (hK Complex.I) (hJ'.mono inter_subset_left) hD hC hCφ hDCW' hJt

/-- *Floer pairs of pants in a symplectic chart of a manifold converge off finitely many bubbling
points.* Let $`K` be the pair-of-pants perturbation of period-one $`C^3` Hamiltonians $`H_q` on
{lean}`M` with $`|H_q| \le B_q`, let $`J(z, x)` be structures on the tangent spaces of {lean}`M`
tamed by {lean}`ω` over $`S = \mathbb{C} \setminus \{0, 1\}`, read in real coordinates, and let
{lean}`φ` be a smooth partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V`. Let
$`D \subseteq S` and {lean}`C ⊆ φ.source` be compact, let {lean}`φ` pull the symplectic form
{lean}`ω₀` back to {lean}`ω` at the points of {lean}`C`, and let {lean}`J'` be the family {lean}`J`
read in the chart, $`d\varphi_x \circ J(z, x) = J'(z, \varphi(x)) \circ d\varphi_x` for $`z \in D`
and $`x \in C`, and $`C^2` on an open set containing $`D \times \varphi(C)`. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be $`C^3` solutions of $`(du - X_K)^{0,1} = 0`
on $`S` for $`J(z, u)`, whose end loops $`t \mapsto u_k(\varphi_q(\pm R + i t))` converge pointwise
to loops $`x_k(q)` as $`R \to \infty`, with integrable area density and topological energy
$`\int_S u_k^*\omega + \sum_q \pm\int_0^1 H_q(t, x_k(q)(t))\,dt \le A`, and with
$`u_k(\Omega) \subseteq C` for an open $`\Omega \subseteq D`; finiteness of their energy is not
assumed. Then there are a subsequence $`\psi`, a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + B_0 + B_1 + B_{\infty}`, and a map $`v`, continuous on
$`\Omega \setminus Z` with values in {lean}`C`, such that along $`\psi` every disc about a point of
$`Z` eventually carries energy at least $`\delta`, the differentials of the coordinate maps
$`\varphi \circ u_{\psi n}` are uniformly bounded on every compact subset of $`\Omega \setminus Z`,
the coordinate maps converge to $`\varphi \circ v` locally uniformly on $`\Omega \setminus Z`, and
$`u_{\psi n} \to v` pointwise on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPantsPerturbation
    (hω : ω.IsNondegenerate) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {C : Set M}
    (hφ : ∀ x ∈ C, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJJ' : ∀ z ∈ D, ∀ x ∈ C,
      IsComplexLinearMap (J z x) (J' z (φ x)) (mvfderiv I φ x).toLinearMap) (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hD : IsCompact D) (hDS : D ⊆ thricePuncturedSphereReal) (hC : IsCompact C)
    (hCφ : C ⊆ φ.source) (hDCW : D ×ˢ (φ '' C) ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ ω (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ ω (u k z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
        ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      (∀ k, MapsTo (u k) Ω C) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (ψ n)) y) ∧
        (∀ K, IsCompact K → K ⊆ Ω \ ↑Z →
          ∃ L, ∀ n, ∀ y ∈ K, ‖fderiv ℝ (φ ∘ u (ψ n)) y‖ ≤ L) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) C ∧
        TendstoLocallyUniformlyOn (fun n ↦ φ ∘ u (ψ n)) (φ ∘ v) atTop (Ω \ ↑Z) ∧
        ∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (ψ n) y) atTop (𝓝 (v y)) := by
  set Ks : ℝ × ℝ → M → ℝ := fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1
  set Kt : ℝ × ℝ → M → ℝ := fun z x ↦
    pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_pairOfPants_of_setIntegral_le
      φ hH hHs hφ hJJ' hW hJ' hD hDS hC hCφ hDCW fun z hz x _ ↦ hJt z (hDS hz) x
  refine ⟨δ, hδ, fun Ω u x A hΩ hΩD hu hfl hx hA htop huC ↦ ?_⟩
  have hΩS : Ω ⊆ thricePuncturedSphereReal := hΩD.trans hDS
  -- The energy densities are integrable, since the solutions have converging end loops and
  -- integrable area densities.
  have hE (k : ℕ) := hω.integrableOn_floerEnergyDensity_pairOfPantsPerturbation hH
    (fun q ↦ (hHs q).of_le (by norm_num)) hB ((hu k).of_le (by norm_num)) (hx k) (hA k)
    (J := fun z ↦ J z (u k z)) (fun z hz ↦ hJt z hz _) (hfl k)
  -- The energy over `Ω` is at most the energy over `S`, hence at most `A + B₀ + B₁ + B_∞`.
  have hle (k : ℕ) : ∫ z in Ω, ω.floerEnergyDensity Ks Kt (u k) z ≤ A + ∑ q, B q := by
    linarith [htop k, hω.setIntegral_floerEnergyDensity_pairOfPantsPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB ((hu k).of_le (by norm_num)) (hx k) (hA k)
      (J := fun z ↦ J z (u k z)) (fun z hz ↦ hJt z hz _) (hfl k) hΩS]
  exact hconv hΩ hΩD (fun k ↦ (hu k).mono hΩS) (fun k z hz ↦ hfl k z (hΩS hz)) huC
    (fun k ↦ (hE k).mono_set hΩS) hle

/-- *Translated ends of Floer solutions solve the Floer equation of the end.* Let {lean}`K` be equal
to $`H_q(t) dt` beyond {lean}`T₀` on the end {lean}`q`, and the structures {lean}`J` equal to
$`J_q(t)` there. Let {lean}`u` be a $`C^3` solution of energy at most {lean}`E` on an open set
{lean}`U` containing the part $`s > \max T_0 0` of the positive end chart, such as a Floer pair of
pants on $`S`. A translated end $`v(z) = u(\varphi'_q(z + (R, 0)))`, $`R \ge 0`, on an open window
{lean}`Ω` inside a band $`(\max T_0 0, \infty) \times (t_0, t_0 + 1)` of the positive end chart,
whose image lies in a set {lean}`C` where the end structures are tamed, is a $`C^3` solution of the
cylindrical Floer equation $`(dv - X_{H'_q} dt)^{0,1} = 0` of the positive end on {lean}`Ω`, with
integrable energy density and energy over {lean}`Ω` at most {lean}`E`. This is how compactness
theorems for a fixed cylindrical equation apply to the windows that move off along an end. -/
theorem contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart_add
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1)
    (hHq : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) {C : Set M}
    (hJt : ∀ t, ∀ x ∈ C, (hω.symplecticFormAt x).Tames (Jq t x)) {Ω D U : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {u : ℝ × ℝ → M} {R E t₀ : ℝ} (hΩD : Ω ⊆ D)
    (hDT : D ⊆ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1)) (hR : 0 ≤ R) (hU : IsOpen U)
    (hUq : ∀ ζ : ℝ × ℝ, max T₀ 0 < ζ.1 → positiveEndChart q ζ ∈ U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U)
    (hfl : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    (hE0 : 0 ≤ E)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E)
    (huC : MapsTo (fun z ↦ u (positiveEndChart q (z + (R, 0)))) Ω C) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (positiveEndChart q (z + (R, 0)))) Ω ∧
      (∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (q.endSign * z.2) (u (positiveEndChart q (z + (R, 0)))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + (R, 0))))) Ω ∧
      ∫ z in Ω, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (fun z ↦ u (positiveEndChart q (z + (R, 0)))) z ≤ E := by
  set v : ℝ × ℝ → M := fun z ↦ u (positiveEndChart q (z + (R, 0)))
  -- The translated window lies in the band `(max T₀ 0, ∞) × (t₀, t₀ + 1)` of the positive end
  -- chart.
  have hΩT (z : ℝ × ℝ) (hz : z ∈ Ω) : z + (R, 0) ∈ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1) :=
    add_mk_zero_mem_Ioi_prod (hDT (hΩD hz)) hR
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHq.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by norm_num)
  have hT (z : ℝ × ℝ) (hz : z ∈ Ω) : T₀ ≤ z.1 + R := by
    simpa using ((le_max_left _ _).trans_lt (hΩT z hz).1).le
  have hS (z : ℝ × ℝ) (hz : z ∈ Ω) : positiveEndChart q (z + (R, 0)) ∈ U := hUq _ (hΩT z hz).1
  have hvC : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 v Ω := contMDiffOn_comp_positiveEndChart_add hΩT hUq hu
  -- Beyond `T₀` the structure on the end `q` is `J_q(±t)`, so `v` solves the cylindrical equation.
  have hvfl (z : ℝ × ℝ) (hz : z ∈ Ω) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq (q.endSign * z.2) (v z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) v z).toLinearMap := by
    have hJz : J (positiveEndChart q (z + (R, 0))) = Jq (q.endSign * z.2) := by
      funext x
      rw [show z + (R, 0) = (z.1 + R, z.2) by ext <;> simp, positiveEndChart_mk]
      exact hJ _ _ x (hT z hz)
    have h := hfl _ (hS z hz)
    rw [hJz] at h
    exact isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add hKH hH hHd R (hT z hz)
      ((hu.contMDiffAt (hU.mem_nhds (hS z hz))).mdifferentiableAt (by norm_num)) h
  -- The energy of `v` over `Ω` is at most the energy of `u` over `U`.
  have hlin := (setLIntegral_floerEnergyDensity_comp_positiveEndChart_add_le_of_isOpen q hKH hH hHd
    hU (hu.mdifferentiableOn (by norm_num)) (le_max_left T₀ 0) hUq R hΩ.measurableSet hΩT).trans hE
  -- The Hamiltonian vector fields of `0` and of `H'_q(t)` are continuous, so the energy bound
  -- over `Ω` is one for the Bochner integral.
  have hX {F : ℝ × ℝ → M → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry F)) :
      ContinuousOn (fun p : (ℝ × ℝ) × M ↦
        (⟨p.2, ω.hamiltonianVectorField (F p.1) p.2⟩ : TangentBundle I M)) (Ω ×ˢ univ) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hF).continuous.continuousOn
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2
      (uncurry fun (w : ℝ × ℝ) x ↦ positiveEndHamiltonian H q w.2 x) :=
    ((contMDiff_uncurry_positiveEndHamiltonian hHq).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).of_le (by norm_num)
  exact ⟨hvC, hvfl, ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ
    subset_rfl (hvC.of_le (by norm_num)) (hX contMDiff_const) (hX hH')
    (fun z hz ↦ floerEnergyDensity_nonneg (u := v) hω (hJt _ _ (huC hz)) (hvfl z hz)) hE0 hlin⟩

/-- *The translated ends of Floer pairs of pants in a symplectic chart of a manifold converge off
finitely many bubbling points.* Let {lean}`K` be equal to $`H_q(t) dt` beyond {lean}`T₀` on the end
{lean}`q`, for a period-one Hamiltonian $`H_q` which is $`C^3` on $`\mathbb{R} \times M`. Let
$`J(z, x)` be structures on the tangent spaces of {lean}`M`,
$`z \in S = \mathbb{C} \setminus \{0, 1\}` read in real coordinates, which on the end {lean}`q`
beyond {lean}`T₀` are $`J(\varphi_q(\pm s, t), x) = J_q(t, x)`. Let {lean}`φ` be a smooth partial
diffeomorphism from {lean}`M` onto an open subset of {lean}`V`, let {lean}`C ⊆ φ.source` be compact,
let {lean}`φ` pull the symplectic form {lean}`ω₀` back to {lean}`ω` at the points of {lean}`C`, let
every $`J_q(t, x)` with $`x \in C` be tamed by {lean}`ω`, and let $`J'_q` be the family $`J_q` read
in the chart, $`d\varphi_x \circ J_q(t, x) = J'_q(t, \varphi(x)) \circ d\varphi_x` for $`x \in C`,
and $`C^2` on an open set containing $`\mathbb{R} \times \varphi(C)`. Fix a compact window
$`D \subseteq (\max T_0 0, \infty) \times (t_0, t_0 + 1)` of the positive end chart. There is a
threshold $`\delta > 0` with the following property. Let $`u_k` be $`C^3` solutions of
$`(du - X_K)^{0,1} = 0` on $`S` for $`J(z, u)` with energy at most $`E \ge 0`, let $`R_k \ge 0` be
heights, and let the translated ends $`v_k(z) = u_k(\varphi'_q(z + (R_k, 0)))` map an open
$`\Omega \subseteq D` into {lean}`C`. Then there are a subsequence $`\psi`, a finite set
$`Z \subseteq \Omega` with $`\#Z \cdot \delta \le E`, and a map $`v`, continuous on
$`\Omega \setminus Z` with values in {lean}`C`, such that along $`\psi` every disc about a point of
$`Z` eventually carries energy at least $`\delta` for the cylindrical datum $`H'_q dt`, the
differentials of the coordinate maps $`\varphi \circ v_{\psi n}` are uniformly bounded on every
compact subset of $`\Omega \setminus Z`, the coordinate maps converge to $`\varphi \circ v` locally
uniformly on $`\Omega \setminus Z`, and $`v_{\psi n} \to v` pointwise on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_positiveEndChart
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1)
    (hHq : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) {Jq' : ℝ → V → AlmostComplexStructure V}
    {W : Set (ℝ × V)} {D : Set (ℝ × ℝ)} {C : Set M} {t₀ : ℝ}
    (hφ : ∀ x ∈ C, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJJ' : ∀ t, ∀ x ∈ C,
      IsComplexLinearMap (Jq t x) (Jq' t (φ x)) (mvfderiv I φ x).toLinearMap) (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Jq' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJt : ∀ t, ∀ x ∈ C, (hω.symplecticFormAt x).Tames (Jq t x))
    (hD : IsCompact D) (hDT : D ⊆ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1)) (hC : IsCompact C)
    (hCφ : C ⊆ φ.source) (hCW : univ ×ˢ (φ '' C) ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, 0 ≤ R k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E) →
      (∀ k, MapsTo (fun z ↦ u k (positiveEndChart q (z + (R k, 0)))) Ω C) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (ψ n) (positiveEndChart q (z + (R (ψ n), 0)))) y) ∧
        (∀ L, IsCompact L → L ⊆ Ω \ ↑Z → ∃ B, ∀ n, ∀ y ∈ L,
          ‖fderiv ℝ (fun z ↦ φ (u (ψ n) (positiveEndChart q (z + (R (ψ n), 0))))) y‖ ≤ B) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) C ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ φ (u (ψ n) (positiveEndChart q (z + (R (ψ n), 0))))) (φ ∘ v) atTop
          (Ω \ ↑Z) ∧
        ∀ y ∈ Ω \ ↑Z,
          Tendsto (fun n ↦ u (ψ n) (positiveEndChart q (y + (R (ψ n), 0)))) atTop (𝓝 (v y)) := by
  obtain ⟨Wc, hWc, hDCW, hKt, hJc⟩ :=
    exists_isOpen_and_contDiffOn_positiveEndHamiltonian_comp_symm hHq φ hW hJ' hCφ hCW (D := D)
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset φ
    (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ positiveEndHamiltonian H q w.2)
    (J := fun z ↦ Jq (q.endSign * z.2)) (J' := fun z ↦ Jq' (q.endSign * z.2))
    hφ (fun _ _ x hx ↦ hJJ' _ x hx) hWc contDiffOn_const hKt hJc hD hC hCφ hDCW
    fun _ _ x hx ↦ hJt _ x hx
  refine ⟨δ, hδ, fun Ω u R E hΩ hΩD hR hu hfl hE0 hE huC ↦ ?_⟩
  have h (k : ℕ) :=
    contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart_add hω hKH hH hHq
      hJ hJt hΩ hΩD hDT (hR k) isOpen_thricePuncturedSphereReal
      (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ))
      (hu k) (hfl k) hE0 (hE k) (huC k)
  exact hconv hΩ hΩD (fun k ↦ (h k).1) (fun k ↦ (h k).2.1) huC (fun k ↦ (h k).2.2.1)
    fun k ↦ (h k).2.2.2

/-- *The translated ends of smooth Floer pairs of pants in a symplectic chart of a manifold converge
in $`C^1` off finitely many bubbling points to a solution of the Floer equation of the positive end
on $`\Omega \setminus Z`.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_positiveEndChart`, there
is a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth solutions of
$`(du - X_K)^{0,1} = 0` on $`S` for $`J(z, u)` with energy at most $`E \ge 0`, let $`R_k \ge 0` be
heights, and let the translated ends $`v_k(z) = u_k(\varphi'_q(z + (R_k, 0)))` map an open
$`\Omega \subseteq D` into {lean}`C`. Then there are a subsequence $`\psi`, a finite set
$`Z \subseteq \Omega` with $`\#Z \cdot \delta \le E`, and a map $`v` with values in {lean}`C` on
$`\Omega \setminus Z` such that along $`\psi` every disc about a point of $`Z` eventually carries
energy at least $`\delta` for the cylindrical datum $`H'_q dt`, the coordinate maps
$`\varphi \circ v_{\psi n}` and their derivatives converge to $`\varphi \circ v` and its derivative
locally uniformly on $`\Omega \setminus Z`, $`v` is a $`C^1` solution on $`\Omega \setminus Z` of
the Floer equation of the positive end, for the datum $`H'_q dt` and the structures $`J_q(\pm t)`,
and the energy of $`v` over $`\Omega \setminus Z` is finite and at most {lean}`E`.
-/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_comp_positiveEndChart
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1)
    (hHq : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) {Jq' : ℝ → V → AlmostComplexStructure V}
    {W : Set (ℝ × V)} {D : Set (ℝ × ℝ)} {C : Set M} {t₀ : ℝ}
    (hφ : ∀ x ∈ C, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJJ' : ∀ t, ∀ x ∈ C,
      IsComplexLinearMap (Jq t x) (Jq' t (φ x)) (mvfderiv I φ x).toLinearMap) (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun p : ℝ × V ↦ (Jq' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJt : ∀ t, ∀ x ∈ C, (hω.symplecticFormAt x).Tames (Jq t x))
    (hD : IsCompact D) (hDT : D ⊆ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1)) (hC : IsCompact C)
    (hCφ : C ⊆ φ.source) (hCW : univ ×ˢ (φ '' C) ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, 0 ≤ R k) →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
          (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E) →
      (∀ k, MapsTo (fun z ↦ u k (positiveEndChart q (z + (R k, 0)))) Ω C) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (fun z ↦ u (ψ n) (positiveEndChart q (z + (R (ψ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) C ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ φ ∘ fun z ↦ u (ψ n) (positiveEndChart q (z + (R (ψ n), 0)))) (φ ∘ v) atTop
          (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ fderiv ℝ (φ ∘ fun z ↦ u (ψ n) (positiveEndChart q (z + (R (ψ n), 0)))))
          (fderiv ℝ (φ ∘ v)) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          (Jq (q.endSign * z.2) (v z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
            z).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          v) (Ω \ ↑Z) ∧
        ∫ z in Ω \ ↑Z, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian H q w.2) v z ≤ E := by
  obtain ⟨Wc, hWc, hDCW, hKt, hJc⟩ :=
    exists_isOpen_and_contDiffOn_positiveEndHamiltonian_comp_symm hHq φ hW hJ' hCφ hCW (D := D)
  obtain ⟨δ, hδ, hconv⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset φ
      (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ positiveEndHamiltonian H q w.2)
      (J := fun z ↦ Jq (q.endSign * z.2)) (J' := fun z ↦ Jq' (q.endSign * z.2))
      hφ (fun _ _ x hx ↦ hJJ' _ x hx) hWc contDiffOn_const hKt hJc hD hC hCφ hDCW
      fun _ _ x hx ↦ hJt _ x hx
  refine ⟨δ, hδ, fun Ω u R E hΩ hΩD hR hu hfl hE0 hE huC ↦ ?_⟩
  -- The translated windows lie in the band `(max T₀ 0, ∞) × (t₀, t₀ + 1)` of the positive end
  -- chart.
  have hΩT (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ω) :
      z + (R k, 0) ∈ Ioi (max T₀ 0) ×ˢ Ioo t₀ (t₀ + 1) :=
    add_mk_zero_mem_Ioi_prod (hDT (hΩD hz)) (hR k)
  have hSq (ζ : ℝ × ℝ) (hζ : max T₀ 0 < ζ.1) : positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal ((le_max_right _ _).trans_lt hζ)
  have hvC (k : ℕ) := contMDiffOn_comp_positiveEndChart_add (q := q) (hΩT k) hSq (hu k)
  have h (k : ℕ) :=
    contMDiffOn_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart_add hω hKH hH hHq
      hJ hJt hΩ hΩD hDT (hR k) isOpen_thricePuncturedSphereReal hSq
      ((hu k).of_le (WithTop.coe_le_coe.2 le_top)) (hfl k) hE0 (hE k) (huC k)
  exact hconv hΩ hΩD hvC (fun k ↦ (h k).2.1) huC (fun k ↦ (h k).2.2.1) fun k ↦ (h k).2.2.2

end SmoothTwoForm.IsNondegenerate

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- *The end of a Floer solution is a Floer half-cylinder.* Let {lean}`K` be equal to $`H_q(t) dt`
beyond {lean}`a` on the end {lean}`q`, for a period-one $`C^1` Hamiltonian $`H_q`, and let the
structures {lean}`J` be end structures beyond {lean}`a` in the positive end chart,
$`J(\varphi'_q(s, t), x) = J'_q(t, x)` for $`s \ge a`, with every $`J'_q(t, x)` tamed by {lean}`ω`.
Let {lean}`u` be a smooth solution of $`(du - X_K)^{0,1} = 0` on an open set {lean}`U` containing
the whole image of the positive end chart $`\varphi'_q`, with energy over {lean}`U` at most
$`E \ge 0`. Then the reading $`u \circ \varphi'_q` is smooth, solves the cylindrical Floer equation
$`\partial_s v + J'_q(t, v)(\partial_t v - X_{H'_q(t)}(v)) = 0` of the positive end beyond
{lean}`a`, and its energy density is integrable over the half-strip $`[a, \infty) \times [0, 1)`,
with integral at most {lean}`E`. These are the hypotheses of the breaking of Floer half-cylinders,
which therefore applies to the readings of the ends of any datum that is cylindrical along the end.
-/
theorem contMDiff_and_isComplexLinearMap_and_integral_le_comp_positiveEndChart
    (hω : ω.IsNondegenerate) {K : ℂ → M → ℂ →L[ℝ] ℝ} {a : ℝ} {q : Puncture}
    (hKH : ∀ w x, a ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, a ≤ s → J (positiveEndChart q (s, t)) x = Jq t x)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUq : ∀ ζ, positiveEndChart q ζ ∈ U) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u U)
    (hfl : ∀ z ∈ U,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ positiveEndChart q) ∧
      (∀ z, a ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
        (u ∘ positiveEndChart q)) (Ici a ×ˢ Ico 0 1) ∧
      ∫ z in Ici a ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z ≤ E := by
  set v : ℝ × ℝ → M := u ∘ positiveEndChart q
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v :=
    hu.comp_contMDiff (contDiff_positiveEndChart q _).contMDiff hUq
  -- Beyond `a` the structure on the end is `J'_q(t)`, so `v` solves the cylindrical equation.
  have hvfl (z : ℝ × ℝ) (hz : a ≤ z.1) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq z.2 (v z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) v z).toLinearMap := by
    have h := hfl _ (hUq z)
    rw [show J (positiveEndChart q z) = Jq z.2 from funext fun x ↦ hJ z.1 z.2 x hz] at h
    exact isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd hz
      ((hu.contMDiffAt (hU.mem_nhds (hUq z))).mdifferentiableAt (by norm_num)) h
  -- The energy over the open half-band `(a, ∞) × (0, 1)` is at most that of `u`.
  have hΩ : IsOpen (Ioi a ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioi.prod isOpen_Ioo
  have hlin := (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen q
    hKH hH hHd hU (hu.mdifferentiableOn (by norm_num)) le_rfl (fun ζ _ ↦ hUq ζ)
    hΩ.measurableSet (t₀ := 0) (by rw [zero_add])).trans hE
  have hnn (z : ℝ × ℝ) (hz : z ∈ Ioi a ×ˢ Ioo (0 : ℝ) 1) :=
    floerEnergyDensity_nonneg (u := v) hω (hJt _ _) (hvfl z hz.1.le)
  -- The vector fields of the data `0` and `H'_q(t) dt` are continuous.
  have hX₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun w : ℝ × ℝ ↦ positiveEndHamiltonian H q w.2) := by
    rw [zero_add]
    exact (contMDiff_uncurry_positiveEndHamiltonian hHs).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨hint, hle⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ subset_rfl
    (hv.of_le (by norm_num)).contMDiffOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₀).continuous.continuousOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₁).continuous.continuousOn
    hnn hE0 hlin
  -- The half-strip `[a, ∞) × [0, 1)` is the half-band up to a null set.
  have hae : Ici a ×ˢ Ico (0 : ℝ) 1 =ᵐ[volume] Ioi a ×ˢ Ioo (0 : ℝ) 1 :=
    Measure.set_prod_ae_eq Ioi_ae_eq_Ici.symm Ioo_ae_eq_Ico.symm
  exact ⟨hv, hvfl, (integrableOn_congr_set_ae hae).2 hint, (setIntegral_congr_set hae).trans_le hle⟩

end SmoothTwoForm.IsNondegenerate

end TauCeti
