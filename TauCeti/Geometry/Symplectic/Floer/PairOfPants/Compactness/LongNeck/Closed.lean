/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness at the long-neck end of the capped comparison family in a closed manifold

The comparison between the pair-of-pants product and the quantum product caps the three ends of the
pair of pants $`S = \mathbb{C} \setminus \{0, 1\}` with Piunikhin–Salamon–Schwarz planes, giving a
sphere with three poles $`0`, $`1` and $`\infty`. Its one-parameter family of Floer data is $`K_R`,
given by {name}`TauCeti.Floer.cappedComparisonPerturbation` applied to $`H` and $`R`, with the
almost complex structures $`J_R`, given by
{name}`TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex` applied to $`h_0`, $`J`,
$`hJ` and $`R` on the tangent bundle of the target. For $`R \ge 2` there are necks of length
$`R - 1` along the three ends, and as $`R \to \infty` the sphere breaks into the pair of pants and
three PSS planes: the long-neck end of the family. For a symplectic vector space target, interior
compactness at this end is
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck`. This file proves it
for a closed manifold $`M` with a nondegenerate two-form $`\omega`, such as a closed symplectic
manifold, with no condition on where the solutions take their values.

The two pieces are treated as in the vector-space case, but with the compactness theorem in a closed
manifold,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset)}`IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset`
in the namespace {name}`TauCeti.SmoothTwoForm`
({module}`TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`), in place of the compactness
theorem in a vector space.

* *The pair of pants.* On the truncation $`S_T`, once $`T \le R + 1`, the datum $`K_R` is the
  pair-of-pants perturbation {forward_lean}`TauCeti.Floer.pairOfPantsPerturbation H` and $`J_R` is
  the capped structure with neck length $`T`
  ({name}`TauCeti.Floer.cappedPerturbation_eq_smul_pairOfPantsPerturbation`,
  {name}`TauCeti.Floer.cappedAlmostComplex_eq_pairOfPantsAlmostComplex`). These no longer depend on
  $`R`.
* *The caps of the PSS planes.* Let
  {forward_lean}`χ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (R - 1)` be the translation
  by the neck length along the end $`q`. At the center $`c_q` of the end and at every point whose
  signed longitudinal coordinate is at least $`2`, the pullback of the data along $`\chi` is the
  datum {forward_lean}`TauCeti.Floer.cappedPerturbation 1 0 H` with no neck
  ({name}`TauCeti.Floer.perturbationPullback_cappedComparisonPerturbation_endShift`), and the
  structure is the one with no neck
  ({name}`TauCeti.SmoothTwoForm.Compatible.cappedAlmostComplex_endShift`). Since $`\chi` is
  holomorphic, $`u \circ \chi` solves the Floer equation of these fixed data there
  ({forward}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift`),
  and its energy over a region $`\Omega` is the energy of $`u` over $`\chi(\Omega)`
  ({forward}`TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image_endShift`).

The energy identity of the family
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le)}`IsNondegenerate.abs_integral_floerEnergyDensity_cappedComparisonPerturbation_sub_le`
in the namespace {name}`TauCeti.SmoothTwoForm`) bounds the Floer energy of a solution of symplectic
area at most $`A` by $`A + 2 (B_0 + B_1 + B_{\infty})` for $`|H_q| \le B_q`, uniformly in $`R`, so
the energy of each piece is bounded uniformly in $`R`. The structures read in the charts of $`M` are
$`C^2` because the end structures are
({name}`TauCeti.SmoothTwoForm.Compatible.contMDiff_cappedAlmostComplex`,
{name}`TauCeti.Floer.contDiffOn_almostComplexInChartAt_almostComplexStructureAt`; see
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Chart`). As in
{module}`TauCeti.Geometry.Symplectic.Floer.Compactness.Closed`, sizes in $`M` are measured through
an injective differentiable map $`e : M \to F` into a normed space, such as the Whitney embedding,
with the limit structures uniformly tame with respect to $`e` and the pushforwards through $`e` of
the Hamiltonian vector fields of the limit data bounded.

## Main results

In the namespace {name}`TauCeti.SmoothTwoForm`:

* {forward (full := TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift)}`isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift`,
  {forward (full := TauCeti.SmoothTwoForm.floerEnergyDensity_comp_realChart_endShift)}`floerEnergyDensity_comp_realChart_endShift`,
  {forward (full := TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image_endShift)}`integral_floerEnergyDensity_image_endShift`,
  {forward (full := TauCeti.SmoothTwoForm.integrableOn_floerEnergyDensity_image_endShift_iff)}`integrableOn_floerEnergyDensity_image_endShift_iff`:
  the Floer equation, the energy density, the energy and its integrability on the cap of a PSS plane
  piece, read through the translation by the neck length.
* {forward (full := TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation)}`isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation`,
  {forward (full := TauCeti.SmoothTwoForm.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation)}`floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation`:
  the Floer equation and the energy density on the truncation $`S_T` of the pair of pants are those
  of the pair-of-pants perturbation.

In the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation`:
  on an open subset of a compact window of the truncation $`S_T`, solutions for parameters
  $`R_k \ge \max 2 (T - 1)` converge off finitely many bubbling points.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_cappedComparison)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_cappedComparison`:
  on an open subset of a compact window of the plane, made of the center of the end $`q` and points
  beyond the neck, the translated solutions $`u_k \circ \chi_{q, R_k - 1}` converge off finitely
  many bubbling points.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_longNeck)}`exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_longNeck`:
  a single subsequence along which the solutions converge on the pair of pants and the translated
  solutions converge on the caps of all three PSS planes.

In each case the parameters $`R_k` need not be bounded. The cylindrical ends of the PSS planes below
their caps, the bubbles at the bubbling points, the Floer cylinders that break off along the three
necks and the pole $`\infty` are not treated here. The PSS plane pieces including their cylindrical
ends are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Plane`. For
smooth solutions, the limits are Floer solutions of the limit data and the convergence holds in
$`C^1`, by
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Regularity`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points), Section 10.9 (gluing and the limits of glued domains) and
  Section 12.1 (the PSS isomorphism).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart equivRealProdCLM_symm_realChart realChart_injective
  det_fderiv_realChart_nonneg)

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M]
  {H : Puncture → ℝ → M → ℝ}

omit [FiniteDimensional ℝ E] in
/-- At a point {lean}`w` which is the center $`c_q` of the end {lean}`q`, its pole for an input end,
or has signed longitudinal coordinate at least $`2` on it, the perturbed derivative of a map
{lean}`v` for the pullback of the comparison datum $`K_R` along the translation $`\chi` by the neck
length is its perturbed derivative for the datum {lean}`TauCeti.Floer.cappedPerturbation 1 0 H` with
no neck ({name}`TauCeti.Floer.perturbationPullback_cappedComparisonPerturbation_endShift`). -/
private theorem perturbedMFDeriv_perturbationPullback_endShift (ω : SmoothTwoForm I M)
    {q : Puncture} (hH : Periodic (H q) 1) {R : ℝ} (hR : 2 ≤ R) {w : ℝ × ℝ}
    (hw : equivRealProdCLM.symm w = q.endCenter ∨
      2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) (v : ℝ × ℝ → M) :
    ω.perturbedMFDeriv
        (perturbationPullback (realChart (q.endShift (R - 1)))
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineReal)
        (perturbationPullback (realChart (q.endShift (R - 1)))
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          stdComplexLineImag) v w =
      ω.perturbedMFDeriv (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I) v w :=
  ω.perturbedMFDeriv_congr_perturbation v
    (funext fun x ↦ by rw [perturbationPullback_cappedComparisonPerturbation_endShift hH hR hw,
      equivRealProdCLM_symm_stdComplexLineReal])
    (funext fun x ↦ by rw [perturbationPullback_cappedComparisonPerturbation_endShift hH hR hw,
      equivRealProdCLM_symm_stdComplexLineImag])

/-- *The Floer equation on the caps of the PSS plane pieces.* For $`R \ge 2`, let $`\chi` be the
translation {lean}`TauCeti.ThricePuncturedSphere.Puncture.endShift q (R - 1)` by the neck length
along the end {lean}`q`. At a point {lean}`w` which is the center $`c_q` of the end, its pole for an
input end, or has signed longitudinal coordinate at least $`2` on it, if
$`u : \mathbb{R} \times \mathbb{R} \to M` solves the Floer equation of the comparison family at
$`\chi(w)`, then $`u \circ \chi` solves the Floer equation of the data
{lean}`TauCeti.Floer.cappedPerturbation 1 0 H` and
{lean}`TauCeti.SmoothTwoForm.Compatible.cappedAlmostComplex h₀ J hJ 1 0` with no neck at {lean}`w`.
-/
theorem isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift (ω : SmoothTwoForm I M)
    {J₀ : SmoothAlmostComplexStructure I M} (h₀ : ω.Compatible J₀)
    {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} {hJ : ∀ q t, ω.Tames (J q t)}
    {q : Puncture} (hJp : Periodic (J q) 1) (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) {R : ℝ} (hR : 2 ≤ R)
    {w : ℝ × ℝ} (hw : equivRealProdCLM.symm w = q.endCenter ∨
      2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) {u : ℝ × ℝ → M}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.endShift (R - 1)) w))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm (realChart (q.endShift (R - 1)) w))).almostComplexStructureAt
          (u (realChart (q.endShift (R - 1)) w)))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u (realChart (q.endShift (R - 1)) w)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm w)).almostComplexStructureAt
        ((u ∘ realChart (q.endShift (R - 1))) w))
      (ω.perturbedMFDeriv (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (R - 1))) w).toLinearMap := by
  rw [equivRealProdCLM_symm_realChart, h₀.cappedComparisonAlmostComplex_of_two_le J hJ hR,
    h₀.cappedAlmostComplex_endShift J hJ hJp 1 (by linarith) hw] at h
  have hK := mdifferentiable_cappedComparisonPerturbation_target hH hHs R
  have h' := ω.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    ((q.contDiff_realChart_endShift (R - 1) (n := 1)).differentiable one_ne_zero w) hu
    ((hK _ 1).mdifferentiableAt) ((hK _ Complex.I).mdifferentiableAt)
    (isComplexLinearMap_fderiv_realChart (q.hasDerivAt_endShift _ _)) h
  rwa [ω.perturbedMFDeriv_perturbationPullback_endShift (hH q) hR hw] at h'

omit [FiniteDimensional ℝ E] in
/-- *The energy density on the caps of the PSS plane pieces.* For $`R \ge 2`, let $`\chi` be the
translation {lean}`TauCeti.ThricePuncturedSphere.Puncture.endShift q (R - 1)` by the neck length
along the end {lean}`q`. At a point {lean}`w` which is the center $`c_q` of the end, its pole for an
input end, or has signed longitudinal coordinate at least $`2` on it, the energy density of
$`u \circ \chi` for the datum {lean}`TauCeti.Floer.cappedPerturbation 1 0 H` with no neck at
{lean}`w` is the Jacobian determinant of $`\chi` times the energy density of
$`u : \mathbb{R} \times \mathbb{R} \to M` for the comparison datum $`K_R` at $`\chi(w)`. -/
theorem floerEnergyDensity_comp_realChart_endShift (ω : SmoothTwoForm I M)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) {q : Puncture}
    {R : ℝ} (hR : 2 ≤ R) {w : ℝ × ℝ} (hw : equivRealProdCLM.symm w = q.endCenter ∨
      2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) {u : ℝ × ℝ → M}
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.endShift (R - 1)) w)) :
    ω.floerEnergyDensity (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (R - 1))) w =
      (fderiv ℝ (realChart (q.endShift (R - 1))) w).det * ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u
        (realChart (q.endShift (R - 1)) w) := by
  have hK := mdifferentiable_cappedComparisonPerturbation_target hH hHs R
  rw [floerEnergyDensity_def, ← ω.perturbedMFDeriv_perturbationPullback_endShift (hH q) hR hw,
    ← floerEnergyDensity_def]
  exact ω.floerEnergyDensity_perturbationPullback
    ((q.contDiff_realChart_endShift (R - 1) (n := 1)).differentiable one_ne_zero w) hu
    ((hK _ 1).mdifferentiableAt) ((hK _ Complex.I).mdifferentiableAt)

omit [FiniteDimensional ℝ E] in
/-- *The energy on the caps of the PSS plane pieces.* For $`R \ge 2`, let $`\chi` be the translation
{lean}`TauCeti.ThricePuncturedSphere.Puncture.endShift q (R - 1)` by the neck length along the end
{lean}`q`. On a measurable set {lean}`Ω` of points which are the center $`c_q` of the end, its pole
for an input end, or have signed longitudinal coordinate at least $`2` on it, the energy of a map
$`u : \mathbb{R} \times \mathbb{R} \to M` for the comparison datum $`K_R` over $`\chi(\Omega)` is
the energy of $`u \circ \chi` for the datum {lean}`TauCeti.Floer.cappedPerturbation 1 0 H` with no
neck over {lean}`Ω`. -/
theorem integral_floerEnergyDensity_image_endShift (ω : SmoothTwoForm I M)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) {q : Puncture}
    {R : ℝ} (hR : 2 ≤ R) {Ω : Set (ℝ × ℝ)} (hΩm : MeasurableSet Ω)
    (hΩ : ∀ w ∈ Ω, equivRealProdCLM.symm w = q.endCenter ∨
      2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) {u : ℝ × ℝ → M}
    (hu : ∀ w ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.endShift (R - 1)) w)) :
    ∫ z in realChart (q.endShift (R - 1)) '' Ω, ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u z =
      ∫ w in Ω, ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (R - 1))) w :=
  integral_image_eq_integral_of_eq_abs_det_smul hΩm
    (realChart_injective (q.endShift_injective _)).injOn
    (fun w _ ↦ (q.contDiff_realChart_endShift (R - 1) (n := 1)).differentiable one_ne_zero w)
    fun w hw ↦ by
      rw [abs_of_nonneg (det_fderiv_realChart_nonneg (q.hasDerivAt_endShift _ _)), smul_eq_mul]
      exact ω.floerEnergyDensity_comp_realChart_endShift hH hHs hR (hΩ w hw) (hu w hw)

omit [FiniteDimensional ℝ E] in
/-- *Integrability of the energy on the caps of the PSS plane pieces.* For $`R \ge 2`, let $`\chi`
be the translation {lean}`TauCeti.ThricePuncturedSphere.Puncture.endShift q (R - 1)` by the neck
length along the end {lean}`q`. On a measurable set {lean}`Ω` of points which are the center $`c_q`
of the end, its pole for an input end, or have signed longitudinal coordinate at least $`2` on it,
the energy density of a map $`u : \mathbb{R} \times \mathbb{R} \to M` for the comparison datum
$`K_R` is integrable over $`\chi(\Omega)` exactly when the energy density of $`u \circ \chi` for the
datum {lean}`TauCeti.Floer.cappedPerturbation 1 0 H` with no neck is integrable over {lean}`Ω`. This
is the integrability counterpart of
{name}`TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image_endShift`. -/
theorem integrableOn_floerEnergyDensity_image_endShift_iff (ω : SmoothTwoForm I M)
    (hH : ∀ r, Periodic (H r) 1)
    (hHs : ∀ r, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r))) {q : Puncture}
    {R : ℝ} (hR : 2 ≤ R) {Ω : Set (ℝ × ℝ)} (hΩm : MeasurableSet Ω)
    (hΩ : ∀ w ∈ Ω, equivRealProdCLM.symm w = q.endCenter ∨
      2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) {u : ℝ × ℝ → M}
    (hu : ∀ w ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (realChart (q.endShift (R - 1)) w)) :
    IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u)
        (realChart (q.endShift (R - 1)) '' Ω) ↔
      IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
        (u ∘ realChart (q.endShift (R - 1)))) Ω :=
  integrableOn_image_iff_of_eq_abs_det_smul hΩm
    (realChart_injective (q.endShift_injective _)).injOn
    (fun w _ ↦ (q.contDiff_realChart_endShift (R - 1) (n := 1)).differentiable one_ne_zero w)
    fun w hw ↦ by
      rw [abs_of_nonneg (det_fderiv_realChart_nonneg (q.hasDerivAt_endShift _ _)), smul_eq_mul]
      exact ω.floerEnergyDensity_comp_realChart_endShift hH hHs hR (hΩ w hw) (hu w hw)

/-- *The Floer equation on the pair-of-pants piece.* For $`R \ge 2` and $`T \le R + 1`, at a point
{lean}`z` of the truncation $`S_T` of the pair of pants, if
$`u : \mathbb{R} \times \mathbb{R} \to M` solves the Floer equation of the comparison family at
{lean}`z`, then it solves there the Floer equation of the pair-of-pants perturbation
{lean}`TauCeti.Floer.pairOfPantsPerturbation H` for the capped structure
{lean}`TauCeti.SmoothTwoForm.Compatible.cappedAlmostComplex h₀ J hJ 1 T` with neck length {lean}`T`,
which is the pair-of-pants structure on $`S_T`. -/
theorem isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation
    (ω : SmoothTwoForm I M) {J₀ : SmoothAlmostComplexStructure I M} (h₀ : ω.Compatible J₀)
    {J : Puncture → ℝ → SmoothAlmostComplexStructure I M} {hJ : ∀ q t, ω.Tames (J q t)}
    {R T : ℝ} (hR : 2 ≤ R) (hRT : T ≤ R + 1) {z : ℝ × ℝ}
    (hz : equivRealProdCLM.symm z ∈ truncation T) {u : ℝ × ℝ → M}
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedComparisonAlmostComplex J hJ R
        (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
      (ω.perturbedMFDeriv (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
        u z).toLinearMap := by
  have hK := cappedComparisonPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation H hR hRT hz
  rwa [h₀.cappedComparisonAlmostComplex_eq_cappedAlmostComplex_of_mem_truncation J hJ hR hRT hz,
    ω.perturbedMFDeriv_congr_perturbation u
      (Ks' := fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (Kt' := fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
      (by rw [hK]) (by rw [hK])] at h

omit [FiniteDimensional ℝ E] in
/-- *The energy density on the pair-of-pants piece.* For $`R \ge 2` and $`T \le R + 1`, at a point
{lean}`z` of the truncation $`S_T` of the pair of pants, the energy density of a map
$`u : \mathbb{R} \times \mathbb{R} \to M` for the comparison datum $`K_R` is its energy density for
the pair-of-pants perturbation {lean}`TauCeti.Floer.pairOfPantsPerturbation H`. -/
theorem floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (ω : SmoothTwoForm I M)
    {R T : ℝ} (hR : 2 ≤ R) (hRT : T ≤ R + 1) {z : ℝ × ℝ}
    (hz : equivRealProdCLM.symm z ∈ truncation T) (u : ℝ × ℝ → M) :
    ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u z =
      ω.floerEnergyDensity (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) u z := by
  have hK := cappedComparisonPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation H hR hRT hz
  exact ω.floerEnergyDensity_congr_perturbation u (by rw [hK]) (by rw [hK])

end TauCeti.SmoothTwoForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}
  {J₀ : SmoothAlmostComplexStructure I M} {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}
  {e : M → F}

/-- *Solutions of the comparison family in a closed manifold converge on the pair of pants,
uniformly along the long necks.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold
{lean}`M`, let $`H_q` be period-one $`C^3` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be
{lean}`ω`-compatible, and let $`J_q(t)` be period-one {lean}`ω`-tame end structures which are $`C^2`
on $`\mathbb{R} \times M`. Fix a truncation $`S_T` of the pair of pants, a compact window
$`D \subseteq S_T` and an injective differentiable $`e : M \to F`. On {lean}`D` let the capped
structure with neck length {lean}`T`, which is the pair-of-pants structure there, be uniformly tame
with respect to {lean}`e`, $`c \, \|de(v)\|^2 \le \omega(v, J v)` with $`c > 0`, and let the
pushforwards through {lean}`e` of the Hamiltonian vector fields of the two components of the
pair-of-pants perturbation be at most {lean}`L`. There is a threshold $`\delta > 0` with the
following property. Let $`u_k` be $`C^3` maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into {lean}`M` solving the
Floer equation $`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)` of the comparison
family, with $`R_k \ge 2` and $`T \le R_k + 1`, integrable symplectic area density and area
$`\int u^* \omega \le A`, and let $`\Omega \subseteq D` be open. Then there are a subsequence
$`\varphi` and a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})` such that, along $`\varphi`, every disc about
a point of $`Z` eventually carries Floer energy at least $`\delta` for the pair-of-pants
perturbation, the energy densities are uniformly bounded on every compact subset of
$`\Omega \setminus Z`, and the solutions converge on $`\Omega \setminus Z` to a continuous map $`v`,
locally uniformly after applying {lean}`e` and pointwise in {lean}`M`. The parameters $`R_k` need
not be bounded. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (T : ℝ) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (hDT : D ⊆ equivRealProdCLM.symm ⁻¹' truncation T)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I)
        x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω →
      Ω ⊆ D → (∀ k, 2 ≤ R k) → (∀ k, T ≤ R k + 1) →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u (φ n)) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n)) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) := by
  -- On `S_T` the family is the pair-of-pants datum with the fixed structure of neck length `T`.
  -- Each component `z ↦ K_z(w)` of the pair-of-pants perturbation is `C³` jointly in `z ∈ S` and
  -- the target point, so its Hamiltonian vector field is `C²` in every chart.
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (Ks := fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I)
    (J := fun z ↦
      (h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt)
    he he_inj isOpen_thricePuncturedSphereReal hD
    (hDT.trans (preimage_truncation_subset_thricePuncturedSphereReal T))
    (fun α ↦ (h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs T α).mono
      (prod_mono (subset_univ _) subset_rfl))
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt fun z hz x ↦
      (contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x 1).of_le (by norm_num))
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt fun z hz x ↦
      (contMDiffAt_uncurry_pairOfPantsPerturbation hH hHs hz x Complex.I).of_le (by norm_num))
    (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 T _) x)
    hc hJc hLs hLt
  refine ⟨δ, hδ, fun Ω R u A hΩ hΩT hR2 hRT hu hfl hA harea ↦ ?_⟩
  -- The Floer energy over `Ω` is at most `A + 2 (B₀ + B₁ + B_∞)`.
  have hE (k : ℕ) : ∫ z in Ω, ω.floerEnergyDensity
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z ≤
        A + 2 * ∑ q, B q := by
    rw [setIntegral_congr_fun hΩ.measurableSet fun z hz ↦
      (ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (hR2 k) (hRT k)
        (hDT (hΩT hz)) (u k)).symm]
    exact hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hB (by linarith [hR2 k]) ((hu k).of_le (by norm_num))
      (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
      (hfl k) (hA k) (harea k) Ω
  -- A solution of finite area has finite energy.
  have hint (k : ℕ) := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH
    (fun q ↦ (hHs q).of_le (by norm_num)) (R k) ((hu k).of_le (by norm_num))).2 (hA k)
  exact hconv hΩ hΩT (fun k ↦ (hu k).contMDiffOn)
    (fun k z hz ↦ ω.isComplexLinearMap_perturbedMFDeriv_pairOfPantsPerturbation_of_mem_truncation
      h₀ (hR2 k) (hRT k) (hDT (hΩT hz)) (hfl k z))
    (fun k ↦ (hint k).integrableOn.congr_fun (fun z hz ↦
      ω.floerEnergyDensity_cappedComparisonPerturbation_of_mem_truncation (hR2 k) (hRT k)
        (hDT (hΩT hz)) (u k)) hΩ.measurableSet)
    hE

/-- *The translated solutions in a closed manifold converge on the caps of the PSS planes, uniformly
along the long necks.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let
$`H_q` be period-one $`C^3` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be
{lean}`ω`-compatible, and let $`J_q(t)` be period-one {lean}`ω`-tame end structures which are $`C^2`
on $`\mathbb{R} \times M`. Fix an end {lean}`q`, a compact window
$`D \subseteq \mathbb{R} \times \mathbb{R}` of the plane and an injective differentiable
$`e : M \to F`. On {lean}`D` let the capped structure with no neck be uniformly tame with respect to
{lean}`e`, $`c \, \|de(v)\|^2 \le \omega(v, J v)` with $`c > 0`, and let the pushforwards through
{lean}`e` of the Hamiltonian vector fields of the two components of the datum
{lean}`TauCeti.Floer.cappedPerturbation 1 0 H` with no neck be at most {lean}`L`. There is a
threshold $`\delta > 0` with the following property. Let $`u_k` be $`C^3` maps of the plane chart
$`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into {lean}`M` solving the
Floer equation $`(du - X_{K_{R_k}})^{0,1} = 0` for the structures $`J_{R_k}(z, u)` of the comparison
family, with $`R_k \ge 2`, integrable symplectic area density and area $`\int u^* \omega \le A`.
Read them beyond the necks of length $`R_k - 1` through the translations
{forward_lean}`χₖ = TauCeti.ThricePuncturedSphere.Puncture.endShift q (Rₖ - 1)` along the end
{lean}`q`. Let $`\Omega \subseteq D` be open, made of points that are the center $`c_q` of the end
{lean}`q`, its pole for an input end, or have signed longitudinal coordinate at least $`2` on it.
Then there are a subsequence $`\varphi` and a finite set $`Z \subseteq \Omega` with
$`\#Z \cdot \delta \le A + 2 (B_0 + B_1 + B_{\infty})` such that, along $`\varphi`, every disc about
a point of $`Z` eventually carries Floer energy of $`u_{\varphi n} \circ \chi_{\varphi n}` at least
$`\delta` for the datum with no neck, these energy densities are uniformly bounded on every compact
subset of $`\Omega \setminus Z`, and the maps $`u_{\varphi n} \circ \chi_{\varphi n}` converge on
$`\Omega \setminus Z` to a continuous map $`v`, locally uniformly after applying {lean}`e` and
pointwise in {lean}`M`. The parameters $`R_k` need not be bounded. Points of the plane whose signed
longitudinal coordinate is less than $`2`, on its cylindrical end below the cap, are not covered. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_cappedComparison
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (q : Puncture) {D : Set (ℝ × ℝ)}
    (hD : IsCompact D) (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e)
    {c L : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ z ∈ D, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ w ∈ Ω, equivRealProdCLM.symm w = q.endCenter ∨
        2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) →
      (∀ k, 2 ≤ R k) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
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
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset (ℝ × ℝ), ↑Z ⊆ Ω ∧
        Z.card * δ ≤ A + 2 * ∑ q, B q ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ A', ∀ n, ∀ y ∈ C, ω.floerEnergyDensity
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
          (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) y ≤ A') ∧
        ∃ v : ℝ × ℝ → M, ContinuousOn v (Ω \ ↑Z) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))) (e ∘ v) atTop
            (Ω \ ↑Z) ∧
          ∀ z ∈ Ω \ ↑Z,
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) z) atTop
              (𝓝 (v z)) := by
  -- The plane pieces carry the fixed data with no neck, which are smooth on the whole plane.
  have hK (w : ℂ) (z : ℝ × ℝ) (_ : z ∈ (univ : Set (ℝ × ℝ))) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) ((2 : ℕ∞) + 1)
        (uncurry fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x w) (z, x) :=
    (contMDiff_cappedPerturbation_apply hH hHs 1 0 w).contMDiffAt
  have hHs1 (r : Puncture) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H r)) :=
    (hHs r).of_le (by norm_num)
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset
    (Ks := fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
    (J := fun z ↦
      (h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt)
    he he_inj isOpen_univ hD (subset_univ D)
    (h₀.contDiffOn_almostComplexInChartAt_cappedAlmostComplex hJ hJp hJs 0)
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (hK 1))
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (hK Complex.I))
    (fun z _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_cappedAlmostComplex J hJ 1 0 _) x)
    hc hJc hLs hLt
  refine ⟨δ, hδ, fun Ω R u A hΩ hΩD hΩq hR2 hu hfl hA harea ↦ ?_⟩
  have hud (k : ℕ) (z : ℝ × ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (u k) z :=
    ((hu k).mdifferentiable (by norm_num)) z
  have hχ (k : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k ∘ realChart (q.endShift (R k - 1))) :=
    (hu k).comp (q.contDiff_realChart_endShift (R k - 1)).contMDiff
  -- The energy of the translated map over `Ω` is the energy of the solution over `χₖ(Ω)`.
  have hE (k : ℕ) : ∫ w in Ω, ω.floerEnergyDensity
      (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
      (u k ∘ realChart (q.endShift (R k - 1))) w ≤ A + 2 * ∑ q, B q := by
    rw [← ω.integral_floerEnergyDensity_image_endShift hH hHs1 (hR2 k) hΩ.measurableSet hΩq
      fun w _ ↦ hud k _]
    exact hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs1 hB
      (by linarith [hR2 k]) ((hu k).of_le (by norm_num))
      (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ _)
      (hfl k) (hA k) (harea k) _
  -- The energy density of the translated map is continuous, so integrable on the compact `D`.
  have hint0 (k : ℕ) : IntegrableOn (ω.floerEnergyDensity
      (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) x Complex.I)
      (u k ∘ realChart (q.endShift (R k - 1)))) Ω :=
    (((ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_univ
      ((hχ k).of_le (by norm_num)).contMDiffOn
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (hK 1) α).continuousOn)
      (fun α ↦ (hω.contDiffOn_hamiltonianVectorFieldInChartAt (hK Complex.I) α).continuousOn)).mono
        (subset_univ D)).integrableOn_compact hD).mono_set hΩD
  exact hconv hΩ hΩD (fun k ↦ (hχ k).contMDiffOn)
    (fun k w hw ↦ ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_endShift h₀ (hJp q) hH hHs1
      (hR2 k) (hΩq w hw) (hud k _) (hfl k _))
    hint0 hE

/-- *Compactness at the long-neck end of the capped comparison family in a closed manifold.* Let
{lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let $`H_q` be period-one
$`C^3` Hamiltonians with $`|H_q| \le B_q`, let {lean}`J₀` be {lean}`ω`-compatible, and let $`J_q(t)`
be period-one {lean}`ω`-tame end structures which are $`C^2` on $`\mathbb{R} \times M`. Fix a
truncation $`S_T` of the pair of pants with a compact window $`D_0 \subseteq S_T`, compact windows
$`D_q \subseteq \mathbb{R} \times \mathbb{R}` of the plane for the three PSS planes, and an
injective differentiable $`e : M \to F`. Let the limit structures be uniformly tame with respect to
{lean}`e`, $`c \, \|de(v)\|^2 \le \omega(v, J v)` with $`c > 0`: the capped structure with neck
length {lean}`T`, which is the pair-of-pants structure, on {lean}`D₀`, and the capped structure with
no neck on each $`D_q`. Let the pushforwards through {lean}`e` of the Hamiltonian vector fields of
the two components of the limit data be at most {lean}`L`: the pair-of-pants perturbation on
{lean}`D₀`, and the datum {lean}`TauCeti.Floer.cappedPerturbation 1 0 H` with no neck on each
$`D_q`. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be $`C^3` maps of
the plane chart $`\mathbb{R} \times \mathbb{R} \cong \mathbb{C}` of the three-pole sphere into
{lean}`M` solving the Floer equation of the comparison family at parameters $`R_k \ge 2` with
$`T \le R_k + 1`, with integrable symplectic area density and area $`\int u^* \omega \le A`. Let
$`\Omega \subseteq D_0` be open, and for each end $`q` let $`\Omega'_q \subseteq D_q` be open, made
of points that are the center $`c_q` of the end $`q`, its pole for an input end, or have signed
longitudinal coordinate at least $`2` on it. Then along a single subsequence $`\varphi` the maps
$`u_{\varphi n}` converge on the pair of pants $`\Omega` off a finite set $`Z`, and for each end
$`q` the translated maps $`u_{\varphi n} \circ \chi_{q, \varphi n}`, for the translations
$`\chi_{q,k}`, given by {forward}`TauCeti.ThricePuncturedSphere.Puncture.endShift` applied to $`q`
and $`R_k - 1` along the end, converge on the part $`\Omega'_q` of the cap of the PSS plane off a
finite set $`Z'_q`, where $`\#Z \cdot \delta` and every $`\#Z'_q \cdot \delta` are at most
$`A + 2 (B_0 + B_1 + B_{\infty})`. The limits are continuous, and the convergence is locally uniform
after applying {lean}`e` and pointwise in {lean}`M`. For $`R_k \to \infty` the capped sphere breaks
into the pair of pants and the three PSS planes; on each plane this covers only the cap, not the
cylindrical end below it. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_longNeck
    (hω : ω.IsNondegenerate) (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (T : ℝ) {D₀ : Set (ℝ × ℝ)}
    {D : Puncture → Set (ℝ × ℝ)} (hD₀ : IsCompact D₀)
    (hD₀T : D₀ ⊆ equivRealProdCLM.symm ⁻¹' truncation T) (hD : ∀ q, IsCompact (D q))
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {c L : ℝ} (hc : 0 < c)
    (hJcT : ∀ z ∈ D₀, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
        ((h₀.cappedAlmostComplex J hJ 1 T (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLsT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y 1)
        x)‖ ≤ L)
    (hLtT : ∀ z ∈ D₀, ∀ x, ‖mvfderiv I e x
      (ω.hamiltonianVectorField
        (fun y ↦ pairOfPantsPerturbation H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L)
    (hJc : ∀ q, ∀ z ∈ D q, ∀ x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v
      ((h₀.cappedAlmostComplex J hJ 1 0 (equivRealProdCLM.symm z)).almostComplexStructureAt x v))
    (hLs : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y 1) x)‖ ≤ L)
    (hLt : ∀ q, ∀ z ∈ D q, ∀ x, ‖mvfderiv I e x (ω.hamiltonianVectorField
      (fun y ↦ cappedPerturbation 1 0 H (equivRealProdCLM.symm z) y Complex.I) x)‖ ≤ L) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃Ω' : Puncture → Set (ℝ × ℝ)⦄ ⦃R : ℕ → ℝ⦄
      ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D₀ → (∀ q, IsOpen (Ω' q)) → (∀ q, Ω' q ⊆ D q) →
      (∀ q, ∀ w ∈ Ω' q, equivRealProdCLM.symm w = q.endCenter ∨
        2 ≤ q.endSign * (q.endCoord (equivRealProdCLM.symm w)).re) →
      (∀ k, 2 ≤ R k) → (∀ k, T ≤ R k + 1) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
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
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (Z' : Puncture → Finset (ℝ × ℝ)) (v : ℝ × ℝ → M)
        (v' : Puncture → ℝ × ℝ → M), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A + 2 * ∑ q, B q ∧ ContinuousOn v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z))) ∧
        ∀ q, ↑(Z' q) ⊆ Ω' q ∧ (Z' q).card * δ ≤ A + 2 * ∑ q, B q ∧
          ContinuousOn (v' q) (Ω' q \ ↑(Z' q)) ∧
          TendstoLocallyUniformlyOn
            (fun n ↦ e ∘ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1)))) (e ∘ v' q) atTop
            (Ω' q \ ↑(Z' q)) ∧
          ∀ z ∈ Ω' q \ ↑(Z' q),
            Tendsto (fun n ↦ (u (φ n) ∘ realChart (q.endShift (R (φ n) - 1))) z) atTop
              (𝓝 (v' q z)) := by
  obtain ⟨δc, hδc, hcore⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_subseq_off_finset_cappedComparison_truncation
      hω h₀ hJ hJp hJs hH hHs hB T hD₀ hD₀T he he_inj hc hJcT hLsT hLtT
  choose δp hδp hplane using fun q ↦
    exists_pos_forall_tendstoLocallyUniformlyOn_comp_endShift_subseq_off_finset_cappedComparison
      hω h₀ hJ hJp hJs hH hHs hB q (hD q) he he_inj hc (hJc q) (hLs q) (hLt q)
  set δ := min δc (min (δp .zero) (min (δp .one) (δp .inf)))
  refine ⟨δ, lt_min hδc (lt_min (hδp _) (lt_min (hδp _) (hδp _))),
    fun Ω Ω' R u A hΩ hΩT hΩ' hΩ'D hΩ'q hR2 hRT hu hfl hA harea ↦ ?_⟩
  have hcard {δ' : ℝ} (hδ' : δ ≤ δ') {Z₀ : Finset (ℝ × ℝ)} (h : Z₀.card * δ' ≤ A + 2 * ∑ q, B q) :
      Z₀.card * δ ≤ A + 2 * ∑ q, B q :=
    (mul_le_mul_of_nonneg_left hδ' (Nat.cast_nonneg _)).trans h
  -- Compactness on the pair of pants, then on the caps of the three PSS planes along further
  -- subsequences.
  obtain ⟨φ₀, hφ₀, Z, hZ, hZE, -, -, v, hvc, hv, hvp⟩ :=
    hcore hΩ hΩT hR2 hRT hu hfl hA harea
  obtain ⟨φ₁, hφ₁, Z₀, hZ₀, hZ₀E, -, -, v₀, hv₀c, hv₀, hv₀p⟩ :=
    hplane .zero (hΩ' .zero) (hΩ'D .zero) (hΩ'q .zero) (fun k ↦ hR2 (φ₀ k))
      (fun k ↦ hu (φ₀ k)) (fun k ↦ hfl (φ₀ k)) (fun k ↦ hA (φ₀ k))
      (fun k ↦ harea (φ₀ k))
  obtain ⟨φ₂, hφ₂, Z₁, hZ₁, hZ₁E, -, -, v₁, hv₁c, hv₁, hv₁p⟩ :=
    hplane .one (hΩ' .one) (hΩ'D .one) (hΩ'q .one) (fun k ↦ hR2 (φ₀ (φ₁ k)))
      (fun k ↦ hu (φ₀ (φ₁ k))) (fun k ↦ hfl (φ₀ (φ₁ k))) (fun k ↦ hA (φ₀ (φ₁ k)))
      (fun k ↦ harea (φ₀ (φ₁ k)))
  obtain ⟨φ₃, hφ₃, Z₂, hZ₂, hZ₂E, -, -, v₂, hv₂c, hv₂, hv₂p⟩ :=
    hplane .inf (hΩ' .inf) (hΩ'D .inf) (hΩ'q .inf) (fun k ↦ hR2 (φ₀ (φ₁ (φ₂ k))))
      (fun k ↦ hu (φ₀ (φ₁ (φ₂ k)))) (fun k ↦ hfl (φ₀ (φ₁ (φ₂ k))))
      (fun k ↦ hA (φ₀ (φ₁ (φ₂ k))))
      (fun k ↦ harea (φ₀ (φ₁ (φ₂ k))))
  have h₁₂₃ := (hφ₁.comp (hφ₂.comp hφ₃)).tendsto_atTop
  have h₂₃ := (hφ₂.comp hφ₃).tendsto_atTop
  refine ⟨φ₀ ∘ φ₁ ∘ φ₂ ∘ φ₃, Z, fun q ↦ match q with | .zero => Z₀ | .one => Z₁ | .inf => Z₂, v,
    fun q ↦ match q with | .zero => v₀ | .one => v₁ | .inf => v₂,
    hφ₀.comp (hφ₁.comp (hφ₂.comp hφ₃)), hZ, hcard (min_le_left _ _) hZE, hvc,
    (hv.comp_tendsto h₁₂₃ :), fun z hz ↦ (hvp z hz).comp h₁₂₃, ?_⟩
  rintro (_ | _ | _)
  · exact ⟨hZ₀, hcard ((min_le_right _ _).trans (min_le_left _ _)) hZ₀E, hv₀c,
      (hv₀.comp_tendsto h₂₃ :), fun z hz ↦ (hv₀p z hz).comp h₂₃⟩
  · exact ⟨hZ₁, hcard ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      hZ₁E, hv₁c, (hv₁.comp_tendsto hφ₃.tendsto_atTop :),
      fun z hz ↦ (hv₁p z hz).comp hφ₃.tendsto_atTop⟩
  · exact ⟨hZ₂, hcard ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      hZ₂E, hv₂c, hv₂, hv₂p⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
