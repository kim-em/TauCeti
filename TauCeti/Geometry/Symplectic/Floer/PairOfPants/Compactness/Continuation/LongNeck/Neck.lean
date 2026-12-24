/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Neck
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Reading
import TauCeti.Geometry.Symplectic.Floer.Manifold.Germ
import TauCeti.Geometry.Symplectic.Floer.Manifold.Pullback
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Integral
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuation cylinders breaking off along the necks of the continuation family

Continuation maps intertwine the pair-of-pants products of two choices of end Hamiltonians. The
homotopy that proves it counts the pairs of pants $`S = \mathbb{C} \setminus \{0, 1\}` with
continuation necks on their ends: the perturbations $`K_L` =
{name}`TauCeti.Floer.pairOfPantsContinuationPerturbation` applied to $`G`, $`H` and $`L`, with necks
at the positions $`L_q` from the inner Hamiltonians $`G_q` to the outer ones $`H_q`, and the
structures $`J_L` = {name}`TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex`
built from $`h_0`, $`J_1`, $`J_2`, $`hJ_1`, $`hJ_2` and $`L`. As every $`L_q \to \infty` the surface
breaks into the pair of pants with the inner data $`G`, $`J_1` and a continuation cylinder on each
end. In a closed manifold, the limit on the pair of pants is in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.LimitOrbit`,
the translated solutions converge on compact windows of the necks
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck`), and the
Floer cylinders of $`G_q` and of $`H_q` breaking off on either side of the necks are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Continuation.LongNeck.Breaking`.
This file finds the continuation cylinders on the whole necks.

Read the end $`q` in its positive end chart $`\varphi'_q` ({name}`TauCeti.Floer.positiveEndChart`),
in which its signed longitudinal coordinate is the first coordinate $`s`, at the neck position:
$`w(z) = u(\varphi'_q(z + (L_q, 0)))`.

* *The datum on a neck.* Past the collar, $`s \ge 2`, the pullback of $`K_L` along $`\varphi'_q` is
  $`C'_q(s - L_q, t) dt`, where $`C'_q` is the continuation homotopy
  ({name}`TauCeti.Floer.continuationHomotopy`) from the positive end Hamiltonian $`G'_q` =
  {name}`TauCeti.Floer.positiveEndHamiltonian` of $`G` and $`q` to
  $`H'_q = \operatorname{positiveEndHamiltonian}(H, q)`
  ({forward}`TauCeti.Floer.perturbationPullback_pairOfPantsContinuationPerturbation_positiveEndChart`).
  The structure there is the continuation homotopy $`J^c_q(s - L_q, \pm t)` from $`J_1 q` to
  $`J_2 q`
  ({name}`TauCeti.SmoothTwoForm.Compatible.pairOfPantsContinuationAlmostComplex_positiveEndChart`).
* *The readings at the necks are continuation bands.* So on the band $`s \ge 2 - L_q` the reading
  $`w` solves the continuation equation of $`C'_q` for the structures $`J^c_q(s, \pm t)`, whatever
  the neck position, and its energy over a band is the energy of $`u` over the image of the band,
  which the energy identity of the family bounds by $`A + \sum_q (B_q + \Delta_q)`, for solutions of
  topological energy at most $`A` with $`|G_q|, |H_q| \le B_q` and $`|H_q - G_q| \le \Delta_q`.
* *The bands break off continuation cylinders.* When $`L_q \to \infty`, the theorem on long
  continuation necks (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_continuationHomotopy)}`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_continuationHomotopy`)
  applies to the readings, made smooth on the whole cylinder by truncating the height smoothly below
  ({name}`TauCeti.Floer.exists_contMDiff_eventuallyEq_comp_positiveEndChart_add`).

## Main results

* {forward}`TauCeti.Floer.perturbationPullback_pairOfPantsContinuationPerturbation_positiveEndChart`:
  past the collar, the datum with continuation necks read in a positive end chart is
  $`C'_q(s - L_q, t) dt`; read at the neck position it is $`C'_q(s, t) dt`
  ({forward}`TauCeti.Floer.perturbationPullback_pairOfPantsContinuationPerturbation_positiveEndChart_add`).
* {forward (full := TauCeti.SmoothTwoForm.Compatible.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_neck_pantsContinuation)}`isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_neck_pantsContinuation`,
  in the namespace {name}`TauCeti.SmoothTwoForm.Compatible`: the reading at the neck position of a
  solution of the family solves the continuation equation of $`C'_q` and $`J^c_q(s, \pm t)`.
* {forward (full := TauCeti.SmoothTwoForm.Compatible.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck)}`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck`,
  in the namespace {name}`TauCeti.SmoothTwoForm.Compatible`: for neck positions $`L_k q \to \infty`,
  a subsequence of the readings at the neck positions converges locally uniformly after applying a
  $`C^1` embedding $`e : M \to F` (in $`C^0`, not in $`C^1`), off the translates $`Z + (0, n)` of a
  finite set $`Z` with $`\#Z \cdot \delta \le A + \sum_q (B_q + \Delta_q)`, to a $`C^1` continuation
  cylinder of $`C'_q` and $`J^c_q(s, \pm t)` which runs from an orbit of $`G'_q` to an orbit of
  $`H'_q`.

Matching the end orbits of the limit with those of the Floer cylinders on either side of the neck,
choosing the heights so that no energy is lost between the levels, and the bubbles at the points of
$`Z` are not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compatibility of the pair-of-pants product with continuation maps.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and Floer breaking.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Section 10.9 (gluing and the limits of glued domains).
-/

public section

open Bundle Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.Floer

variable {M : Type*} {G H : Puncture → ℝ → M → ℝ}

/-- *The datum on a neck, in a positive end chart.* Past the collar of the end {lean}`q`, at a point
{lean}`ζ` of its positive end chart $`\varphi'_q` with {lean}`2 ≤ ζ.1`, the pullback along
$`\varphi'_q` of the datum with continuation necks at the positions {lean}`L` is
$`C'_q(s - L_q, t) dt`, where $`C'_q` is the continuation homotopy from the positive end Hamiltonian
of the inner Hamiltonians {lean}`G` to that of the outer Hamiltonians {lean}`H`: it sends a tangent
vector {lean}`v` to $`v_2 \cdot C'_q(\zeta_1 - L_q, \zeta_2)`. -/
theorem perturbationPullback_pairOfPantsContinuationPerturbation_positiveEndChart
    (L : Puncture → ℝ) {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1) (v : ℝ × ℝ) (x : M) :
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L
          (equivRealProdCLM.symm z) x Complex.I) v ζ x =
      v.2 * continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)
        (ζ.1 - L q, ζ.2) x := by
  have hre : (equivRealProdCLM.symm (q.endSign • ζ)).re = q.endSign * ζ.1 := by
    simp [equivRealProdCLM_symm_apply]
  have him : (equivRealProdCLM.symm (q.endSign • ζ)).im = q.endSign * ζ.2 := by
    simp [equivRealProdCLM_symm_apply]
  have hss : q.endSign * (q.endSign * ζ.1) = ζ.1 := by
    rw [← mul_assoc, q.endSign_mul_self, one_mul]
  have hpos : 0 < q.endSign * (equivRealProdCLM.symm (q.endSign • ζ)).re := by
    rw [hre, hss]
    linarith
  rw [perturbationPullback_positiveEndChart,
    perturbationPullback_endChart_eq_cylindricalEndLift (pairOfPantsContinuationPerturbation G H L)]
  beta_reduce
  rw [pairOfPantsContinuationPerturbation_cylindricalEndLift_of_pos hG hH hpos, hre, him, hss,
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  simp only [continuationHomotopy_def, positiveEndHamiltonian_apply, equivRealProdCLM_symm_apply,
    add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add]
  ring

/-- *The datum on a neck, at the neck position.* Read in the positive end chart $`\varphi'_q` of the
end {lean}`q` at the neck position, $`z \mapsto \varphi'_q(z + (L_q, 0))`, the datum with
continuation necks at the positions {lean}`L` is, at a point {lean}`z` with $`2 \le z_1 + L_q`, the
continuation homotopy $`C'_q(s, t) dt` from the positive end Hamiltonian of {lean}`G` to that of
{lean}`H`: its pullback sends a tangent vector {lean}`v` to $`v_2 \cdot C'_q(z)`, whatever the neck
position. -/
theorem perturbationPullback_pairOfPantsContinuationPerturbation_positiveEndChart_add
    (L : Puncture → ℝ) {q : Puncture} (hG : Periodic (G q) 1) (hH : Periodic (H q) 1)
    {z : ℝ × ℝ} (hz : 2 ≤ z.1 + L q) (v : ℝ × ℝ) (x : M) :
    perturbationPullback (fun z ↦ positiveEndChart q (z + (L q, 0)))
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L
          (equivRealProdCLM.symm z) x Complex.I) v z x =
      v.2 * continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q) z x := by
  rw [perturbationPullback_comp_add_right,
    perturbationPullback_pairOfPantsContinuationPerturbation_positiveEndChart L hG hH
      (by simpa using hz)]
  simp

/-- The $`ds` and $`dt` components of the datum on a neck at the neck position are $`0` and
$`C'_q(z)`. -/
private theorem perturbationPullback_stdComplexLine_neck (L : Puncture → ℝ) {q : Puncture}
    (hG : Periodic (G q) 1) (hH : Periodic (H q) 1) {z : ℝ × ℝ} (hz : 2 ≤ z.1 + L q) :
    perturbationPullback (fun z ↦ positiveEndChart q (z + (L q, 0)))
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L
          (equivRealProdCLM.symm z) x Complex.I) stdComplexLineReal z = (fun _ ↦ 0) ∧
    perturbationPullback (fun z ↦ positiveEndChart q (z + (L q, 0)))
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L
          (equivRealProdCLM.symm z) x Complex.I) stdComplexLineImag z =
      continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q) z := by
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
    rw [perturbationPullback_pairOfPantsContinuationPerturbation_positiveEndChart_add L hG hH hz]
  · simp [stdComplexLineReal_eq]
  · simp [stdComplexLineImag_eq]

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm.Compatible

open Floer

variable {E X M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] {I : ModelWithCorners ℝ E X} [TopologicalSpace M] [ChartedSpace X M]
  [IsManifold I (⊤ : ℕ∞) M] {G H : Puncture → ℝ → M → ℝ} {σ : SmoothTwoForm I M}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- *On the necks the ends of the continuation family solve a continuation equation.* Let
{lean}`J₁ q`, {lean}`J₂ q` have period one, and let {lean}`G`, {lean}`H` be period-one $`C^1`
Hamiltonians. Let {lean}`u` solve the Floer equation of the continuation family for the neck
positions {lean}`L` at the point $`\varphi'_q(z + (L_q, 0))` of the end {lean}`q`, with
$`2 \le z_1 + L_q`. Then the reading $`w(z) = u(\varphi'_q(z + (L_q, 0)))` at the neck position
solves at {lean}`z` the continuation equation
$`\partial_s w + J^c_q(s, \pm t)(w)\,(\partial_t w - X_{C'_q(s, t)}(w)) = 0`, where $`J^c_q` is the
continuation homotopy from {lean}`J₁ q` to {lean}`J₂ q` and $`C'_q` the continuation homotopy from
$`G'_q = \operatorname{positiveEndHamiltonian}(G, q)` to
$`H'_q = \operatorname{positiveEndHamiltonian}(H, q)`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_neck_pantsContinuation
    (h₀ : σ.Compatible J₀) (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) {q : Puncture}
    (hJ₁p : Periodic (J₁ q) 1) (hJ₂p : Periodic (J₂ q) 1)
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q))) {L : Puncture → ℝ}
    {u : ℝ × ℝ → M} {z : ℝ × ℝ} (h2 : 2 ≤ z.1 + L q)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (positiveEndChart q (z + (L q, 0))))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L ⟨equivRealProdCLM.symm
        (positiveEndChart q (z + (L q, 0))), positiveEndChart_mem_thricePuncturedSphereReal
          (by simp only [Prod.fst_add]; linarith)⟩).almostComplexStructureAt
        (u (positiveEndChart q (z + (L q, 0)))))
      (σ.perturbedMFDeriv
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x Complex.I)
        u (positiveEndChart q (z + (L q, 0)))).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((h₀.continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q)
        (z.1, q.endSign * z.2)).almostComplexStructureAt (u (positiveEndChart q (z + (L q, 0)))))
      (σ.perturbedMFDeriv (fun _ _ ↦ 0)
        (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
        (fun z ↦ u (positiveEndChart q (z + (L q, 0)))) z).toLinearMap := by
  have hS : positiveEndChart q (z + (L q, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by simp only [Prod.fst_add]; linarith)
  -- At `φ'_q(z + (L_q, 0))` the structure of the family is the continuation homotopy at
  -- `(z.1, ±z.2)`.
  rw [h₀.pairOfPantsContinuationAlmostComplex_positiveEndChart J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p L
    (by simpa only [Prod.fst_add] using h2) hS] at hfl
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, add_zero] at hfl
  -- The reading is holomorphic, and it pulls the datum back to `C'_q(s, t) dt`.
  have hφ := hasFDerivAt_positiveEndChart_add q (L q, 0) z
  have h' := σ.isComplexLinearMap_perturbedMFDeriv_perturbationPullback hφ.differentiableAt hu
    (mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L hS _ 1)
    (mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L hS _ Complex.I)
    (by rw [hφ.fderiv]; exact isComplexLinearMap_fderiv_positiveEndChart q _) hfl
  obtain ⟨hs, ht⟩ := perturbationPullback_stdComplexLine_neck L (hG q) (hH q) (z := z) h2
  rwa [σ.perturbedMFDeriv_congr_perturbation _ (Ks' := fun _ _ ↦ 0)
    (Kt' := continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) hs
    ht] at h'

/-- *The energy on a band of a neck of the continuation family.* Let {lean}`u` be a $`C^1` solution
of the continuation family at the neck positions {lean}`L`, for the structures of the family, with
converging end loops, integrable symplectic area density and topological energy at most {lean}`A`.
Then on every band $`[a, b]` with $`2 \le a + L_q`, the energy density of the reading
$`w(z) = u(\varphi'_q(z + (L_q, 0)))` at the neck position for the continuation datum
$`C'_q(s, t) dt` is integrable over $`[a, b] \times [0, 1)`, with integral at most
$`A + \sum_q (B_q + \Delta_q)`. -/
private theorem integrableOn_and_setIntegral_le_neck_pantsContinuation
    (h₀ : σ.Compatible J₀) {J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M}
    {hJ₁ : ∀ q t, σ.Tames (J₁ q t)} {hJ₂ : ∀ q t, σ.Tames (J₂ q t)}
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) {q : Puncture} {L : Puncture → ℝ} {a b : ℝ}
    (ha : 2 ≤ a + L q) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal)
    (hfl : ∀ z (hz : z ∈ thricePuncturedSphereReal),
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ L
          ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u z))
        (σ.perturbedMFDeriv
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsContinuationPerturbation G H L
              (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {x : Puncture → ℝ → M}
    (hx : ∀ q t, Tendsto (fun R : ℝ ↦ u (equivRealProdCLM
      (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x q t)))
    (harea : IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u z)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal)
    {A : ℝ} (htop : (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x q t) ≤ A) :
    IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
      (fun z ↦ u (positiveEndChart q (z + (L q, 0))))) (Icc a b ×ˢ Ico 0 1) ∧
    ∫ z in Icc a b ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
      (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
      (fun z ↦ u (positiveEndChart q (z + (L q, 0)))) z ≤ A + ∑ q, (B q + Δ q) := by
  have hω := h₀.isNondegenerate
  have hS (z : ℝ × ℝ) (hz : 0 < z.1 + L q) :
      positiveEndChart q (z + (L q, 0)) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (by rw [Prod.fst_add]; exact hz)
  have hR : MeasurableSet (Icc a b ×ˢ Ico (0 : ℝ) 1) := measurableSet_Icc.prod measurableSet_Ico
  have hRpos (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Ico (0 : ℝ) 1) : 2 ≤ z.1 + L q := by
    linarith [hz.1.1]
  refine ⟨hω.integrableOn_floerEnergyDensity_comp_positiveEndChart_add_of_contMDiff
    (contMDiff_uncurry_continuationHomotopy (contMDiff_uncurry_positiveEndHamiltonian (hGs q))
      (contMDiff_uncurry_positiveEndHamiltonian (hHs q))) hu (by linarith), ?_⟩
  -- Change variables along `z ↦ φ'_q(z + (L_q, 0))`: the energy over the band is the energy of
  -- `u` over its image, which the energy identity of the family bounds.
  have himage := σ.integral_floerEnergyDensity_image hR
    (φ := fun z ↦ positiveEndChart q (z + (L q, 0)))
    (Ks := fun z x ↦ pairOfPantsContinuationPerturbation G H L (equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ pairOfPantsContinuationPerturbation G H L
      (equivRealProdCLM.symm z) x Complex.I) (u := u)
    ((injOn_positiveEndChart_add q (L q) 0).mono
      (prod_mono (subset_univ _) (by rw [zero_add])))
    (fun w _ ↦ (hasFDerivAt_positiveEndChart_add q (L q, 0) w).differentiableAt)
    (fun w _ ↦ by
      rw [(hasFDerivAt_positiveEndChart_add q (L q, 0) w).fderiv]
      exact (det_fderiv_positiveEndChart_pos q _).le)
    (fun w hw ↦ (hu.contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
      (hS w (by linarith [hRpos w hw])))).mdifferentiableAt one_ne_zero)
    (fun w hw ↦ mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L
      (hS w (by linarith [hRpos w hw])) _ 1)
    (fun w hw ↦ mdifferentiableAt_pairOfPantsContinuationPerturbation_target hG hH hGs hHs L
      (hS w (by linarith [hRpos w hw])) _ Complex.I)
  rw [setIntegral_congr_fun hR fun w hw ↦ by
    obtain ⟨hs, ht⟩ := perturbationPullback_stdComplexLine_neck L (hG q) (hH q) (hRpos w hw)
    exact σ.floerEnergyDensity_congr_perturbation
      (u ∘ fun z ↦ positiveEndChart q (z + (L q, 0))) hs.symm ht.symm, ← himage]
  exact setIntegral_floerEnergyDensity_pairOfPantsContinuationPerturbation_le h₀ J₁ J₂ hJ₁ hJ₂
    hG hH hGs hHs hGB hHB hΔ hu hx harea hfl htop
    (by rintro _ ⟨w, hw, rfl⟩; exact hS w (by linarith [hRpos w hw]))

variable [I.Boundaryless] [CompactSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F] {e : M → F}

omit [I.Boundaryless] in
/-- The structures $`J^c_q(s, \pm t)` of the necks, read in the positive end chart of {lean}`q`,
meet the hypotheses of the theorem on long continuation necks: they read $`C^2` in the charts of
{lean}`M`, their ends $`J_1 q (\pm t)` and $`J_2 q (\pm t)` read $`C^3`, they are tamed by
{lean}`σ`, of period one in $`t`, and independent of $`s` for $`s \le 0` and for $`s \ge 1`. -/
private theorem contDiffOn_almostComplexInChartAt_and_tames_continuationAlmostComplex_neck
    (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (q : Puncture)
    (hJ₁p : Periodic (J₁ q) 1) (hJ₂p : Periodic (J₂ q) 1)
    (hJ₁s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : J = fun z ↦ (h₀.continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q)
      (z.1, q.endSign * z.2)).almostComplexStructureAt) :
    (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target)) ∧
    (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun t ↦ J (0, t))
      (univ ×ˢ (extChartAt I α).target)) ∧
    (∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun t ↦ J (1, t))
      (univ ×ˢ (extChartAt I α).target)) ∧
    (∀ z x, (h₀.isNondegenerate.symplecticFormAt x).Tames (J z x)) ∧
    (∀ s t, J (s, t + 1) = J (s, t)) ∧ (∀ s t, s ≤ 0 → J (s, t) = J (0, t)) ∧
    ∀ s t, 1 ≤ s → J (s, t) = J (1, t) := by
  subst hJ
  have hω := h₀.isNondegenerate
  have hJn₀ (s t : ℝ) (hs : s ≤ 0) := h₀.continuationAlmostComplex_of_nonpos (J₁ q) (J₂ q) (hJ₁ q)
    (hJ₂ q) (z := (s, q.endSign * t)) hs
  have hJn₁ (s t : ℝ) (hs : 1 ≤ s) := h₀.continuationAlmostComplex_of_one_le (J₁ q) (J₂ q) (hJ₁ q)
    (hJ₂ q) (z := (s, q.endSign * t)) hs
  -- Joint smoothness in `(s, t)` and the point, from that of the end structures along `t ↦ ±t`.
  have hg : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ).prod I) 3
      (fun p : (ℝ × ℝ) × M ↦ (q.endSign * p.1.2, p.2)) :=
    ((contDiff_const.mul contDiff_snd).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun α ↦ (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (U := univ)
      (fun _ _ _ ↦ h₀.contMDiffAt_continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q)
        (z := fun p : (ℝ × ℝ) × M ↦ (p.1.1, q.endSign * p.1.2)) contMDiffAt_snd
        (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffAt (hJ₁s.comp hg).contMDiffAt
        (hJ₂s.comp hg).contMDiffAt) α).of_le (by norm_num),
    fun α ↦ ?_, fun α ↦ ?_,
    fun z y ↦ hω.tames_iff.mp (h₀.tames_continuationAlmostComplex _ _ _ _ _) y,
    fun s t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt
      (periodic_comp_endSign_mul (q := q)
        (h₀.periodic_continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q) hJ₁p hJ₂p s) t),
    fun s t hs ↦ by simp only [hJn₀ s t hs, hJn₀ 0 t le_rfl],
    fun s t hs ↦ by simp only [hJn₁ s t hs, hJn₁ 1 t le_rfl]⟩
  · simpa only [hJn₀ 0 _ le_rfl] using
      (hω.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le q (hJ₁ q) hJ₁p hJ₁s
        he).1 α
  · simpa only [hJn₁ 1 _ le_rfl] using
      (hω.contDiffOn_almostComplexInChartAt_and_exists_pos_forall_mul_norm_le q (hJ₂ q) hJ₂p hJ₂s
        he).1 α

/-- *Continuation cylinders break off along the necks at the long-neck end of the continuation
family.* Let {lean}`σ` be a two-form on a closed manifold {lean}`M` compatible with a smooth almost
complex structure {lean}`J₀`, let the inner and outer end structures $`J_1 q t`, $`J_2 q t` be tamed
by {lean}`σ`, and let $`G_q`, $`H_q` be period-one $`C^1` Hamiltonians with $`|G_q|, |H_q| \le B_q`
and $`|H_q - G_q| \le \Delta_q`. Fix an end {lean}`q`, whose end structures $`J_1 q t`, $`J_2 q t`
have period one and are jointly $`C^3` on $`\mathbb{R} \times M`, with $`G_q` and $`H_q` of class
$`C^4`, such that all $`1`-periodic orbits of the end Hamiltonians
$`G'_q = \operatorname{positiveEndHamiltonian}(G, q)` and
$`H'_q = \operatorname{positiveEndHamiltonian}(H, q)` are nondegenerate. Let $`e : M \to F` be a
$`C^1` injective map with injective differential into a finite-dimensional normed space, such as a
Whitney embedding. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be
smooth maps on $`S` solving the Floer equation of the continuation family at neck positions $`L_k`
with $`L_k q \to \infty`, for the structures of the family, with converging end loops, integrable
symplectic area density and topological energy at most $`A`, and read them along the end {lean}`q`
at the neck positions in its positive end chart, $`w_k(z) = u_k(\varphi'_q(z + (L_k q, 0)))`. Then
there are a subsequence $`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le A + \sum_q (B_q + \Delta_q)` and a map $`v` of period one in $`t` such that,
writing $`U` for the complement $`\{y \mid (y_1, \operatorname{fract}(y_2)) \notin Z\}` of the
translates $`Z + (0, n)` of $`Z`,

* $`v` is $`C^1` on $`U` and solves there the continuation equation of the continuation homotopy
  $`C'_q(s, t)` from $`G'_q` to $`H'_q`, for the continuation homotopy $`J^c_q(s, \pm t)` from
  {lean}`J₁ q` to {lean}`J₂ q`;
* along $`\varphi` the $`w_k` converge to $`v` on $`U`, locally uniformly after applying {lean}`e`;
* the energy density of $`v` is integrable over the strip $`\mathbb{R} \times [0, 1)`, and the
  energy of $`v` over the strip plus $`\#Z \cdot \delta` is at most $`A + \sum_q (B_q + \Delta_q)`;
* there are a $`1`-periodic orbit $`x_-` of $`G'_q` and a $`1`-periodic orbit $`x_+` of $`H'_q` such
  that the loops $`t \mapsto v(s, t)` converge to $`x_-` as $`s \to -\infty` and to $`x_+` as
  $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying {lean}`e`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_pantsContinuation_neck
    [FiniteDimensional ℝ F] (h₀ : σ.Compatible J₀)
    (J₁ J₂ : Puncture → ℝ → SmoothAlmostComplexStructure I M)
    (hJ₁ : ∀ q t, σ.Tames (J₁ q t)) (hJ₂ : ∀ q t, σ.Tames (J₂ q t)) (q : Puncture)
    (hJ₁p : Periodic (J₁ q) 1) (hJ₂p : Periodic (J₂ q) 1)
    (hJ₁s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₁ q p.1).toEndomorphism p.2)))
    (hJ₂s : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 3
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J₂ q p.1).toEndomorphism p.2)))
    (hG : ∀ q, Periodic (G q) 1) (hH : ∀ q, Periodic (H q) 1)
    (hGs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (G q)))
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hGqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (G q)))
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    {B Δ : Puncture → ℝ} (hGB : ∀ q t x, |G q t x| ≤ B q) (hHB : ∀ q t x, |H q t x| ≤ B q)
    (hΔ : ∀ q t x, |H q t x - G q t x| ≤ Δ q) (he : ContMDiff I 𝓘(ℝ, F) 1 e)
    (he_inj : Injective e) (hde : ∀ p, Injective (mvfderiv I e p))
    (hndG : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 0 1) (x 0))
    (hndH : ∀ x ∈ periodicSolutions
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃L : ℕ → Puncture → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃x : ℕ → Puncture → ℝ → M⦄ ⦃A : ℝ⦄,
      Tendsto (fun k ↦ L k q) atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal) →
      (∀ k z (hz : z ∈ thricePuncturedSphereReal),
        IsComplexLinearMap (AlmostComplexStructure.product ℝ)
          ((h₀.pairOfPantsContinuationAlmostComplex J₁ J₂ hJ₁ hJ₂ (L k)
            ⟨equivRealProdCLM.symm z, hz⟩).almostComplexStructureAt (u k z))
          (σ.perturbedMFDeriv
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsContinuationPerturbation G H (L k)
                (equivRealProdCLM.symm z) x Complex.I)
            (u k) z).toLinearMap) →
      (∀ k q t, Tendsto (fun R : ℝ ↦ u k (equivRealProdCLM
        (q.cylindricalEndLift (↑(q.endSign * R) + ↑t * Complex.I)))) atTop (𝓝 (x k q t))) →
      (∀ k, IntegrableOn (fun z ↦ (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) thricePuncturedSphereReal) →
      (∀ k, (∫ z in thricePuncturedSphereReal, (SmoothBundleForm.eval₂ σ (u k z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u k) z stdComplexLineImag) : ℝ)) +
          ∑ q, q.endSign * ∫ t in (0 : ℝ)..1, H q t (x k q t) ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (L (φ n) q, 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            ((h₀.continuationAlmostComplex (J₁ q) (J₂ q) (hJ₁ q) (hJ₂ q)
              (y.1, q.endSign * y.2)).almostComplexStructureAt (v y))
            (σ.perturbedMFDeriv (fun _ _ ↦ 0)
              (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v
              y).toLinearMap) ∧
        IntegrableOn (σ.floerEnergyDensity (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v)
          (univ ×ˢ Ico 0 1) ∧
        (∫ y in univ ×ˢ Ico 0 1, σ.floerEnergyDensity (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q)) v y) +
            Z.card * δ ≤ A + ∑ q, (B q + Δ q) ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian G q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨hJ, hJ₀s, hJ₁s', hJt, hJper, hJ₀, hJ₁'⟩ :=
    contDiffOn_almostComplexInChartAt_and_tames_continuationAlmostComplex_neck h₀ J₁ J₂ hJ₁ hJ₂ q
      hJ₁p hJ₂p hJ₁s hJ₂s he rfl
  -- The theorem on long continuation necks for `C'_q` and `J^c_q(s, ±t)`.
  have hω := h₀.isNondegenerate
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_Icc_continuationHomotopy
      (contMDiff_uncurry_positiveEndHamiltonian hGqs)
      (contMDiff_uncurry_positiveEndHamiltonian hHqs) (periodic_positiveEndHamiltonian (hG q))
      (periodic_positiveEndHamiltonian (hH q)) hJ hJ₀s hJ₁s' hJt hJper hJ₀ hJ₁' he he_inj hde
      hndG hndH
  refine ⟨δ, hδ, fun L u x A hL hu hfl hx harea htop ↦ ?_⟩
  -- The readings at the neck positions, made smooth on the whole cylinder, are continuation bands
  -- on the bands `[3 - Lₖ q, k]`, with bounded energy.
  choose w hw hwper hev using fun k ↦
    exists_contMDiff_eventuallyEq_comp_positiveEndChart_add (q := q) (hu k) (L k q)
  have h3 (k : ℕ) {z : ℝ × ℝ} (hz : z.1 ∈ Icc (3 - L k q) k) : 3 ≤ z.1 + L k q := by
    linarith [hz.1]
  have hR (k : ℕ) : MeasurableSet (Icc (3 - L k q) k ×ˢ Ico (0 : ℝ) 1) :=
    measurableSet_Icc.prod measurableSet_Ico
  have hden (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Icc (3 - L k q) k ×ˢ Ico (0 : ℝ) 1) :
      σ.floerEnergyDensity (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
          (w k) z =
        σ.floerEnergyDensity (fun _ _ ↦ 0)
          (continuationHomotopy (positiveEndHamiltonian G q) (positiveEndHamiltonian H q))
          (fun z ↦ u k (positiveEndChart q (z + (L k q, 0)))) z :=
    σ.floerEnergyDensity_congr_of_eventuallyEq _ _ (hev k z (by linarith [h3 k hz.1]))
  have hE (k : ℕ) :=
    integrableOn_and_setIntegral_le_neck_pantsContinuation h₀ hG hH hGs hHs hGB hHB hΔ
      (q := q) (a := 3 - L k q) (b := k) (by linarith) ((hu k).of_le (by norm_num)) (hfl k)
      (hx k) (harea k) (htop k)
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE, hminus, hplus⟩ :=
    hneck (σ := fun k ↦ 3 - L k q) (τ := fun k ↦ (k : ℝ))
      (tendsto_atBot_add_const_left _ 3 (tendsto_neg_atTop_atBot.comp hL))
      tendsto_natCast_atTop_atTop hw hwper
      (fun k z hz ↦ σ.isComplexLinearMap_perturbedMFDeriv_of_eventuallyEq _ _
        (hev k z (by linarith [h3 k hz]))
        (isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_add_neck_pantsContinuation h₀
          J₁ J₂ hJ₁ hJ₂ hJ₁p hJ₂p hG hH hGs hHs (by linarith [h3 k hz])
          (((hu k).contMDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds
            (positiveEndChart_mem_thricePuncturedSphereReal
              (by simp only [Prod.fst_add]; linarith [h3 k hz])))).mdifferentiableAt
            (by simp)) (hfl k _ _)))
      (fun k ↦ (hE k).1.congr_fun (fun z hz ↦ (hden k z hz).symm) (hR k))
      (fun k ↦ (setIntegral_congr_fun (hR k) (hden k)).trans_le (hE k).2)
  exact ⟨φ, Z, v, hφ, hZ, hcard, hvC1, hvper,
    tendstoLocallyUniformlyOn_comp_positiveEndChart_add_of_eventuallyEq hL hev hφ hconv, hvfl,
    hvint, hvE, hminus, hplus⟩

end TauCeti.SmoothTwoForm.Compatible
