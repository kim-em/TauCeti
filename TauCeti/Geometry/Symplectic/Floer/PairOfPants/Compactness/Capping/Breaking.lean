/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capping.Perturbation
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Floer cylinders breaking off along the ends of the capping family in a closed manifold

The unit property of the pair-of-pants product is proved with the capping family: plumbing the
negative PSS plane with Hamiltonian $`H_1` into the input end at $`1` of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` with Hamiltonians $`H_0`, $`H_1`, $`H_{\infty}`, along a neck
of length $`L`, gives the datum $`K_L` = {name}`TauCeti.Floer.plumbedPerturbation` applied to
{name}`Pi.single` at $`\infty` of $`H_1`, to $`H`, $`1` and $`L` on the capped plane
$`S_0 = \mathbb{C} \setminus \{0\}`, a cylinder with the input end at $`0` and the output end at
$`\infty`. Beyond the height $`2` of each of these two ends, $`K_L` is the cylindrical datum
$`H_q(t) dt` for every neck length $`L \ge 0`
({name}`TauCeti.Floer.plumbedPerturbation_eq_smul_endAngularForm_of_ne`): the neck lies in the end
at $`1`. Solutions of the family with bounded energy converge off finitely many bubbling points,
over a compact window of neck lengths, to a solution with an asymptotic orbit at each end
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LimitOrbit`),
and at the long-neck end $`L \to \infty` to a pair of pants
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.LimitOrbit`)
and a plane
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.LongNeck.Plane`).
In both cases energy may also escape along either end, where Floer cylinders of $`H_0` or of
$`H_{\infty}` break off. This file finds them, with no bound on the neck lengths.

Read the end $`q \in \{0, \infty\}` in its positive end chart
$`\varphi'_q(s, t) = \varphi_q(\pm s, \pm t)` ({name}`TauCeti.Floer.positiveEndChart`), in which
$`s \to \infty` along the end. Unlike on the pair of pants, where the chart meets the other input
puncture, the whole image of the chart lies in the domain: it takes values in
$`\mathbb{C} \setminus \{0\}`, which is the domain of the solutions. So the reading
$`w_k = u_k \circ \varphi'_q` of a smooth solution $`u_k` is smooth on the whole cylinder, of period
one in $`t`. Beyond the height $`\max T_0 2`, where $`T_0` is a height beyond which the structures
are the end structures $`J_q(t)`, the reading solves the Floer equation of the cylindrical datum
$`H'_q(t) dt` of the positive end, $`H'_q(t) = \pm H_q(\pm t)`
({name}`TauCeti.Floer.positiveEndHamiltonian`), for the structures $`J_q(\pm t)`
({name}`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart`), and its
energy over the half-strip beyond that height is at most the energy of $`u_k` (in the namespace
{name}`TauCeti.SmoothTwoForm`,
{name (full := TauCeti.SmoothTwoForm.setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen)}`setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen`).
These are the hypotheses of the breaking of Floer half-cylinders,
{module}`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`, which then applies to the
readings, with a threshold $`\delta` that depends only on the end data, not on the neck lengths.

## Main results

Both in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart_capping)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart_capping`:
  for smooth solutions of the capping family with neck lengths $`L_k \ge 0` and energy at most
  $`E_0`, and heights $`R_k \to \infty`, a subsequence of the translated readings
  $`u_k(\varphi'_q(z + (R_k, 0)))` converges in $`C^1`, off the translates $`Z + (0, n)` of a finite
  set $`Z` of the strip with $`\#Z \cdot \delta \le E_0`, to a $`C^1` Floer cylinder of
  $`H'_q(t) dt` and $`J_q(\pm t)` of energy at most $`E_0`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart_capping)}`exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart_capping`:
  when moreover the one-periodic orbits of $`H'_q` are nondegenerate, the limit cylinder runs from
  an orbit $`x_-` at $`s \to -\infty` to an orbit $`x_+` at $`s \to \infty`.

These are the first levels of the broken limit along the two ends, both over compact windows of neck
lengths and at the long-neck end. The Floer cylinders breaking off along the neck itself at the
long-neck end are those of the plumbed datum, with {name}`Pi.single` at $`\infty` of $`H_1` as
inserted Hamiltonians
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_plumbedPerturbation_neck`,
in the same namespace). The selection of the heights of all levels with no loss of energy and the
bubbles at the points of $`Z` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [I.Boundaryless] [CompactSpace M] in
/-- *An end of a solution of the capping family is a Floer half-cylinder.* Let {lean}`u` be a $`C^1`
solution on the capped plane $`\mathbb{C} \setminus \{0\}` of the Floer equation of the capping
datum $`K_L`, $`L \ge 0`, for structures {lean}`J` which on the end $`q \ne 1` beyond {lean}`T₀` are
end structures $`J_q(t)` tamed by {lean}`ω`, with energy at most $`E_0 \ge 0`. Then its reading
$`u \circ \varphi'_q` in the positive end chart solves the Floer equation of the cylindrical datum
$`H'_q(t) dt` and the structures $`J_q(\pm t)` beyond the height {lean}`max T₀ 2`, and its energy
density is integrable over the half-strip $`[\max T_0 2 + 1, \infty) \times [0, 1)`, with integral
at most {lean}`E₀`. -/
private theorem floer_and_integrableOn_and_setIntegral_le_comp_positiveEndChart_capping
    (hω : ω.IsNondegenerate) {q : Puncture} (hq : q ≠ one) (hH : Periodic (Hb q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb q)))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) {T₀ L : ℝ} (hL : 0 ≤ L)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart q (q.endSign * s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
            (equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 0}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one L
        (equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀) :
    (∀ z, max T₀ 2 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (q.endSign * z.2) (u (positiveEndChart q z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
        (u ∘ positiveEndChart q)) (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian Hb q w.2) (u ∘ positiveEndChart q) z ≤ E₀ := by
  set a := max T₀ 2
  have hU : IsOpen {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 0} :=
    isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (Hb q t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  -- Beyond the height `2 ≤ a` of the end `q ≠ 1`, the capping datum is `Hb q (t) dt`.
  have hKH : ∀ w x, a ≤ q.endSign * (q.endCoord w).re →
      plumbedPerturbation (Pi.single inf (Hb one)) Hb one L w x =
        Hb q (q.endCoord w).im x • q.endAngularForm w := fun w x hw ↦
    plumbedPerturbation_eq_smul_endAngularForm_of_ne (by decide) hL hq
      ((le_max_right T₀ 2).trans hw) x
  -- Beyond `a` the reading solves the cylindrical equation, for the end structures `J_q(±t)`.
  have hfl' (z : ℝ × ℝ) (hz : a ≤ z.1) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jq (q.endSign * z.2) (u (positiveEndChart q z)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
        (u ∘ positiveEndChart q) z).toLinearMap := by
    have hS := equivRealProdCLM_symm_positiveEndChart_ne_zero hq z
    have hJz : J (positiveEndChart q z) = Jq (q.endSign * z.2) := funext fun x ↦ by
      rw [positiveEndChart_mk]
      exact hJe z.1 _ x ((le_max_left T₀ 2).trans hz)
    have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart hKH hH hHd hz
      ((hu.contMDiffAt (hU.mem_nhds hS)).mdifferentiableAt one_ne_zero) (hfl _ hS)
    rwa [hJz] at h
  -- The energy over the open half-band `(a, ∞) × (0, 1)` is at most that of `u`.
  have hΩ : IsOpen (Ioi a ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioi.prod isOpen_Ioo
  have hlin := (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen q hKH
    hH hHd hU (hu.mdifferentiableOn one_ne_zero) le_rfl
    (fun ζ _ ↦ equivRealProdCLM_symm_positiveEndChart_ne_zero hq ζ) hΩ.measurableSet (t₀ := 0)
    (by rw [zero_add])).trans hE
  have hnn (z : ℝ × ℝ) (hz : z ∈ Ioi a ×ˢ Ioo (0 : ℝ) 1) := floerEnergyDensity_nonneg hω
    (hJqt _ _) (hfl' z (le_of_lt hz.1))
  -- The vector fields of the data `0` and `H'_q(t) dt` are continuous.
  have hX₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun w : ℝ × ℝ ↦ positiveEndHamiltonian Hb q w.2) := by
    rw [zero_add]
    exact (contMDiff_uncurry_positiveEndHamiltonian hHs).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨hint, hle⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ subset_rfl
    (hu.comp_contMDiff (contDiff_positiveEndChart q 1).contMDiff
      (equivRealProdCLM_symm_positiveEndChart_ne_zero hq)).contMDiffOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₀).continuous.continuousOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₁).continuous.continuousOn
    hnn hE0 hlin
  -- The half-strip `[a + 1, ∞) × [0, 1)` lies in the half-band up to a null set.
  have hsub := Ici_prod_Ico_ae_le_Ioi_prod_Ioo (lt_add_one a) (0 : ℝ) 1
  exact ⟨hfl', hint.mono_set_ae hsub,
    (setIntegral_mono_set hint ((ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ hnn))
      hsub).trans hle⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- *The ends of a family of solutions of the capping family are Floer half-cylinders.* For smooth
solutions $`u_k` of the Floer equations of the capping data $`K_{L_k}`, $`L_k \ge 0`, for structures
$`J_k` which on the end $`q \ne 1` beyond {lean}`T₀` are end structures $`J_q(t)` tamed by
{lean}`ω`, with energy at most $`E_0 \ge 0`, the readings $`u_k \circ \varphi'_q` in the positive
end chart are smooth, of period one in $`t`, solve the Floer equation of $`H'_q(t) dt` and
$`J_q(\pm t)` beyond the height {lean}`max T₀ 2 + 1`, and have integrable energy density over the
half-strip beyond that height, with integral at most {lean}`E₀`. These are the hypotheses of the
breaking of Floer half-cylinders. -/
private theorem halfCylinder_comp_positiveEndChart_capping
    (hω : ω.IsNondegenerate) {q : Puncture} (hq : q ≠ one) (hH : Periodic (Hb q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (Hb q)))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) {T₀ : ℝ} {L : ℕ → ℝ}
    (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 0}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
        (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
        (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) :
    (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k ∘ positiveEndChart q)) ∧
      (∀ k s t, (u k ∘ positiveEndChart q) (s, t + 1) = (u k ∘ positiveEndChart q) (s, t)) ∧
      (∀ k z, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq (q.endSign * z.2) ((u k ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
          (u k ∘ positiveEndChart q) z).toLinearMap) ∧
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian Hb q w.2) (u k ∘ positiveEndChart q))
        (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1)) ∧
      ∀ k, ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian Hb q w.2) (u k ∘ positiveEndChart q) z ≤ E₀ := by
  have hend (k : ℕ) := floer_and_integrableOn_and_setIntegral_le_comp_positiveEndChart_capping hω hq
    hH hHs hJqt (hL k) (hJe k) ((hu k).of_le (by norm_num)) (hfl k) hE0 (hE k)
  exact ⟨fun k ↦ (hu k).comp_contMDiff (contDiff_positiveEndChart q _).contMDiff
      (equivRealProdCLM_symm_positiveEndChart_ne_zero hq),
    fun k s t ↦ by simp only [comp_apply, positiveEndChart_add_one],
    fun k z hz ↦ (hend k).1 z (by linarith), fun k ↦ (hend k).2.1, fun k ↦ (hend k).2.2⟩

/-- *The translated ends of solutions of the capping family in a closed manifold converge in $`C^1`
to a Floer cylinder of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a closed
manifold {lean}`M`, let {lean}`Hb` be period-one Hamiltonians, {lean}`Hb q` being $`C^3`, and let
$`K_L` be the datum obtained by plumbing the negative plane with Hamiltonian {lean}`Hb one` into the
input end at $`1` of the pair of pants with Hamiltonians {lean}`Hb`, along a neck of length $`L`, on
the capped plane $`S_0 = \mathbb{C} \setminus \{0\}`. Let $`q \ne 1` be one of its two ends, the
input end at $`0` or the output end at $`\infty`, and $`J_q(t)` end structures on the tangent spaces
of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`. Let
$`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney embedding. There
is a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth maps on $`S_0`
solving the Floer equation of $`K_{L_k}` there for structures $`J_k`, with $`L_k \ge 0`, where
beyond the height $`T_0` of the end {lean}`q` the structures $`J_k` are the end structures
$`J_q(t)`, and with energy over $`S_0` at most $`E_0 \ge 0`. Let $`R_k \to \infty` be heights. Then
there are a subsequence $`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t` such that, along $`\varphi`, for
the translated ends $`v_k(z) = u_k(\varphi'_q(z + (R_k, 0)))` in the positive end chart and writing
{lean}`G` for the complement of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the datum
  $`H'_q(t) dt` of the positive end;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi n}` converge to the derivative
  of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J_q(\pm t, v) (\partial_t v - X_{H'_q(t)}(v)) = 0`
  on {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most $`E_0`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart_capping
    (hω : ω.IsNondegenerate) {q : Puncture} (hq : q ≠ one) (hH : Periodic (Hb q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ L k) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 0}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
          (fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (q.endSign * y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) v y ≤ E₀ := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J_q(±t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH)
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := (q.endSign * ·)) (hJq α)
      (contDiff_const.mul contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt _ x) (periodic_comp_endSign_mul hJqp) he he_inj
  refine ⟨δ, hδ, fun T₀ L u J R E₀ hL hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ 2 + 1`.
  obtain ⟨hs, hp, hfl', hint, hle⟩ := halfCylinder_comp_positiveEndChart_capping hω hq hH
    (hHs.of_le (by norm_num)) hJqt hL hJe hu hfl hE0 hE
  exact h1 hR (sub_one_lt _) (fun k ↦ (hs k).contMDiffOn) hp hfl' hint hle

/-- *The translated ends of solutions of the capping family in a closed manifold converge to a Floer
cylinder between two orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart_capping`,
let moreover {lean}`Hb q` be $`C^4`, the end structures $`J_q(t)` be $`C^3` in the charts of
{lean}`M`, {lean}`e` have injective differential into a finite-dimensional space, and let every
one-periodic orbit of the Hamiltonian $`H'_q(t) = \pm \operatorname{Hb}(q)(\pm t)` of the positive
end be nondegenerate. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be
smooth solutions on the capped plane $`S_0` of the Floer equation of $`K_{L_k}` for structures
$`J_k`, with $`L_k \ge 0`, equal to $`J_q(t)` beyond the height $`T_0` of the end {lean}`q`, and
with energy over $`S_0` at most $`E_0 \ge 0`, and let $`R_k \to \infty` be heights. Then there are a
subsequence $`\varphi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\#Z \cdot \delta \le E_0`, and a map $`v` of period one in $`t`, $`C^1` off the translates
$`Z + (0, n)` of $`Z` and solving there the Floer equation of $`H'_q(t) dt` and $`J_q(\pm t)`, whose
energy density is integrable over the strip with integral at most $`E_0`, such that the translated
ends $`u_{\varphi n}(\varphi'_q(z + (R_{\varphi n}, 0)))` converge to $`v` off the translates of
$`Z`, locally uniformly after applying {lean}`e`, and the loops of $`v` converge uniformly after
applying {lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit $`x_-` of $`H'_q` as
$`s \to -\infty` and to a one-periodic orbit $`x_+` of $`H'_q` as $`s \to \infty`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart_capping
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) {q : Puncture} (hq : q ≠ one)
    (hH : Periodic (Hb q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0
          1) (x 0)) :
    ∃ δ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 0 ≤ L k) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 0}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 0 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 0}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
          (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
          (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (q.endSign * y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders for the data `H'_q(t) dt` and `J_q(±t)` of the positive end.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH)
    (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := (q.endSign * ·)) (hJq α)
      (contDiff_const.mul contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun t x ↦ hJqt _ x) (periodic_comp_endSign_mul hJqp) he he_inj hde hnd
  refine ⟨δ, hδ, fun T₀ L u J R E₀ hL hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ 2 + 1`.
  obtain ⟨hs, hp, hfl', hint, hle⟩ := halfCylinder_comp_positiveEndChart_capping hω hq hH
    (hHs.of_le (by norm_num)) hJqt hL hJe hu hfl hE0 hE
  exact h1 hR (sub_one_lt _) (fun k ↦ (hs k).contMDiffOn) hp hfl' hint hle

end TauCeti.SmoothTwoForm.IsNondegenerate
