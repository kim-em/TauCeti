/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.End
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.LimitOrbit
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Regularity
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Floer cylinder breaking off at the end of PSS planes in a closed manifold

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M`, such as a closed symplectic
manifold, and let $`K` be the perturbation {name}`TauCeti.Floer.PSSPlane.perturbation` of a PSS
plane $`p` with end sign $`\varepsilon`, given by a period-one Hamiltonian $`H`. The
Piunikhin–Salamon–Schwarz maps, and the unit cycle of the pair-of-pants product, count solutions
$`u : \mathbb{C} \to M` of $`(du - X_K)^{0,1} = 0`. A sequence $`u_k` of such solutions with bounded
energy converges, off finitely many bubbling points, to a solution on the plane, which has an
asymptotic orbit at its end
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.LimitOrbit`). Energy may also
escape along the end, where Floer cylinders break off. This file finds such a cylinder: read along
the end at heights $`R_k \to \infty`, the solutions converge to a Floer cylinder of the end data of
finite energy, which runs between two orbits when the orbits of the end Hamiltonian are
nondegenerate. The limit may be stationary, as when no energy escapes along the end at these
heights.

Read the end in the coordinates $`\mathcal{l}(s, t) = \exp(2\pi (s + i t))` of the positive plane,
and let $`v_k(z) = u_k(\mathcal{l}(z + (R_k, 0)))` be the translated ends. They have period one in
$`t`. Beyond the height $`\max T_0 2`, where the structures are a family $`J_{\infty}(t)` and the
perturbation is $`\varepsilon H(\varepsilon t) dt`, the translated end $`v_k` solves the cylindrical
Floer equation for these data, with energy at most that of $`u_k` over every band of angular width
one
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add)}`contMDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add`).
So $`v_k` solves it on the half-cylinder $`s \ge \sigma_k` with
$`\sigma_k = \max T_0 2 - R_k + 1 \to -\infty`, with energy at most $`E` over the half-strip
$`[\sigma_k, \infty) \times [0, 1)`
({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive_add)}`isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive_add`;
at the height $`0`, for the reading $`u_k \circ \mathcal{l}` itself,
{forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive)}`isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive`).
Compactness, $`C^1` convergence and energy accounting for Floer solutions on half-cylinders
exhausting the cylinder
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici`)
then give the limit and bound its energy, and the limit orbit theorems for Floer cylinders
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates)}`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates`
and its counterpart at $`+\infty`) its orbits. All of these are in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`, as are the results here.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_translates_comp_realChart_positive)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_translates_comp_realChart_positive`
  says that for smooth solutions of energy at most $`E` and heights $`R_k \to \infty`, a subsequence
  of the translated ends converges in $`C^1` off the translates $`Z + (0, n)` of a finite set $`Z`
  in the strip $`\mathbb{R} \times [0, 1)`, with $`\# Z \cdot \delta \le E`, to a $`C^1` solution of
  the Floer equation for the datum $`\varepsilon H(\varepsilon t) dt` and the structures
  $`J_{\infty}(t)`, of period one in $`t`, whose energy over the strip is at most $`E`.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_comp_realChart_positive)}`exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_comp_realChart_positive`
  says that if moreover the one-periodic orbits of $`\varepsilon H(\varepsilon t)` are
  nondegenerate, the limit cylinder runs from a one-periodic orbit $`x_-` at $`s \to -\infty` to a
  one-periodic orbit $`x_+` at $`s \to \infty`.

This is the first level of the broken limit along the end. That the energies of the limit plane and
of the levels add up to the limit of the energies, and the bubbles at the points of $`Z`, are not
treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Chapter 12 (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}

omit [I.Boundaryless] [CompactSpace M] in
/-- *A translated end of the positive plane on a half-cylinder.* Let {lean}`u` be a $`C^3` solution
on the plane of the Floer equation for the perturbation of the positive plane given by {lean}`H`,
with energy at most {lean}`E`, for structures {lean}`J` with
$`J(\mathcal{l}(s, t), x) = J_{\infty}(t, x)` for $`s \ge T_0`, tamed by {lean}`ω`. Then the
translated end $`v(z) = u(\mathcal{l}(z + (R, 0)))` solves the Floer equation for $`H(t) \, dt` and
$`J_{\infty}` on the half-cylinder $`s \ge \max T_0 2 - R + 1`, and its energy density is integrable
over the half-strip $`[\max T_0 2 - R + 1, \infty) \times [0, 1)`, with integral at most {lean}`E`.
-/
theorem isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive_add
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x)) {u : ℝ × ℝ → M} {R E : ℝ}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) u
        z).toLinearMap)
    (hE0 : 0 ≤ E)
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E) :
    (∀ z, max T₀ 2 - R + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jend z.2 (u (realChart positive.cylindricalEndLift (z + (R, 0)))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))))
        (Ici (max T₀ 2 - R + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 - R + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ H w.2) (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) z ≤ E := by
  -- Beyond `max T₀ 2 - R`, every band of angular width one carries the equation and the energy
  -- bound.
  have hend (t₀ : ℝ) :=
    hω.contMDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add hH hHs hJ
      (C := univ) (fun _ _ x _ ↦ hJt _ x) (isOpen_Ioi.prod isOpen_Ioo) (R := R) (t₀ := t₀)
      (fun z (hz : z ∈ Ioi (max T₀ 2 - R) ×ˢ Ioo t₀ (t₀ + 1)) ↦ by
        simp only [mem_prod, mem_Ioi, mem_Ioo, Prod.fst_add, Prod.snd_add, add_zero] at hz ⊢
        exact ⟨by linarith, hz.2⟩)
      hu hfl hE0 hE (mapsTo_univ _ _)
  -- The half-strip lies in the band `(max T₀ 2 - R, ∞) × (0, 1)` up to a null set.
  have hsub : Ici (max T₀ 2 - R + 1) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume]
      Ioi (max T₀ 2 - R) ×ˢ Ioo (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact Ici_prod_Ico_ae_le_Ioi_prod_Ioo (lt_add_one _) 0 1
  have hnn := (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).2
    (ae_of_all volume fun y hy ↦ floerEnergyDensity_nonneg hω (hJt _ _) ((hend 0).2.1 y hy))
  exact ⟨fun z hz ↦ (hend (z.2 - 1 / 2)).2.1 z
      ⟨mem_Ioi.2 (by linarith), mem_Ioo.2 ⟨by linarith, by linarith⟩⟩,
    (hend 0).2.2.1.mono_set_ae hsub,
    (setIntegral_mono_set (hend 0).2.2.1 hnn hsub).trans (hend 0).2.2.2⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- *The end of the positive plane on a half-cylinder.* Let {lean}`u` be a $`C^3` solution on the
plane of the Floer equation for the perturbation of the positive plane given by {lean}`H`, with
energy at most {lean}`E`, for structures {lean}`J` with
$`J(\mathcal{l}(s, t), x) = J_{\infty}(t, x)` for $`s \ge T_0`, tamed by {lean}`ω`. Then the reading
$`u \circ \mathcal{l}` solves the Floer equation for $`H(t) \, dt` and $`J_{\infty}` on the
half-cylinder $`s \ge \max T_0 2 + 1`, and its energy density is integrable over the half-strip
$`[\max T_0 2 + 1, \infty) \times [0, 1)`, with integral at most {lean}`E`. This is
{name}`isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive_add` at the height $`R = 0`.
-/
theorem isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x)) {u : ℝ × ℝ → M} {E : ℝ}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) u
        z).toLinearMap)
    (hE0 : 0 ≤ E)
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E) :
    (∀ z, max T₀ 2 + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jend z.2 (u (realChart positive.cylindricalEndLift z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (fun z ↦ u (realChart positive.cylindricalEndLift z)) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun z ↦ u (realChart positive.cylindricalEndLift z)))
        (Ici (max T₀ 2 + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ 2 + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ H w.2) (fun z ↦ u (realChart positive.cylindricalEndLift z)) z ≤ E := by
  obtain ⟨hfl', hint, hle⟩ :=
    isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive_add hω hH hHs hJ hJt (R := 0)
      hu hfl hE0 hE
  simp only [sub_zero, Prod.mk_zero_zero, add_zero] at hfl' hint hle
  -- In the equation `simp` cannot remove the translate, since the structures at a point depend on
  -- the value of the map there, so it is rewritten by hand, as a whole map and at the point.
  have hshift : (fun z ↦ u (realChart positive.cylindricalEndLift (z + 0))) =
      fun z ↦ u (realChart positive.cylindricalEndLift z) := by simp
  refine ⟨fun z hz ↦ ?_, hint, hle⟩
  have h := hfl' z hz
  rwa [hshift, add_zero] at h

/-- *The translated ends of PSS planes in a closed manifold converge in $`C^1` to a Floer cylinder
of finite energy.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let
{lean}`p` be a PSS plane with end sign $`\varepsilon`, {lean}`H` a period-one Hamiltonian which is
$`C^3` on $`\mathbb{R} \times M`, and $`J(z, x)` structures on the tangent spaces of {lean}`M` which
are cylindrical far out on the end, $`J(\mathcal{l}(s, t), x) = J_{\infty}(t, x)` for $`s \ge T_0`,
where $`\mathcal{l}` is the end lift of the positive plane in real coordinates, for structures
$`J_{\infty}(t, x)` tamed by {lean}`ω` which are $`C^2` read in the chart at every point of
{lean}`M`. Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney
embedding. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth
solutions on the plane of the Floer equation for $`J(z, u)` and the perturbation of {lean}`p` given
by {lean}`H`, with energy at most $`E \ge 0`, and let $`R_k \to \infty` be heights. Then there are a
subsequence $`\psi`, a finite set $`Z` in the strip $`\mathbb{R} \times [0, 1)` with
$`\# Z \cdot \delta \le E`, and a map $`v` of period one in $`t` such that, along $`\psi`, for the
translated ends $`v_k(z) = u_k(\mathcal{l}(z + (R_k, 0)))` and writing {lean}`G` for the complement
of the translates $`Z + (0, n)` of $`Z`,

* every disc about a point of $`Z` eventually carries energy at least $`\delta` for the cylindrical
  datum $`\varepsilon H(\varepsilon t) dt`;
* $`v` is $`C^1` on {lean}`G`, and the translated ends converge to $`v` on {lean}`G`, locally
  uniformly after applying {lean}`e` and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\psi n}` converge to the derivative of
  $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of points of
  {lean}`G` at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation
  $`\partial_s v + J_{\infty}(t, v) (\partial_t v - X_{\varepsilon H(\varepsilon t)}(v)) = 0` on
  {lean}`G`;
* the energy density of $`v` is integrable over the strip, with integral at most {lean}`E`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_translates_comp_realChart_positive
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
          ENNReal.ofReal E) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in Metric.ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
          (fun z ↦ u (ψ n) (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (ψ n) (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z}, Tendsto
          (fun n ↦ u (ψ n) (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))) atTop
          (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun z ↦ u (ψ n) (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v y ≤ E := by
  -- The end datum `ε H(ε t) dt` and the end structures `J_∞(t)`, as data on the cylinder.
  have hHs' := contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs
  have hH' : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 3
      (uncurry fun (w : ℝ × ℝ) x ↦ p.endSign * H (p.endSign * w.2) x) :=
    hHs'.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  -- The end structures have period one, since the end lift does.
  have hJper (t : ℝ) : Jend (t + 1) = Jend t := funext fun x ↦ by
    rw [← hJ T₀ (t + 1) x le_rfl, ← hJ T₀ t x le_rfl, realChart_cylindricalEndLift_add_one]
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_off_finset_translates_of_ends_Ici
      hω (Ks := fun _ _ ↦ 0) (Kt := fun w x ↦ p.endSign * H (p.endSign * w.2) x)
      (J := fun z ↦ Jend z.2) contMDiff_const hH'
      (fun α ↦ (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical
        (n := 2) hHs' hJend α).1) (fun z x ↦ hJt z.2 x)
      (fun _ _ ↦ rfl) (fun _ t ↦ p.periodic_endSign_mul hH t) (fun _ t ↦ hJper t) (a := 0)
      (b := 0) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) he he_inj
  refine ⟨δ, hδ, fun u R E hR hu hfl hE0 hE ↦ ?_⟩
  rw [perturbation_eq_positive p H] at hfl hE
  -- The translated ends solve the Floer equation of the end data on the half-cylinders
  -- `s ≥ max T₀ 2 - Rₖ + 1`, with energy at most `E` over the half-strips.
  have hend (k : ℕ) := isComplexLinearMap_and_integrableOn_Ici_comp_realChart_positive_add hω
    (p.periodic_endSign_mul hH) hHs' hJ hJt (R := R k) ((hu k).of_le (WithTop.coe_le_coe.2 le_top))
    (hfl k) hE0 (hE k)
  -- The half-cylinders `s ≥ max T₀ 2 - Rₖ + 1` exhaust the cylinder.
  have hσ : Tendsto (fun k ↦ max T₀ 2 - R k + 1) atTop atBot :=
    tendsto_atBot_add_const_right _ 1 ((tendsto_atBot_add_const_left _ (max T₀ 2)
      (tendsto_neg_atTop_atBot.comp hR)).congr fun k ↦ (sub_eq_add_neg _ _).symm)
  obtain ⟨ψ, Z, v, m, hψ, hZ, hcard, hconc, -, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint, hδm,
      -, hmE⟩ :=
    h1 hσ (u := fun k z ↦ u k (realChart positive.cylindricalEndLift (z + (R k, 0))))
      (fun k ↦ (hu k).comp ((contDiff_realChart positive.contDiff_cylindricalEndLift).comp
        (contDiff_id.add contDiff_const)).contMDiff)
      (fun k s t ↦ by simp only [Prod.mk_add_mk, add_zero, realChart_cylindricalEndLift_add_one])
      (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2
  -- The masses at the bubbling points are nonnegative, so the energy of `v` is at most `E`.
  exact ⟨ψ, Z, v, hψ, hZ, hcard, hconc, hvC1, hvper, hconv, hpt, hdconv, hvfl, hvint,
    (le_add_of_nonneg_right (Finset.sum_nonneg fun z hz ↦ hδ.le.trans (hδm z hz))).trans hmE⟩

/-- *The translated ends of PSS planes in a closed manifold converge to a Floer cylinder between two
orbits.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_translates_comp_realChart_positive`,
let moreover {lean}`H` be $`C^4`, the structures $`J_{\infty}` be $`C^3` in the charts of {lean}`M`,
{lean}`e` have injective differential into a finite-dimensional space and the structures
$`J_{\infty}` be uniformly tame with respect to {lean}`e`,
$`c \| d e \, v \|^2 \le \omega(v, J_{\infty}(t) v)` with $`c > 0`, and let every one-periodic orbit
of the end Hamiltonian $`\varepsilon H(\varepsilon t)` be nondegenerate. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be smooth solutions on the plane of the Floer
equation for $`J(z, u)` and the perturbation of {lean}`p` given by {lean}`H`, with energy at most
$`E \ge 0`, and let $`R_k \to \infty` be heights. Then there are a subsequence $`\psi`, a finite set
$`Z` in the strip $`\mathbb{R} \times [0, 1)` with $`\# Z \cdot \delta \le E`, and a map $`v` of
period one in $`t`, $`C^1` off the translates $`Z + (0, n)` of $`Z` and solving there the Floer
equation for the datum $`\varepsilon H(\varepsilon t) dt` and the structures $`J_{\infty}(t)`, whose
energy density is integrable over the strip with integral at most {lean}`E`, such that the
translated ends $`u_{\psi n}(\mathcal{l}(z + (R_{\psi n}, 0)))` converge to $`v` off the translates
of $`Z`, locally uniformly after applying {lean}`e`, and the loops of $`v` converge uniformly after
applying {lean}`e`, and pointwise in {lean}`M`, to a one-periodic orbit $`x_-` of
$`\varepsilon H(\varepsilon t)` as $`s \to -\infty` and to a one-periodic orbit $`x_+` as
$`s \to \infty`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_subseq_off_translates_comp_realChart_positive
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hJend : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jend)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jend t x))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    {c : ℝ} (hc : 0 < c)
    (hJc : ∀ t x v, c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (Jend t x v))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
          ENNReal.ofReal E) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n z ↦ e (u (ψ n) (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))))
          (e ∘ v) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v
              y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v y ≤ E ∧
        (∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (fun y ↦ p.endSign * H (p.endSign * t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨δ, hδ, h1⟩ :=
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_translates_comp_realChart_positive
      hω p hH (hHs.of_le (by norm_num)) hJ (fun α ↦ (hJend α).of_le (by norm_num)) hJt he he_inj
  refine ⟨δ, hδ, fun u R E hR hu hfl hE0 hE ↦ ?_⟩
  obtain ⟨ψ, Z, v, hψ, hZ, hcard, -, hvC1, hvper, hconv, -, -, hvfl, hvint, hvE⟩ :=
    h1 hR hu hfl hE0 hE
  -- The limit is a Floer cylinder of finite energy for the end data, so it has orbits at its ends.
  have hHs' := contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs
  have hJ' (α : M) :=
    (hω.contDiffOn_almostComplexInChartAt_and_hamiltonianVectorFieldInChartAt_cylindrical (n := 3)
      hHs' hJend α).1
  exact ⟨ψ, Z, v, hψ, hZ, hcard, hvC1, hvper, hconv, hvfl, hvint, hvE,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_off_translates hHs'
      (p.periodic_endSign_mul hH) hJ' he he_inj hde hc hJc hnd hvC1 hvper hvfl hvint,
    hω.exists_mem_periodicSolutions_tendstoUniformly_atTop_of_floer_off_translates hHs'
      (p.periodic_endSign_mul hH) hJ' he he_inj hde hc hJc hnd hvC1 hvper hvfl hvint⟩

end TauCeti.SmoothTwoForm.IsNondegenerate
