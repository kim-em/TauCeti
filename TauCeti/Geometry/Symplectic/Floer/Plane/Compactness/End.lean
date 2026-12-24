/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Basic
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift
import TauCeti.Order.Interval.Set.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness along the end of PSS planes

The Piunikhin–Salamon–Schwarz maps count solutions $`u : \mathbb{C} \to X` of the perturbed
Cauchy–Riemann equation $`(du - X_K)^{0,1} = 0` for the perturbation $`K` of a PSS plane $`p`
({name}`TauCeti.Floer.PSSPlane.perturbation`), built from a period-one Hamiltonian $`H`. The
compactness theorems of {module}`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Basic` apply on
a fixed compact window of the plane. Breaking along the end concerns windows that move off to
$`\infty` instead: a sequence of solutions $`u_k` is read along the end at heights $`R_k`, through
the translated ends

$`v_k(s, t) = u_k(\varphi(s + R_k, t))`,

where $`\varphi(s, t) = \exp(2\pi (s + i t))` is the end lift of the positive plane in real
coordinates. These windows are where Floer cylinders break off when $`R_k \to \infty`.

Both planes are read in the coordinates of the positive plane: the perturbation of a plane $`p` with
end sign $`\varepsilon` given by $`H` is the perturbation of the positive plane given by the
Hamiltonian $`H'(t) = \varepsilon H(\varepsilon t)`
({name}`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), which is $`H` for the positive plane and
$`-H(-t)` for the negative plane. This file proves that the $`v_k` converge off finitely many
bubbling points, uniformly in the heights, from two facts.

* *One equation for all heights.* Beyond $`s = 2` the perturbation of the positive plane pulls back
  to the cylindrical datum $`H'(t)\, dt` along $`\varphi`
  ({name}`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift`).
  It does not depend on $`s`, so if the almost complex structures $`J` are cylindrical far out on
  the end, $`J(\varphi(s, t), x) = J_{\infty}(t, x)` for $`s \ge T_0`, every translated end $`v_k`
  solves the same Floer equation for $`H'(t)\, dt` and $`J_{\infty}`, whatever the height.
* *Energy.* The energy of a translated end over a window of angular width one is the energy of
  $`u_k \circ \varphi` over the translated window, so it is at most the energy of $`u_k` over the
  plane
  ({name}`TauCeti.SymplecticForm.setLIntegral_floerEnergyDensity_comp_realChart_positive_add_le`).

The compactness theorem for Floer solutions of bounded energy therefore applies to the $`v_k` on a
fixed window, with a threshold $`\delta` that does not depend on the heights.

The results are stated for a fixed compact window
$`D \subseteq (\max T_0 2, \infty) \times (t_0, t_0 + 1)`, of angular width less than one so that
$`\varphi` is injective on it; two such windows cover any compact part of the half-cylinder.

* *Vector-space targets.* For a symplectic vector space $`(V, \omega)` and a compact set
  $`B \subseteq V` there is $`\delta > 0` such that for all heights $`R_k \ge 0` and every sequence
  of solutions with energy at most $`E` and $`v_k(\Omega) \subseteq B`, a subsequence of the $`v_k`
  converges locally uniformly on $`\Omega` off a finite set $`Z` with $`\#Z \cdot \delta \le E`
  ({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_realChart_positive_add)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_realChart_positive_add`
  in the namespace {name}`TauCeti.SymplecticForm`).
* *Symplectic charts of a manifold.* The same holds for solutions in a manifold $`M` whose
  translated ends map $`\Omega` into a compact subset $`C` of the source of a symplectic chart; the
  coordinate maps converge locally uniformly off $`Z`, and the maps converge pointwise in $`M`
  ({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_realChart_positive_add)}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_realChart_positive_add`
  in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). In a manifold, the two facts
  above are
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.contMDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add)}`contMDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add`
  in the same namespace, which also gives the version in a closed manifold with no condition on the
  images ({module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Compactness.Closed`).

For smooth solutions the convergence holds in $`C^1` off $`Z`, and the limit $`v` is a $`C^1`
solution on $`\Omega \setminus Z` of the Floer equation for the cylindrical datum
$`\varepsilon H(\varepsilon t) dt` and the structures $`J_{\infty}(t)`, with energy over
$`\Omega \setminus Z` at most $`E`. In a symplectic chart the coordinate maps and their derivatives
converge. These are
{forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_comp_realChart_positive_add)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_comp_realChart_positive_add`
in the namespaces {name}`TauCeti.SymplecticForm` and {name}`TauCeti.SmoothTwoForm.IsNondegenerate`.
They follow from the $`C^1` compactness theorems for fixed data,
{name (full := TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset`
in the same two namespaces, applied to the translated ends.

For solutions whose end loops have actions converging to $`a_k` with $`\varepsilon a_k \le A`, and
$`|H| \le b`, the energy is at most $`A + b`
({name}`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_pssPlanePerturbation_le` and
{name}`TauCeti.SmoothTwoForm.IsNondegenerate.lintegral_floerEnergyDensity_pssPlanePerturbation_le`).
The bubbles at the points of $`Z`, and the assembly of the levels into a broken configuration, are
not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off finitely many points) and Chapter 12 (the PSS isomorphism).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Manifold

namespace TauCeti

namespace SymplecticForm

open Floer Floer.PSSPlane

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H : ℝ → V → ℝ}

omit [FiniteDimensional ℝ V] in
/-- *The end datum of a PSS plane.* The Hamiltonian $`\varepsilon H(\varepsilon t)` of the end of
{lean}`p`, for which {lean}`p` is the positive plane, is $`C^3`, and so is its cylindrical datum
$`\varepsilon H(\varepsilon t) dt`. -/
private theorem contDiff_uncurry_endSign_mul_and_contDiff_uncurry_snd (p : PSSPlane)
    (hHs : ContDiff ℝ 3 (uncurry H)) :
    ContDiff ℝ 3 (uncurry fun t x ↦ p.endSign * H (p.endSign * t) x) ∧
      ContDiff ℝ 3 (uncurry fun (w : ℝ × ℝ) x ↦ p.endSign * H (p.endSign * w.2) x) := by
  have hHs' : ContDiff ℝ 3 (uncurry fun t x ↦ p.endSign * H (p.endSign * t) x) :=
    contDiff_const.mul (hHs.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd))
  exact ⟨hHs', hHs'.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)⟩

omit [FiniteDimensional ℝ V] in
/-- A translated end $`v(z) = u(\varphi(z + (R, 0)))` of the positive plane is $`C^n` when {lean}`u`
is. -/
private theorem contDiff_comp_realChart_positive_add {n : WithTop ℕ∞} {u : ℝ × ℝ → V} (R : ℝ)
    (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) :=
  hu.comp ((contDiff_realChart positive.contDiff_cylindricalEndLift).comp
    (contDiff_id.add contDiff_const))

/-- *A translated end of the positive plane.* Let {lean}`u` be a $`C^3` solution on the plane of the
Floer equation for the perturbation of the positive plane given by {lean}`H`, with energy at most
{lean}`E`, for structures {lean}`J` with $`J(\varphi(s, t), x) = J_{\infty}(t, x)` for $`s \ge T_0`.
If the translate by $`(R, 0)` of an open set {lean}`Ω` lies in the band
$`(\max T_0 2, \infty) \times (t_0, t_0 + 1)` and $`v(z) = u(\varphi(z + (R, 0)))` maps {lean}`Ω`
into a set on which $`J_{\infty}(t)` is tamed by {lean}`ω` for $`(s, t) \in \Omega`, then $`v` is
$`C^3`, solves the Floer equation for $`H(t)\, dt` and $`J_{\infty}` on {lean}`Ω`, and its energy
density is integrable on {lean}`Ω` with integral at most {lean}`E`. -/
private theorem contDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add
    (ω : SymplecticForm V) (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} {Jend : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    {B : Set V} {Ω : Set (ℝ × ℝ)} (hJt : ∀ z ∈ Ω, ∀ x ∈ B, ω.Tames (Jend z.2 x)) (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → V} {R E t₀ : ℝ}
    (hΩT : ∀ z ∈ Ω, z + (R, 0) ∈ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1)) (hu : ContDiff ℝ 3 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedFDeriv (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hE0 : 0 ≤ E)
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x I) u z) ≤ ENNReal.ofReal E)
    (huB : MapsTo (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) Ω B) :
    ContDiff ℝ 3 (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) ∧
      (∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jend z.2 (u (realChart positive.cylindricalEndLift (z + (R, 0)))))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0))))) Ω ∧
      ∫ z in Ω, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) z ≤ E := by
  set e := realChart positive.cylindricalEndLift
  set v : ℝ × ℝ → V := fun z ↦ u (e (z + (R, 0)))
  have hvC : ContDiff ℝ 3 v := contDiff_comp_realChart_positive_add R hu
  -- Beyond `T₀` the structure is `J_∞(t)` and beyond `2` the datum is `H(t) dt`, so `v` solves the
  -- cylindrical equation.
  have hvfl (z : ℝ × ℝ) (hz : z ∈ Ω) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jend z.2 (v z)) (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z : ℝ × ℝ →ₗ[ℝ] V) := by
    obtain ⟨h₁, -⟩ := hΩT z hz
    have h := isComplexLinearMap_perturbedFDeriv_comp_realChart_cylindricalEndLift (T₀ := 2)
      (fun _ x _ hw ↦ perturbation_eq_smul_endAngularForm hw x) hH
      (by simpa using (le_max_right _ _).trans (mem_Ioi.1 h₁).le)
      (hu.differentiable (by norm_num) _)
      (((hHs.differentiable (by norm_num)).comp
        (differentiable_const _ |>.prodMk differentiable_id)) _) (hfl (e (z + (R, 0))))
    rw [hJ _ _ _ ((le_max_left _ _).trans (mem_Ioi.1 h₁).le)] at h
    have heq := ω.perturbedFDeriv_comp_add_right (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ e) (R, 0) z
    simp only [Prod.snd_add, add_zero, comp_apply] at heq
    rw [heq]
    simpa using h
  -- The energy of `v` over `Ω` is at most the energy of `u` over the plane.
  have hlin : ∫⁻ z in Ω, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) ≤
      ENNReal.ofReal E :=
    (ω.setLIntegral_floerEnergyDensity_comp_realChart_positive_add_le hH (hHs.of_le (by norm_num))
      (t₀ := t₀) le_rfl (hu.differentiable (by norm_num)).differentiableOn R
      hΩ.measurableSet fun z hz ↦ ⟨(le_max_right _ _).trans_lt (hΩT z hz).1,
        Ioo_subset_Ico_self (hΩT z hz).2⟩).trans ((setLIntegral_le_lintegral _ _).trans hE)
  have hKt : ContDiff ℝ 1 (uncurry fun w : ℝ × ℝ ↦ H w.2) :=
    (hHs.of_le (by norm_num)).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  exact ⟨hvC, hvfl, ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ
    subset_rfl (hvC.of_le (by norm_num)).contDiffOn contDiffOn_const hKt.contDiffOn
    (fun z hz ↦ ω.floerEnergyDensity_nonneg (hJt z hz _ (huB hz)) (hvfl z hz)) hE0 hlin⟩

/-- *The translated ends of PSS planes converge off finitely many bubbling points.* Let {lean}`p` be
a PSS plane with end sign $`\varepsilon`, {lean}`H` a period-one $`C^3` Hamiltonian on {lean}`V`,
and $`J(z, x)` structures on {lean}`V` which are cylindrical far out on the end,
$`J(\varphi(s, t), x) = J_{\infty}(t, x)` for $`s \ge T_0`, where $`\varphi` is the end lift of the
positive plane in real coordinates. Fix compact sets
$`D \subseteq (\max T_0 2, \infty) \times (t_0, t_0 + 1)` and $`B \subseteq V`, and let
$`J_{\infty}(t, x)` be tamed by {lean}`ω` for $`(s, t) \in D` and $`x \in B`, with
$`((s, t), x) \mapsto J_{\infty}(t, x)` $`C^2` on an open set containing $`D \times B`. There is a
threshold $`\delta > 0` with the following property. Let $`u_k` be $`C^3` solutions on the plane of
the Floer equation for $`J(z, u)` and the perturbation of {lean}`p` given by {lean}`H`, with energy
at most $`E \ge 0`, let $`R_k \ge 0` be heights, and let the translated ends
$`v_k(z) = u_k(\varphi(z + (R_k, 0)))` map an open $`\Omega \subseteq D` into {lean}`B`. Then there
are a subsequence $`\psi`, a finite set $`Z \subseteq \Omega` with $`\#Z \cdot \delta \le E`, and a
continuous $`v : \Omega \setminus Z \to B` such that along $`\psi` every disc about a point of $`Z`
eventually carries energy at least $`\delta` for the cylindrical datum
$`\varepsilon H(\varepsilon t) dt`, the differentials of the $`v_k` are uniformly bounded on every
compact subset of $`\Omega \setminus Z`, and $`v_{\psi n} \to v` locally uniformly on
$`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_realChart_positive_add
    (ω : SymplecticForm V) (p : PSSPlane) (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} {Jend : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {B : Set V} {t₀ : ℝ}
    (hJt : ∀ z ∈ D, ∀ x ∈ B, ω.Tames (Jend z.2 x)) (hW : IsOpen W)
    (hJend : ContDiffOn ℝ 2
      (fun q : (ℝ × ℝ) × V ↦ (Jend q.1.2 q.2).toLinearMap.toContinuousLinearMap) W)
    (hD : IsCompact D) (hDT : D ⊆ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1)) (hB : IsCompact B)
    (hDBW : D ×ˢ B ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃R : ℕ → ℝ⦄ ⦃E : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, 0 ≤ R k) → (∀ k, ContDiff ℝ 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x I) (u k) z
          : ℝ × ℝ →ₗ[ℝ] V)) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x I) (u k) z) ≤
          ENNReal.ofReal E) →
      (∀ k, MapsTo (fun z ↦ u k (realChart positive.cylindricalEndLift (z + (R k, 0)))) Ω B) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
          (fun z ↦ u (ψ n) (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))) y) ∧
        (∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ L, ∀ n, ∀ y ∈ C,
          ‖fderiv ℝ (fun z ↦ u (ψ n) (realChart positive.cylindricalEndLift
            (z + (R (ψ n), 0)))) y‖ ≤ L) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) B ∧
        TendstoLocallyUniformlyOn (fun n z ↦ u (ψ n) (realChart positive.cylindricalEndLift
          (z + (R (ψ n), 0)))) v atTop (Ω \ ↑Z) := by
  -- The plane `p` is the positive plane for the Hamiltonian `ε H(ε t)`, and the cylindrical datum
  -- `ε H(ε t) dt` of the end is smooth.
  obtain ⟨hHs', hKt⟩ := contDiff_uncurry_endSign_mul_and_contDiff_uncurry_snd p hHs
  obtain ⟨δ, hδ, hconv⟩ := ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset
    (Ks := fun _ _ ↦ 0) (J := fun z ↦ Jend z.2) hW contDiffOn_const hKt.contDiffOn hJend hD hB
    hDBW hJt
  refine ⟨δ, hδ, fun Ω u R E hΩ hΩD hR hu hfl hE0 hE huB ↦ ?_⟩
  rw [perturbation_eq_positive p H] at hfl hE
  -- The translated windows lie in the band `(max T₀ 2, ∞) × (t₀, t₀ + 1)` of the end.
  have hΩT (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ω) :
      z + (R k, 0) ∈ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1) :=
    add_mk_zero_mem_Ioi_prod (hDT (hΩD hz)) (hR k)
  have h (k : ℕ) :=
    contDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add ω
      (p.periodic_endSign_mul hH) hHs' hJ (fun z hz ↦ hJt z (hΩD hz)) hΩ (hΩT k) (hu k) (hfl k) hE0
      (hE k) (huB k)
  exact hconv hΩ hΩD (fun k ↦ (h k).1.contDiffOn) (fun k ↦ (h k).2.1) huB (fun k ↦ (h k).2.2.1)
    fun k ↦ (h k).2.2.2

/-- *The translated ends of smooth PSS planes converge in $`C^1` off finitely many bubbling points
to a solution of the cylindrical Floer equation on $`\Omega \setminus Z`.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_realChart_positive_add`,
there is a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth solutions on
the plane of the Floer equation for $`J(z, u)` and the perturbation of {lean}`p` given by {lean}`H`,
with energy at most $`E \ge 0`, let $`R_k \ge 0` be heights, and let the translated ends
$`v_k(z) = u_k(\varphi(z + (R_k, 0)))` map an open $`\Omega \subseteq D` into {lean}`B`. Then there
are a subsequence $`\psi`, a finite set $`Z \subseteq \Omega` with $`\#Z \cdot \delta \le E`, and a
map $`v : \Omega \setminus Z \to B` such that along $`\psi` every disc about a point of $`Z`
eventually carries energy at least $`\delta` for the cylindrical datum
$`\varepsilon H(\varepsilon t) dt`, $`v_{\psi n} \to v` and $`dv_{\psi n} \to dv` locally uniformly
on $`\Omega \setminus Z`, $`v` is a $`C^1` solution on $`\Omega \setminus Z` of the Floer equation
for the datum $`\varepsilon H(\varepsilon t) dt` and the structures $`J_{\infty}(t)`, and the energy
of $`v` over $`\Omega \setminus Z` is finite and at most $`E`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_comp_realChart_positive_add
    (ω : SymplecticForm V) (p : PSSPlane) (hH : Periodic H 1) (hHs : ContDiff ℝ 3 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {T₀ : ℝ} {Jend : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {B : Set V} {t₀ : ℝ}
    (hJt : ∀ z ∈ D, ∀ x ∈ B, ω.Tames (Jend z.2 x)) (hW : IsOpen W)
    (hJend : ContDiffOn ℝ 2
      (fun q : (ℝ × ℝ) × V ↦ (Jend q.1.2 q.2).toLinearMap.toContinuousLinearMap) W)
    (hD : IsCompact D) (hDT : D ⊆ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1)) (hB : IsCompact B)
    (hDBW : D ×ˢ B ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃R : ℕ → ℝ⦄ ⦃E : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, 0 ≤ R k) → (∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x I) (u k) z
          : ℝ × ℝ →ₗ[ℝ] V)) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x I) (u k) z) ≤
          ENNReal.ofReal E) →
      (∀ k, MapsTo (fun z ↦ u k (realChart positive.cylindricalEndLift (z + (R k, 0)))) Ω B) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
          (fun z ↦ u (ψ n) (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))) y) ∧
        ContDiffOn ℝ 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) B ∧
        TendstoLocallyUniformlyOn (fun n z ↦ u (ψ n) (realChart positive.cylindricalEndLift
          (z + (R (ψ n), 0)))) v atTop (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ fun z ↦ u (ψ n)
          (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))) (fderiv ℝ v) atTop
          (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend z.2 (v z))
          (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v z
            : ℝ × ℝ →ₗ[ℝ] V)) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v) (Ω \ ↑Z) ∧
        ∫ z in Ω \ ↑Z, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v z ≤ E := by
  -- The plane `p` is the positive plane for the Hamiltonian `ε H(ε t)`, and the cylindrical datum
  -- `ε H(ε t) dt` of the end is smooth.
  obtain ⟨hHs', hKt⟩ := contDiff_uncurry_endSign_mul_and_contDiff_uncurry_snd p hHs
  obtain ⟨δ, hδ, hconv⟩ := ω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset
    (Ks := fun _ _ ↦ 0) (J := fun z ↦ Jend z.2) hW contDiffOn_const hKt.contDiffOn hJend hD hB
    hDBW hJt
  refine ⟨δ, hδ, fun Ω u R E hΩ hΩD hR hu hfl hE0 hE huB ↦ ?_⟩
  rw [perturbation_eq_positive p H] at hfl hE
  -- The translated windows lie in the band `(max T₀ 2, ∞) × (t₀, t₀ + 1)` of the end.
  have hΩT (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ω) :
      z + (R k, 0) ∈ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1) :=
    add_mk_zero_mem_Ioi_prod (hDT (hΩD hz)) (hR k)
  have h (k : ℕ) :=
    contDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add ω
      (p.periodic_endSign_mul hH) hHs' hJ (fun z hz ↦ hJt z (hΩD hz)) hΩ (hΩT k)
      ((hu k).of_le (WithTop.coe_le_coe.2 le_top)) (hfl k) hE0 (hE k) (huB k)
  exact hconv hΩ hΩD (fun k ↦ (contDiff_comp_realChart_positive_add (R k) (hu k)).contDiffOn)
    (fun k ↦ (h k).2.1) huB (fun k ↦ (h k).2.2.1) fun k ↦ (h k).2.2.2

end SymplecticForm

section Manifold

variable {E G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [NormedAddCommGroup V]
  {H : ℝ → M → ℝ}

namespace SmoothTwoForm.IsNondegenerate

open Floer Floer.PSSPlane

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {ω₀ : SymplecticForm V}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J' : ℝ × ℝ → V → AlmostComplexStructure V}

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] in
/-- A translated end $`v(z) = u(\varphi(z + (R, 0)))` of the positive plane in a manifold is $`C^n`
when {lean}`u` is. -/
private theorem contMDiff_comp_realChart_positive_add {n : WithTop ℕ∞} {u : ℝ × ℝ → M} (R : ℝ)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I n u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I n (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) :=
  hu.comp ((contDiff_realChart positive.contDiff_cylindricalEndLift).comp
    (contDiff_id.add contDiff_const)).contMDiff

/-- *A translated end of the positive plane in a manifold.* Let {lean}`u` be a $`C^3` solution on
the plane of the Floer equation for the perturbation of the positive plane given by {lean}`H`, with
energy at most {lean}`E`, for structures {lean}`J` with $`J(\varphi(s, t), x) = J_{\infty}(t, x)`
for $`s \ge T_0`. If the translate by $`(R, 0)` of an open set {lean}`Ω` lies in the band
$`(\max T_0 2, \infty) \times (t_0, t_0 + 1)` and $`v(z) = u(\varphi(z + (R, 0)))` maps {lean}`Ω`
into a set on which $`J_{\infty}(t)` is tamed by {lean}`ω` for $`(s, t) \in \Omega`, then $`v` is
$`C^3`, solves the Floer equation for $`H(t)\, dt` and $`J_{\infty}` on {lean}`Ω`, and its energy
density is integrable on {lean}`Ω` with integral at most {lean}`E`. -/
theorem contMDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add
    (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    {C : Set M} {Ω : Set (ℝ × ℝ)}
    (hJt : ∀ z ∈ Ω, ∀ x ∈ C, (hω.symplecticFormAt x).Tames (Jend z.2 x)) (hΩ : IsOpen Ω)
    {u : ℝ × ℝ → M} {R E t₀ : ℝ}
    (hΩT : ∀ z ∈ Ω, z + (R, 0) ∈ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1))
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u)
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) u
        z).toLinearMap)
    (hE0 : 0 ≤ E)
    (hE : ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E)
    (huC : MapsTo (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) Ω C) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) ∧
      (∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jend z.2 (u (realChart positive.cylindricalEndLift (z + (R, 0)))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2)
          (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0))))) Ω ∧
      ∫ z in Ω, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (fun z ↦ u (realChart positive.cylindricalEndLift (z + (R, 0)))) z ≤ E := by
  set e := realChart positive.cylindricalEndLift
  set v : ℝ × ℝ → M := fun z ↦ u (e (z + (R, 0)))
  have hHs₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H) := hHs.of_le (by norm_num)
  have hvC : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 v := contMDiff_comp_realChart_positive_add R hu
  -- Beyond `T₀` the structure is `J_∞(t)` and beyond `2` the datum is `H(t) dt`, so `v` solves the
  -- cylindrical equation.
  have hvfl (z : ℝ × ℝ) (hz : z ∈ Ω) : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (Jend z.2 (v z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z).toLinearMap := by
    obtain ⟨h₁, -⟩ := hΩT z hz
    have h := ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_positive hH hHs₁
      ((le_max_right _ _).trans (mem_Ioi.1 h₁).le) (hu.mdifferentiable (by norm_num) _)
      (hfl (e (z + (R, 0))))
    rw [hJ _ _ _ ((le_max_left _ _).trans (mem_Ioi.1 h₁).le)] at h
    have heq := ω.perturbedMFDeriv_comp_add_right (fun _ _ ↦ 0) (fun w ↦ H w.2) (u ∘ e) (R, 0) z
    simp only [Prod.snd_add, add_zero, comp_apply] at heq
    rw [heq]
    simpa using h
  -- The energy of `v` over `Ω` is at most the energy of `u` over the plane.
  have hlin : ∫⁻ z in Ω, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) ≤
      ENNReal.ofReal E :=
    (ω.setLIntegral_floerEnergyDensity_comp_realChart_positive_add_le hH hHs₁ (t₀ := t₀) le_rfl
      (hu.mdifferentiable (by norm_num)).mdifferentiableOn R
      hΩ.measurableSet fun z hz ↦ ⟨(le_max_right _ _).trans_lt (hΩT z hz).1,
        Ioo_subset_Ico_self (hΩT z hz).2⟩).trans ((setLIntegral_le_lintegral _ _).trans hE)
  -- The density is continuous on `Ω`, since the Hamiltonian vector fields of `0` and of `H(t)`
  -- are.
  have hX {F : ℝ × ℝ → M → ℝ} (hF : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry F)) :
      ContinuousOn (fun p : (ℝ × ℝ) × M ↦
        (⟨p.2, ω.hamiltonianVectorField (F p.1) p.2⟩ : TangentBundle I M)) (Ω ×ˢ univ) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 1) (by simp) hF).continuous.continuousOn
  have hH₂ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 2 (uncurry fun (w : ℝ × ℝ) x ↦ H w.2 x) :=
    (hHs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).of_le
      (by norm_num)
  exact ⟨hvC, hvfl, ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ
    subset_rfl (hvC.of_le (by norm_num)).contMDiffOn (hX contMDiff_const) (hX hH₂)
    (fun z hz ↦ floerEnergyDensity_nonneg (u := v) hω (hJt z hz _ (huC hz)) (hvfl z hz)) hE0 hlin⟩

omit [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] in
/-- *The end datum of a PSS plane read in a chart.* The Hamiltonian $`\varepsilon H(\varepsilon t)`
of the end of {lean}`p`, for which {lean}`p` is the positive plane, is $`C^3`; read in a chart
{lean}`φ`, its cylindrical datum $`\varepsilon H(\varepsilon t) dt` is $`C^3` on an open set
containing $`D \times \varphi(C)` on which the structures {lean}`J'` are $`C^2`. -/
private theorem contMDiff_and_exists_isOpen_and_contDiffOn_comp_symm (p : PSSPlane)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H))
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) {W : Set ((ℝ × ℝ) × V)}
    {D : Set (ℝ × ℝ)} {C : Set M} (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hCφ : C ⊆ φ.source) (hDCW : D ×ˢ (φ '' C) ⊆ W) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry fun t x ↦ p.endSign * H (p.endSign * t) x) ∧
      ∃ W' : Set ((ℝ × ℝ) × V), IsOpen W' ∧ D ×ˢ (φ '' C) ⊆ W' ∧
        ContDiffOn ℝ 3 (fun q : (ℝ × ℝ) × V ↦ p.endSign * H (p.endSign * q.1.2) (φ.symm q.2)) W' ∧
        ContDiffOn ℝ 2
          (fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W' := by
  have hHs' := contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs
  -- The datum is `C³` on `ℝ² × φ(U)`, which contains `D × φ(C)`.
  refine ⟨hHs', W ∩ univ ×ˢ φ.target, hW.inter (isOpen_univ.prod φ.open_target), ?_,
    (φ.contDiffOn_comp_symm_of_contMDiffOn
      (K := fun (w : ℝ × ℝ) x ↦ p.endSign * H (p.endSign * w.2) x)
      isOpen_univ (hHs'.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)).contMDiffOn (WithTop.coe_le_coe.2 le_top)).mono inter_subset_right,
    hJ'.mono inter_subset_left⟩
  refine subset_inter hDCW (prod_mono (subset_univ D) ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact φ.toPartialEquiv.map_source (hCφ hx)

/-- *The translated ends of PSS planes in a symplectic chart of a manifold converge off finitely
many bubbling points.* Let {lean}`p` be a PSS plane with end sign $`\varepsilon`, {lean}`H` a
period-one $`C^3` Hamiltonian on {lean}`M`, and $`J(z, x)` structures on the tangent spaces of
{lean}`M` which are cylindrical far out on the end, $`J(e(s, t), x) = J_{\infty}(t, x)` for
$`s \ge T_0`, where $`e` is the end lift of the positive plane in real coordinates. Let {lean}`φ` be
a smooth partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V`, and
$`D \subseteq (\max T_0 2, \infty) \times (t_0, t_0 + 1)` and {lean}`C ⊆ φ.source` compact, with
$`J_{\infty}(t, x)` tamed by {lean}`ω` for $`(s, t) \in D` and $`x \in C`. Let {lean}`φ` pull the
symplectic form {lean}`ω₀` back to {lean}`ω` at the points of {lean}`C`, and let {lean}`J'` be the
family $`J_{\infty}` read in the chart,
$`d\varphi_x \circ J_{\infty}(t, x) = J'((s, t), \varphi(x)) \circ d\varphi_x` for $`(s, t) \in D`
and $`x \in C`, and $`C^2` on an open set containing $`D \times \varphi(C)`. There is a threshold
$`\delta > 0` with the following property. Let $`u_k` be $`C^3` solutions on the plane of the Floer
equation for $`J(z, u)` and the perturbation of {lean}`p` given by {lean}`H`, with energy at most
$`E \ge 0`, let $`R_k \ge 0` be heights, and let the translated ends
$`v_k(z) = u_k(e(z + (R_k, 0)))` map an open $`\Omega \subseteq D` into {lean}`C`. Then there are a
subsequence $`\psi`, a finite set $`Z \subseteq \Omega` with $`\#Z \cdot \delta \le E`, and a map
$`v`, continuous on $`\Omega \setminus Z` with values in {lean}`C`, such that along $`\psi` every
disc about a point of $`Z` eventually carries energy at least $`\delta` for the cylindrical datum
$`\varepsilon H(\varepsilon t) dt`, the differentials of the coordinate maps
$`\varphi \circ v_{\psi n}` are uniformly bounded on every compact subset of $`\Omega \setminus Z`,
the coordinate maps converge to $`\varphi \circ v` locally uniformly on $`\Omega \setminus Z`, and
$`v_{\psi n} \to v` pointwise on $`\Omega \setminus Z`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_realChart_positive_add
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {C : Set M} {t₀ : ℝ}
    (hφ : ∀ x ∈ C, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJt : ∀ z ∈ D, ∀ x ∈ C, (hω.symplecticFormAt x).Tames (Jend z.2 x))
    (hJJ' : ∀ z ∈ D, ∀ x ∈ C,
      IsComplexLinearMap (Jend z.2 x) (J' z (φ x)) (mvfderiv I φ x).toLinearMap) (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hD : IsCompact D) (hDT : D ⊆ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1)) (hC : IsCompact C)
    (hCφ : C ⊆ φ.source) (hDCW : D ×ˢ (φ '' C) ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, 0 ≤ R k) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
          ENNReal.ofReal E) →
      (∀ k, MapsTo (fun z ↦ u k (realChart positive.cylindricalEndLift (z + (R k, 0)))) Ω C) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
          (fun z ↦ u (ψ n) (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))) y) ∧
        (∀ K, IsCompact K → K ⊆ Ω \ ↑Z → ∃ L, ∀ n, ∀ y ∈ K,
          ‖fderiv ℝ (φ ∘ fun z ↦ u (ψ n) (realChart positive.cylindricalEndLift
            (z + (R (ψ n), 0)))) y‖ ≤ L) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) C ∧
        TendstoLocallyUniformlyOn (fun n ↦ φ ∘ fun z ↦ u (ψ n)
          (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))) (φ ∘ v) atTop (Ω \ ↑Z) ∧
        ∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (ψ n)
          (realChart positive.cylindricalEndLift (y + (R (ψ n), 0)))) atTop (𝓝 (v y)) := by
  obtain ⟨hHs', W', hW', hDCW', hKt, hJ''⟩ :=
    contMDiff_and_exists_isOpen_and_contDiffOn_comp_symm p hHs φ hW hJ' hCφ hDCW
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset φ
    (Ks := fun _ _ ↦ 0) (Kt := fun w x ↦ p.endSign * H (p.endSign * w.2) x)
    (J := fun z ↦ Jend z.2) hφ hJJ' hW' contDiffOn_const hKt hJ'' hD hC hCφ hDCW' hJt
  refine ⟨δ, hδ, fun Ω u R E hΩ hΩD hR hu hfl hE0 hE huC ↦ ?_⟩
  rw [perturbation_eq_positive p H] at hfl hE
  -- The translated windows lie in the band `(max T₀ 2, ∞) × (t₀, t₀ + 1)` of the end.
  have hΩT (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ω) :
      z + (R k, 0) ∈ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1) :=
    add_mk_zero_mem_Ioi_prod (hDT (hΩD hz)) (hR k)
  have h (k : ℕ) :=
    contMDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add hω
      (p.periodic_endSign_mul hH) hHs' hJ (fun z hz ↦ hJt z (hΩD hz)) hΩ (hΩT k) (hu k) (hfl k) hE0
      (hE k) (huC k)
  exact hconv hΩ hΩD (fun k ↦ (h k).1.contMDiffOn) (fun k ↦ (h k).2.1) huC
    (fun k ↦ (h k).2.2.1) fun k ↦ (h k).2.2.2

/-- *The translated ends of smooth PSS planes in a symplectic chart of a manifold converge in $`C^1`
off finitely many bubbling points to a solution of the cylindrical Floer equation on
$`\Omega \setminus Z`.* Under the hypotheses of
{name}`exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset_comp_realChart_positive_add`,
there is a threshold $`\delta > 0` with the following property. Let $`u_k` be smooth solutions on
the plane of the Floer equation for $`J(z, u)` and the perturbation of {lean}`p` given by {lean}`H`,
with energy at most $`E \ge 0`, let $`R_k \ge 0` be heights, and let the translated ends
$`v_k(z) = u_k(e(z + (R_k, 0)))` map an open $`\Omega \subseteq D` into {lean}`C`. Then there are a
subsequence $`\psi`, a finite set $`Z \subseteq \Omega` with $`\#Z \cdot \delta \le E`, and a map
$`v` with values in {lean}`C` on $`\Omega \setminus Z` such that along $`\psi` every disc about a
point of $`Z` eventually carries energy at least $`\delta` for the cylindrical datum
$`\varepsilon H(\varepsilon t) dt`, the coordinate maps $`\varphi \circ v_{\psi n}` and their
derivatives converge to $`\varphi \circ v` and its derivative locally uniformly on
$`\Omega \setminus Z`, $`v` is a $`C^1` solution on $`\Omega \setminus Z` of the Floer equation for
the datum $`\varepsilon H(\varepsilon t) dt` and the structures $`J_{\infty}(t)`, and the energy of
$`v` over $`\Omega \setminus Z` is finite and at most {lean}`E`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset_comp_realChart_positive_add
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H)) {T₀ : ℝ}
    {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {C : Set M} {t₀ : ℝ}
    (hφ : ∀ x ∈ C, ∀ v w : TangentSpace I x,
      ω.eval₂ x v w = ω₀ (mvfderiv I φ x v) (mvfderiv I φ x w))
    (hJt : ∀ z ∈ D, ∀ x ∈ C, (hω.symplecticFormAt x).Tames (Jend z.2 x))
    (hJJ' : ∀ z ∈ D, ∀ x ∈ C,
      IsComplexLinearMap (Jend z.2 x) (J' z (φ x)) (mvfderiv I φ x).toLinearMap) (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2
      (fun q : (ℝ × ℝ) × V ↦ (J' q.1 q.2).toLinearMap.toContinuousLinearMap) W)
    (hD : IsCompact D) (hDT : D ⊆ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1)) (hC : IsCompact C)
    (hCφ : C ⊆ φ.source) (hDCW : D ×ˢ (φ '' C) ⊆ W) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ k, 0 ≤ R k) → (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k)
          z).toLinearMap) →
      0 ≤ E →
      (∀ k, ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤
          ENNReal.ofReal E) →
      (∀ k, MapsTo (fun z ↦ u k (realChart positive.cylindricalEndLift (z + (R k, 0)))) Ω C) →
      ∃ (ψ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono ψ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x)
          (fun z ↦ u (ψ n) (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) C ∧
        TendstoLocallyUniformlyOn (fun n ↦ φ ∘ fun z ↦ u (ψ n)
          (realChart positive.cylindricalEndLift (z + (R (ψ n), 0)))) (φ ∘ v) atTop (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (φ ∘ fun z ↦ u (ψ n)
          (realChart positive.cylindricalEndLift (z + (R (ψ n), 0))))) (fderiv ℝ (φ ∘ v)) atTop
          (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jend z.2 (v z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v
            z).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v) (Ω \ ↑Z) ∧
        ∫ z in Ω \ ↑Z, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w x ↦ p.endSign * H (p.endSign * w.2) x) v z ≤ E := by
  obtain ⟨hHs', W', hW', hDCW', hKt, hJ''⟩ :=
    contMDiff_and_exists_isOpen_and_contDiffOn_comp_symm p hHs φ hW hJ' hCφ hDCW
  obtain ⟨δ, hδ, hconv⟩ := hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset
    φ (Ks := fun _ _ ↦ 0) (Kt := fun w x ↦ p.endSign * H (p.endSign * w.2) x)
    (J := fun z ↦ Jend z.2) hφ hJJ' hW' contDiffOn_const hKt hJ'' hD hC hCφ hDCW' hJt
  refine ⟨δ, hδ, fun Ω u R E hΩ hΩD hR hu hfl hE0 hE huC ↦ ?_⟩
  rw [perturbation_eq_positive p H] at hfl hE
  -- The translated windows lie in the band `(max T₀ 2, ∞) × (t₀, t₀ + 1)` of the end.
  have hΩT (k : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ω) :
      z + (R k, 0) ∈ Ioi (max T₀ 2) ×ˢ Ioo t₀ (t₀ + 1) :=
    add_mk_zero_mem_Ioi_prod (hDT (hΩD hz)) (hR k)
  have h (k : ℕ) :=
    contMDiff_and_isComplexLinearMap_and_integral_le_comp_realChart_positive_add hω
      (p.periodic_endSign_mul hH) hHs' hJ (fun z hz ↦ hJt z (hΩD hz)) hΩ (hΩT k)
      ((hu k).of_le (WithTop.coe_le_coe.2 le_top)) (hfl k) hE0 (hE k) (huC k)
  exact hconv hΩ hΩD (fun k ↦ (contMDiff_comp_realChart_positive_add (R k) (hu k)).contMDiffOn)
    (fun k ↦ (h k).2.1) huC (fun k ↦ (h k).2.2.1) fun k ↦ (h k).2.2.2

end SmoothTwoForm.IsNondegenerate

end Manifold

end TauCeti
