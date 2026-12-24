/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Basic
public import TauCeti.Geometry.Symplectic.Floer.DerivativeConvergence
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Floer.ParameterAugmentation
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of Floer solutions off the bubbling points

Let $`(V, \omega)` be a finite-dimensional symplectic vector space, $`K = K_s ds + K_t dt` a
perturbation and $`J(z, x)` a family of $`\omega`-tame almost complex structures on $`V`, depending
on the domain point $`z \in \mathbb{R} \times \mathbb{R}`. The compactness theorem for Floer
solutions
({name}`TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset`)
extracts from a sequence $`u_k` of solutions of $`(du - X_K)^{0,1} = 0` with image in a compact set
and energy at most $`E` a subsequence converging locally uniformly to a continuous map $`v` off a
finite set $`Z` of bubbling points. This file shows that, for smooth solutions, $`v` is a Floer
solution on the complement of $`Z` and the convergence holds in $`C^1`:

* $`v` is $`C^1` on $`\Omega \setminus Z`, the derivatives $`du_k` converge to $`dv` locally
  uniformly on $`\Omega \setminus Z`, and $`v` solves $`(dv - X_K)^{0,1} = 0` at every point of
  $`\Omega \setminus Z`;
* the energy of $`v` over $`\Omega \setminus Z` is finite and at most $`E`.

This is the statement of Gromov–Floer convergence away from the bubbling points: the limit is a
component of the limiting configuration, to which the bubbles at the points of $`Z` and the
cylinders breaking off at the ends are to be attached.

The first point is the $`C^1` convergence theorem for the coordinate equation
$`\partial_t u - X(z, u)\, i = J(z, u)(\partial_s u - X(z, u)\, 1)`
({name}`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_floer`), read in the coordinate
{name}`Complex.equivRealProdCLM` of the domain. For the equation
$`\partial_t u - X(z, u)(0, 1) = J(z, u)(\partial_s u - X(z, u)(1, 0))` on
$`\mathbb{R} \times \mathbb{R}`, with $`C^1` data $`J` and $`X`, where $`J^2 = -1` along the
solutions, and a finite-dimensional normed target, it is
{forward}`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub`; this form also
applies to the coordinate expressions of Floer solutions in a chart of a manifold. When the data
also depend on a parameter $`p_n \to p_0` in a finite-dimensional normed space, as do the data
$`J(c_n + \varepsilon_n z, x)` and $`\varepsilon_n X(c_n + \varepsilon_n z, x)` of rescaled
solutions, the derivatives converge to a solution of the equation at $`p_0`
({forward}`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub_parametric`, by
adjoining the parameter to the target); this is the form used for rescaled solutions. In the form of
the Floer equation used here it is
{forward}`TauCeti.SymplecticForm.tendstoLocallyUniformlyOn_fderiv_of_floer`. The Floer equation is
the coordinate equation for the Hamiltonian one-form $`X = X_K`
({name}`TauCeti.SymplecticForm.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub`).
The second point comes from the accounting of the energy at the bubbling points below.

The energy that the limit loses is accounted for at the bubbling points. The energy densities
converge to that of $`v` locally uniformly on $`\Omega \setminus Z`
({name}`TauCeti.SymplecticForm.tendstoLocallyUniformlyOn_floerEnergyDensity`), so along a further
subsequence every bubbling point $`z` carries a mass $`m z \ge \delta`: for small $`\varepsilon > 0`
the energies of the discs $`B_{\varepsilon}(z)` converge to $`m z` plus the energy of $`v` on the
punctured disc. Moreover $`\int_{\Omega \setminus Z} e(v) + \sum m z \le E`
({forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset)}`SymplecticForm.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset`,
from
{name}`TauCeti.exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration`).
The mass of $`z` is the energy available to the bubbles at $`z`: the area of a bubble obtained by
rescaling at $`z` is at most the lower limit of the energies of every disc about $`z`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Rescaling.Basic")}`TauCeti.SymplecticForm.lintegral_symplecticForm_le_liminf_of_tendsto_rescale`).
Since the masses are at least $`\delta`, this accounting also gives the bound
$`\int_{\Omega \setminus Z} e(v) \le E` of the $`C^1` theorem, which is read off from it.

The same holds for solutions in a symplectic chart of a manifold, in the namespace
{name (scope := "TauCeti.Geometry.Manifold.TwoForm.Basic")}`TauCeti.SmoothTwoForm` of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold`:
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset`
and
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset`.

## Main results

* {forward}`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub`: smooth
  solutions of the coordinate Floer equation on $`\mathbb{R} \times \mathbb{R}` with locally bounded
  derivatives converging pointwise converge in $`C^1` to a solution.
* {forward}`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub_parametric`:
  the same $`C^1` convergence over converging parameters $`p_n \to p_0`, for a finite-dimensional
  normed target, by adjoining the parameter.
* {forward}`TauCeti.SymplecticForm.tendstoLocallyUniformlyOn_fderiv_of_floer`: smooth Floer
  solutions with locally bounded derivatives converging pointwise converge in $`C^1` to a Floer
  solution.
* {forward}`TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset`:
  smooth Floer solutions of bounded energy converge in $`C^1` off finitely many bubbling points to a
  Floer solution of energy at most $`E`.
* {forward (full := TauCeti.SymplecticForm.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset)}`SymplecticForm.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset`:
  along a further subsequence every bubbling point carries an energy mass of at least $`\delta`, and
  the energy of the limit and the masses together are at most $`E`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS Colloquium
  Publications *52*, 2012, Section 4.6 (convergence away from the bubbling points) and
  Section 8.1 (inhomogeneous equations).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The derivatives of solutions of the coordinate Floer equation converge.* Let {lean}`J` and
{lean}`X` be $`C^1` on an open set $`W \subseteq (\mathbb{R} \times \mathbb{R}) \times V`, and let
$`\Omega \subseteq \mathbb{R} \times \mathbb{R}` be open. Let $`u_n` be smooth solutions of
$`\partial_t u - X(z, u)(0, 1) = J(z, u)(\partial_s u - X(z, u)(1, 0))` on {lean}`Ω`, along which
$`J^2 = -1`, whose derivatives are bounded on each compact subset of {lean}`Ω` uniformly in $`n`,
and which converge pointwise on {lean}`Ω` to a map {lean}`v` whose graph over {lean}`Ω` lies in
{lean}`W`. Then {lean}`v` is $`C^1` on {lean}`Ω`, $`du_n \to dv` locally uniformly on {lean}`Ω`, and
{lean}`v` solves the equation on {lean}`Ω`. This is
{name}`TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_floer` read in the coordinate
{name}`Complex.equivRealProdCLM` of the domain. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub
    {J : (ℝ × ℝ) × V → V →L[ℝ] V} {X : (ℝ × ℝ) × V → ℝ × ℝ →L[ℝ] V}
    {W : Set ((ℝ × ℝ) × V)} {Ω : Set (ℝ × ℝ)} (hW : IsOpen W) (hJ : ContDiffOn ℝ 1 J W)
    (hX : ContDiffOn ℝ 1 X W) (hΩ : IsOpen Ω) {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V}
    (hvW : ∀ z ∈ Ω, (z, v z) ∈ W) (hu : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (u n) Ω)
    (hJsq : ∀ n, ∀ z ∈ Ω, ∀ w, J (z, u n z) (J (z, u n z) w) = -w)
    (hfl : ∀ n, ∀ z ∈ Ω, fderiv ℝ (u n) z stdComplexLineImag - X (z, u n z) stdComplexLineImag =
      J (z, u n z) (fderiv ℝ (u n) z stdComplexLineReal - X (z, u n z) stdComplexLineReal))
    (hbd : ∀ C, IsCompact C → C ⊆ Ω → ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M)
    (hlim : ∀ z ∈ Ω, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop Ω ∧
      ∀ z ∈ Ω, fderiv ℝ v z stdComplexLineImag - X (z, v z) stdComplexLineImag =
        J (z, v z) (fderiv ℝ v z stdComplexLineReal - X (z, v z) stdComplexLineReal) := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set g : ℂ × V → (ℝ × ℝ) × V := fun q ↦ (e q.1, q.2)
  have hg {n : WithTop ℕ∞} : ContDiff ℝ n g := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  -- Derivatives of `u n ∘ e` are bounded on compact subsets of `e ⁻¹' Ω`.
  have hbd' : ∀ C, IsCompact C → C ⊆ e ⁻¹' Ω →
      ∃ M, ∀ n, ∀ y ∈ C, ‖fderiv ℝ (u n ∘ e) y‖ ≤ M := by
    intro C hC hCΩ
    obtain ⟨M, hM⟩ := hbd (e '' C) (hC.image e.continuous) (image_subset_iff.2 hCΩ)
    refine ⟨M * ‖(e : ℂ →L[ℝ] ℝ × ℝ)‖, fun n y hy ↦ ?_⟩
    rw [e.comp_right_fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM n _ (mem_image_of_mem e hy)) (norm_nonneg _))
  -- The theorem in the complex coordinate, for `u n ∘ e` on `e ⁻¹' Ω`.
  obtain ⟨hv', hconv', heq'⟩ := tendstoLocallyUniformlyOn_fderiv_of_floer
    (J := fun q ↦ J (g q)) (X := fun q ↦ X (g q) ∘L (e : ℂ →L[ℝ] ℝ × ℝ))
    (W := g ⁻¹' W) (Ω := e ⁻¹' Ω) (u := fun n ↦ u n ∘ e) (v := v ∘ e)
    (hW.preimage (hg (n := 0)).continuous) (hJ.comp hg.contDiffOn (mapsTo_preimage g W))
    ((hX.comp hg.contDiffOn (mapsTo_preimage g W)).clm_comp contDiffOn_const)
    (hΩ.preimage e.continuous) (fun y hy ↦ hvW (e y) hy)
    (fun n ↦ (hu n).comp e.contDiff.contDiffOn (mapsTo_preimage e Ω))
    (fun n y hy w ↦ hJsq n (e y) hy w)
    (fun n y hy ↦ fderiv_comp_equivRealProdCLM_I_sub_iff_fderiv_stdComplexLineImag_sub.2
      (hfl n (e y) hy)) hbd' (fun y hy ↦ hlim (e y) hy)
  -- Back to the original coordinates.
  have hmaps : MapsTo e.symm Ω (e ⁻¹' Ω) := fun z hz ↦ by simpa using hz
  have hfd (w : ℝ × ℝ → V) (z : ℝ × ℝ) :
      fderiv ℝ w z = fderiv ℝ (w ∘ e) (e.symm z) ∘L (e.symm : ℝ × ℝ →L[ℝ] ℂ) := by
    rw [e.comp_right_fderiv, e.apply_symm_apply, ContinuousLinearMap.comp_assoc]
    simp
  refine ⟨?_, ?_, fun z hz ↦ ?_⟩
  · have h := hv'.comp e.symm.contDiff.contDiffOn hmaps
    exact h.congr fun z _ ↦ by simp
  · have h := ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℂ V).flip
      (e.symm : ℝ × ℝ →L[ℝ] ℂ)).uniformContinuous.comp_tendstoLocallyUniformlyOn
        (hconv'.comp e.symm hmaps e.symm.continuous.continuousOn)
    convert h using 1 <;> funext <;> exact hfd _ _
  · have h := (fderiv_comp_equivRealProdCLM_I_sub_iff_fderiv_stdComplexLineImag_sub
      (u := v) (y := e.symm z)).1 (heq' (e.symm z) (hmaps hz))
    rwa [show equivRealProdCLM (e.symm z) = z from e.apply_symm_apply z] at h

/-- *The derivatives of solutions of the coordinate Floer equation converge over converging
parameters.* Let {lean}`J` and {lean}`X` depend on a parameter {lean}`p` of a finite-dimensional
normed space {lean}`P` as well as on the domain point $`z \in \mathbb{R} \times \mathbb{R}` and the
target point $`x \in V`, jointly $`C^1` on an open set
$`W \subseteq (P \times (\mathbb{R} \times \mathbb{R})) \times V`, and let
$`\Omega \subseteq \mathbb{R} \times \mathbb{R}` be open. Let $`u_n` be smooth solutions of
$`\partial_t u - X((p_n, z), u)(0, 1) = J((p_n, z), u)(\partial_s u - X((p_n, z), u)(1, 0))` on
{lean}`Ω`, along which $`J^2 = -1`, whose derivatives are bounded on each compact subset of
{lean}`Ω` uniformly in $`n`. If $`p_n \to p_0` and $`u_n \to v` pointwise on {lean}`Ω`, with
$`((p_0, z), v z) \in W` for $`z \in \Omega`, then {lean}`v` is $`C^1` on {lean}`Ω`, $`du_n \to dv`
locally uniformly on {lean}`Ω`, and {lean}`v` solves the equation for {lean}`p₀` on {lean}`Ω`. This
applies for instance to rescaled solutions, whose data $`J(c_n + \varepsilon_n z, x)` and
$`\varepsilon_n X(c_n + \varepsilon_n z, x)` depend on the parameter $`(c_n, \varepsilon_n)`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub_parametric {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {J : (P × (ℝ × ℝ)) × V → V →L[ℝ] V} {X : (P × (ℝ × ℝ)) × V → ℝ × ℝ →L[ℝ] V}
    {W : Set ((P × (ℝ × ℝ)) × V)} {Ω : Set (ℝ × ℝ)} (hW : IsOpen W) (hJ : ContDiffOn ℝ 1 J W)
    (hX : ContDiffOn ℝ 1 X W) (hΩ : IsOpen Ω) {p : ℕ → P} {p₀ : P} {u : ℕ → ℝ × ℝ → V}
    {v : ℝ × ℝ → V} (hp : Tendsto p atTop (𝓝 p₀)) (hvW : ∀ z ∈ Ω, ((p₀, z), v z) ∈ W)
    (hu : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (u n) Ω)
    (hJsq : ∀ n, ∀ z ∈ Ω, ∀ w, J ((p n, z), u n z) (J ((p n, z), u n z) w) = -w)
    (hfl : ∀ n, ∀ z ∈ Ω, fderiv ℝ (u n) z stdComplexLineImag -
        X ((p n, z), u n z) stdComplexLineImag =
      J ((p n, z), u n z) (fderiv ℝ (u n) z stdComplexLineReal -
        X ((p n, z), u n z) stdComplexLineReal))
    (hbd : ∀ C, IsCompact C → C ⊆ Ω → ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M)
    (hlim : ∀ z ∈ Ω, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop Ω ∧
      ∀ z ∈ Ω, fderiv ℝ v z stdComplexLineImag - X ((p₀, z), v z) stdComplexLineImag =
        J ((p₀, z), v z)
          (fderiv ℝ v z stdComplexLineReal - X ((p₀, z), v z) stdComplexLineReal) := by
  -- Apply the theorem for a single datum to the solutions `z ↦ ((pₙ, 0), uₙ z)` of the data
  -- adjoining the parameter, whose derivatives are those of `uₙ` in the second factor.
  set L := ContinuousLinearMap.inr ℝ (P × P) V
  set S := ContinuousLinearMap.snd ℝ (P × P) V
  have hSL : S ∘L L = ContinuousLinearMap.id ℝ V := by
    ext x
    simp [S, L]
  have hdL (a : P × P) (f : ℝ × ℝ → V) (z : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ (a, f w)) z = L ∘L fderiv ℝ f z :=
    fderiv_const_prodMk a f z
  obtain ⟨hGc, hconv, hsol⟩ := tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub
    (J := augmentedJ J) (X := augmentedX X) (hW.preimage augmentedPoint.continuous)
    (contDiffOn_augmentedJ hJ) (contDiffOn_augmentedX hX) hΩ
    (u := fun n w ↦ ((p n, 0), u n w)) (v := fun w ↦ ((p₀, 0), v w))
    (fun z hz ↦ by simpa using hvW z hz) (fun n ↦ contDiffOn_const.prodMk (hu n))
    (fun n z hz w ↦ by ext <;> simp [hJsq n z hz])
    (fun n z hz ↦ by ext <;> simp [hdL, L, hfl n z hz])
    (fun C hC hCΩ ↦ by
      obtain ⟨M, hM⟩ := hbd C hC hCΩ
      exact ⟨‖L‖ * M, fun n z hz ↦ by
        rw [hdL]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hM n z hz) (norm_nonneg _))⟩)
    (fun z hz ↦ ((hp.prodMk_nhds tendsto_const_nhds).prodMk_nhds (hlim z hz)))
  refine ⟨?_, ?_, fun z hz ↦ ?_⟩
  · exact (S.contDiff.comp_contDiffOn hGc).congr fun z _ ↦ rfl
  · -- `duₙ = S ∘ d((pₙ, 0), uₙ)` and `dv = S ∘ d((p₀, 0), v)`.
    have h := (ContinuousLinearMap.compL ℝ (ℝ × ℝ) _ V
      S).uniformContinuous.comp_tendstoLocallyUniformlyOn hconv
    simp only [Function.comp_def, hdL, ContinuousLinearMap.compL_apply,
      ← ContinuousLinearMap.comp_assoc, hSL, ContinuousLinearMap.id_comp] at h
    exact h
  · have h := congrArg Prod.snd (hsol z hz)
    simpa [hdL, L] using h

end TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ks Kt : ℝ × ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}

/-- *The derivatives of Floer solutions converge.* Let $`K = K_s ds + K_t dt` be $`C^2` and
$`J(z, x)` be $`C^1` on an open set $`W \subseteq (\mathbb{R} \times \mathbb{R}) \times V`, and let
$`\Omega \subseteq \mathbb{R} \times \mathbb{R}` be open. Let $`u_n` be smooth solutions of the
Floer equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)` on {lean}`Ω`, whose derivatives are bounded on
each compact subset of {lean}`Ω` uniformly in $`n`, and which converge pointwise on {lean}`Ω` to a
map {lean}`v` whose graph over {lean}`Ω` lies in {lean}`W`. Then {lean}`v` is $`C^1` on {lean}`Ω`,
$`du_n \to dv` locally uniformly on {lean}`Ω`, and {lean}`v` solves the Floer equation on {lean}`Ω`.
-/
theorem tendstoLocallyUniformlyOn_fderiv_of_floer (ω : SymplecticForm V)
    {W : Set ((ℝ × ℝ) × V)} {Ω : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hKs : ContDiffOn ℝ 2 (uncurry Ks) W) (hKt : ContDiffOn ℝ 2 (uncurry Kt) W)
    (hJ : ContDiffOn ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hΩ : IsOpen Ω) {u : ℕ → ℝ × ℝ → V} {v : ℝ × ℝ → V} (hvW : ∀ z ∈ Ω, (z, v z) ∈ W)
    (hu : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (u n) Ω)
    (hfl : ∀ n, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hbd : ∀ C, IsCompact C → C ⊆ Ω → ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M)
    (hlim : ∀ z ∈ Ω, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop Ω ∧
      ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V) := by
  have hfl' (w : ℝ × ℝ → V) (z : ℝ × ℝ) :=
    ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub (Ks := Ks) (Kt := Kt)
      (J := J) (u := w) (z := z)
  obtain ⟨hv, hconv, heq⟩ := Floer.tendstoLocallyUniformlyOn_fderiv_of_stdComplexLineImag_sub
    (J := fun p ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (X := uncurry (ω.hamiltonianOneForm Ks Kt)) hW hJ
    (ω.contDiffOn_uncurry_hamiltonianOneForm hW hKs hKt) hΩ hvW hu
    (fun n z _ w ↦ AlmostComplexStructure.apply_apply _ w)
    (fun n z hz ↦ (hfl' (u n) z).1 (hfl n z hz)) hbd hlim
  exact ⟨hv, hconv, fun z hz ↦ (hfl' v z).2 (heq z hz)⟩

/-- *The energy of the bubbling points.* In the situation of
{forward}`TauCeti.SymplecticForm.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset`,
a further subsequence $`\varphi` attaches to every bubbling point $`z \in Z` a mass
$`m z \ge \delta`: for every small $`\varepsilon > 0` the Floer energy of $`u_{\varphi n}` over the
disc $`B_{\varepsilon}(z)` converges to $`m z` plus the energy of the limit $`v` over the punctured
disc, and the energy of $`v` over $`\Omega \setminus Z` together with the masses is at most $`E`, so
no energy is created in the limit. -/
theorem exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset
    (ω : SymplecticForm V) {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {K : Set V}
    (hW : IsOpen W) (hKs : ContDiffOn ℝ 3 (uncurry Ks) W)
    (hKt : ContDiffOn ℝ 3 (uncurry Kt) W)
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJt : ∀ z ∈ D, ∀ x ∈ K, ω.Tames (J z x)) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃E : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (u k) Ω) →
      (∀ k, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedFDeriv Ks Kt (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, MapsTo (u k) Ω K) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, ∫ z in Ω, ω.floerEnergyDensity Ks Kt (u k) z ≤ E) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        ContDiffOn ℝ 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
          (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0,
          Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
            (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ z in Ω \ ↑Z, ω.floerEnergyDensity Ks Kt v z) + ∑ z ∈ Z, m z ≤ E := by
  obtain ⟨δ, hδ, hconv⟩ :=
    ω.exists_pos_forall_tendstoLocallyUniformlyOn_subseq_off_finset hW hKs hKt hJ hD hK hDKW hJt
  refine ⟨δ, hδ, fun Ω u E hΩ hΩD hu hfl huK hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, hφ, hZΩ, -, hconc, hbd, -, hvK, hlim⟩ :=
    hconv hΩ hΩD (fun k ↦ (hu k).of_le (WithTop.coe_le_coe.2 le_top)) hfl huK hint hE
  set S := Ω \ (Z : Set (ℝ × ℝ))
  have hS : IsOpen S := hΩ.sdiff Z.finite_toSet.isClosed
  have hvW (z : ℝ × ℝ) (hz : z ∈ S) : (z, v z) ∈ W := hDKW ⟨hΩD hz.1, hvK hz⟩
  obtain ⟨hv, hdlim, hveq⟩ := ω.tendstoLocallyUniformlyOn_fderiv_of_floer hW
    (hKs.of_le (by norm_num)) (hKt.of_le (by norm_num)) (hJ.of_le (by norm_num)) hS hvW
    (fun n ↦ (hu (φ n)).mono sdiff_subset) (fun n z hz ↦ hfl (φ n) z hz.1) hbd
    (fun z hz ↦ hlim.tendsto_at hz)
  have hX := (ω.contDiffOn_uncurry_hamiltonianOneForm (n := 0) hW (hKs.of_le (by norm_num))
    (hKt.of_le (by norm_num))).continuousOn
  have hnn (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ Ω) : 0 ≤ ω.floerEnergyDensity Ks Kt (u (φ n)) z :=
    ω.floerEnergyDensity_nonneg (hJt z (hΩD hz) _ (huK (φ n) hz)) (hfl (φ n) z hz)
  -- The energy densities converge locally uniformly off the bubbling points.
  have hdens := ω.tendstoLocallyUniformlyOn_floerEnergyDensity hS hv.continuousOn
    (hv.continuousOn_fderiv_of_isOpen hS le_rfl)
    (fun z hz ↦ hX.continuousAt (hW.mem_nhds (hvW z hz))) hlim hdlim
  -- The energy of `v` over `S` is finite, and the bubbling points carry masses at least `δ`.
  obtain ⟨ψ, m, hψ, hint_v, hconcψ, hδm, hm, hmE⟩ :=
    exists_strictMono_tendsto_setIntegral_ball_and_setIntegral_add_sum_le_of_concentration hΩ hZΩ
      hnn (fun n ↦ hint (φ n)) (fun n ↦ hE (φ n)) hdens hconc
  exact ⟨φ ∘ ψ, Z, v, m, hφ.comp hψ, hZΩ, hconcψ, hv, hvK, hlim.comp_tendsto hψ.tendsto_atTop,
    hdlim.comp_tendsto hψ.tendsto_atTop, hveq, hint_v, hδm, hm, hmE⟩

/-- *Floer solutions of bounded energy converge in $`C^1` off finitely many bubbling points.* Let
$`K = K_s ds + K_t dt` be $`C^3` and $`J(z, x)` be $`C^2` on an open set
$`W \subseteq (\mathbb{R} \times \mathbb{R}) \times V` containing $`D \times K` for compact
$`D \subseteq \mathbb{R} \times \mathbb{R}` and $`K \subseteq V`, with $`J(z, x)` tamed by {lean}`ω`
on $`D \times K`. There is a threshold $`\delta > 0` with the following property. Let $`u_k` be
smooth solutions of the Floer equation $`(du - X_K)^{0,1} = 0` for $`J(z, u)` on an open set
$`\Omega \subseteq D`, with image in {lean}`K` and Floer energy
$`\int_\Omega \omega(\partial_s u_k - X_{K_s}, \partial_t u_k - X_{K_t}) \le E`. Then there are a
subsequence $`\varphi`, a finite set $`Z \subseteq \Omega` with $`\#Z \cdot \delta \le E`, and a map
$`v : \Omega \setminus Z \to K` such that along $`\varphi` every disc about a point of $`Z`
eventually carries Floer energy at least $`\delta`, $`u_{\varphi n} \to v` and
$`du_{\varphi n} \to dv` locally uniformly on $`\Omega \setminus Z`, $`v` is a $`C^1` solution of
the Floer equation on $`\Omega \setminus Z`, and the Floer energy of $`v` over $`\Omega \setminus Z`
is finite and at most $`E`. See also
{name}`SymplecticForm.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset`
for the energy masses at the bubbling points. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_subseq_off_finset
    (ω : SymplecticForm V) {W : Set ((ℝ × ℝ) × V)} {D : Set (ℝ × ℝ)} {K : Set V}
    (hW : IsOpen W) (hKs : ContDiffOn ℝ 3 (uncurry Ks) W)
    (hKt : ContDiffOn ℝ 3 (uncurry Kt) W)
    (hJ : ContDiffOn ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJt : ∀ z ∈ D, ∀ x ∈ K, ω.Tames (J z x)) :
    ∃ δ > 0, ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → V⦄ ⦃E : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (u k) Ω) →
      (∀ k, ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedFDeriv Ks Kt (u k) z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ k, MapsTo (u k) Ω K) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, ∫ z in Ω, ω.floerEnergyDensity Ks Kt (u k) z ≤ E) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → V), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z ε ∩ Ω, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        ContDiffOn ℝ 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop (Ω \ ↑Z) ∧
        (∀ z ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
          (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ ↑Z) ∧
        ∫ z in Ω \ ↑Z, ω.floerEnergyDensity Ks Kt v z ≤ E := by
  obtain ⟨δ, hδ, hconv⟩ :=
    ω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset hW hKs hKt
      hJ hD hK hDKW hJt
  refine ⟨δ, hδ, fun Ω u E hΩ hΩD hu hfl huK hint hE ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hvK, hlim, hdlim, hveq, hint_v, hm, -, hmE⟩ :=
    hconv hΩ hΩD hu hfl huK hint hE
  have hv0 : 0 ≤ ∫ z in Ω \ ↑Z, ω.floerEnergyDensity Ks Kt v z :=
    setIntegral_nonneg (hΩ.sdiff Z.finite_toSet.isClosed).measurableSet fun z hz ↦
      ω.floerEnergyDensity_nonneg (hJt z (hΩD hz.1) _ (hvK hz)) (hveq z hz)
  have hcard : Z.card * δ ≤ ∑ z ∈ Z, m z := by simpa using Z.card_nsmul_le_sum m δ hm
  have hδ0 : 0 ≤ Z.card * δ := by positivity
  exact ⟨φ, Z, v, hφ, hZΩ, by linarith, hconc, hv, hvK, hlim, hdlim, hveq, hint_v, by linarith⟩

end TauCeti.SymplecticForm
