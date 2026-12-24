/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Defs
import TauCeti.Geometry.Symplectic.Floer.Chart
import scripts.DocRoles

set_option doc.verso true

/-!
# Matching the levels along the ends of the capping family with its end orbits

The unit property of the pair-of-pants product is proved with the capping family: plumbing the
negative PSS plane with Hamiltonian $`H_1` into the input end at $`1` of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` with Hamiltonians $`H_0`, $`H_1`, $`H_{\infty}`, along a neck
of length $`L \ge 0`, gives the datum $`K_L` given by {name}`TauCeti.Floer.plumbedPerturbation`
applied to {name}`Pi.single` $`\infty` $`H_1`, $`H`, $`1` and $`L` on the capped plane
$`S_0 = \mathbb{C} \setminus \{0\}`, a cylinder with the input end at $`0` and the output end at
$`\infty`. Beyond the height $`2` of each of these two free ends $`q`, the datum is $`H_q(t) dt` for
every neck length ({name}`TauCeti.Floer.plumbedPerturbation_eq_smul_endAngularForm_of_ne`).

Let $`u_k` be solutions of the family with neck lengths $`L_k \ge 0`, for structures that are end
structures $`J_q(t)` beyond a common height $`T_0` of the end $`q`. Read in the positive end chart
$`\varphi'_q` ({name}`TauCeti.Floer.positiveEndChart`), along a subsequence Gromov–Floer compactness
gives a limit $`v` of the $`u_k` along the end, over a compact window of neck lengths or at the
long-neck end, and at heights $`R_k \to \infty` a level $`g`, the limit of the translated readings
$`u_k(\varphi'_q(s + R_k, t))`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Breaking")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_mem_periodicSolutions_off_translates_positiveEndChart_capping`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). This file proves, in the same
namespace, the matching conditions that join these levels at orbits, assuming that every
one-periodic orbit of the end Hamiltonian $`H'_q` ({name}`TauCeti.Floer.positiveEndHamiltonian`) is
nondegenerate:

* *The first level starts at the end orbit of the limit.* If no energy is lost along the neck
  between the limit and the level, over $`\varphi'_q((\rho, R_k - \rho) \times [0, 1])` for large
  $`\rho`, the level $`g` starts at the end orbit of $`v` as $`s \to -\infty`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_capping)}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_capping`),
  and conversely the limit $`v` ends at the start of $`g`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot_capping)}`tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot_capping`).
* *The last level ends at the end orbit of the solutions.* If every $`u_k` converges along the end
  to the same orbit $`x`, and no energy is lost beyond the level, then $`g` ends at $`x`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_capping)}`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_capping`).
* *Without breaking the limit keeps the end orbit.* If every $`u_k` converges along the end to the
  same orbit $`x`, and no energy is lost along the whole end, then $`v` converges to $`x` along the
  end
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart_capping)}`tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart_capping`).

The solutions are maps on $`S_0`, the neck lengths are unbounded, and the end structures are given
in the end chart $`\varphi_q`, so that the reading in $`\varphi'_q(s, t) = \varphi_q(\pm s, \pm t)`
carries the structures $`J_q(\pm t)`, as in the breaking theorems for the family. Restricted to
$`S \subseteq S_0`, the solutions are Floer solutions on the pair of pants whose data are
cylindrical beyond the height $`\max T_0 2` of the end $`q`, with the end structures $`J_q(\pm t)`
in $`\varphi'_q`; so these are the matching conditions at an end of the pair of pants of
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`. Convergence is
uniform in $`t \in [0, 1]` after applying an injective immersion $`e : M \to F` into a
finite-dimensional normed space, and the convergence of the solutions to $`v` and to $`g` is only
assumed pointwise at heights far enough out, as for the limits of Gromov–Floer compactness off their
bubbling points.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F} {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

omit [I.Boundaryless] [CompactSpace M] in
/-- Solutions of the capping family, restricted to the pair of pants $`S \subseteq S_0`, satisfy the
hypotheses of the matching conditions at the end $`q \ne 1` of the pair of pants: beyond the height
{lean}`max T₀ 2` the datum is $`H_q(t) dt` and the structures read in $`\varphi'_q` are the end
structures $`J_q(\pm t)`, which are $`C^2` in the charts of {lean}`M`, tamed by {lean}`ω` and of
period one. -/
private theorem cappingData (hω : ω.IsNondegenerate) (hq : q ≠ one)
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap) :
    (∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun t ↦ Jq (q.endSign * t))
        (univ ×ˢ (extChartAt I α).target)) ∧
      (∀ t x, (hω.symplecticFormAt x).Tames (Jq (q.endSign * t) x)) ∧
      Periodic (fun t ↦ Jq (q.endSign * t)) 1 ∧
      (∀ k w x, max T₀ 2 ≤ q.endSign * (q.endCoord w).re →
        plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k) w x =
          Hb q (q.endCoord w).im x • q.endAngularForm w) ∧
      (∀ k s t x, max T₀ 2 ≤ s → J k (positiveEndChart q (s, t)) x = Jq (q.endSign * t) x) ∧
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) thricePuncturedSphereReal) ∧
      ∀ k, ∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
              (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap :=
  ⟨fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := (q.endSign * ·)) (hJq α)
      (contDiff_const.mul contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩,
    fun t x ↦ hJqt _ x, periodic_comp_endSign_mul hJqp,
    fun k w x hw ↦ plumbedPerturbation_eq_smul_endAngularForm_of_ne (by decide) (hL k) hq
      ((le_max_right T₀ 2).trans hw) x,
    fun k s t x hs ↦ by
      rw [positiveEndChart_mk]
      exact hJe k s _ x ((le_max_left T₀ 2).trans hs),
    fun k ↦ (hu k).mono fun _ hz ↦ hz.1, fun k z hz ↦ hfl k z hz.1⟩

/-! ### The first level of a free end -/

/-- *The first level along a free end of the capping family starts at the end orbit of the limit.*
Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let {lean}`Hb` be
period-one Hamiltonians with {lean}`Hb q` of class $`C^3` for an end $`q \ne 1`, the input end at
$`0` or the output end at $`\infty`, with every one-periodic orbit of the end Hamiltonian $`H'_q` of
the positive end chart $`\varphi'_q` nondegenerate, and let $`J_q(t)` be structures on the tangent
spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the charts of {lean}`M`. Let
$`e : M \to F` be an injective $`C^1` map with injective differential into a finite-dimensional
normed space.

Let $`u_k` be $`C^3` solutions on the capped plane $`S_0 = \mathbb{C} \setminus \{0\}` of the Floer
equation of the capping data $`K_{L_k}`, $`L_k \ge 0`, for structures $`J_k` which are $`J_q(t)`
beyond the height {lean}`T₀` of the end {lean}`q` in the end chart $`\varphi_q`. Let
$`R_k \to \infty`, and suppose that no energy is lost along the necks between the heights $`\rho`
and $`R_k - \rho` of the end: for every $`\delta > 0` there is $`\rho` such that the energy of
$`u_k \circ \varphi'_q` for the datum $`H'_q(t) dt` over $`(\rho, R_k - \rho) \times [0, 1]` is
eventually less than $`\delta`. Let $`e(u_k(\varphi'_q(s, t))) \to e(v(\varphi'_q(s, t)))` for all
large $`s`, and $`e(u_k(\varphi'_q(s + R_k, t))) \to e(g(s, t))` for all $`s` close enough to
$`-\infty`, for $`t \in [0, 1]`. If the loops of {lean}`v` along the end converge uniformly to
$`e \circ x` as $`s \to \infty`, then the loops of the level {lean}`g` converge uniformly to
$`e \circ x` as $`s \to -\infty`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_capping
    (hω : ω.IsNondegenerate) (hq : q ≠ one)
    (hH : Periodic (Hb q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M} (hvx : TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  obtain ⟨hJq', hJqt', hJqp', hKH, hJe', hu', hfl'⟩ :=
    cappingData hω hq hJq hJqt hJqp hL hJe hu hfl
  exact tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq' hJqt' hJqp'
    he he_inj hde hnd hKH hJe' hu' hfl' hR hE hv hg hvx

/-- *The limit along a free end of the capping family ends at the start of the first level.* Under
the hypotheses of {name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_capping`,
if the loops of the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to -\infty`, then the
loops $`t \mapsto v(\varphi'_q(s, t))` of the limit along the end converge uniformly to $`e \circ x`
as $`s \to \infty`. -/
theorem tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot_capping
    (hω : ω.IsNondegenerate) (hq : q ≠ one)
    (hH : Periodic (Hb q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨hJq', hJqt', hJqp', hKH, hJe', hu', hfl'⟩ :=
    cappingData hω hq hJq hJqt hJqp hL hJe hu hfl
  exact tendstoUniformlyOn_positiveEndChart_of_tendstoUniformlyOn_atBot hω hH hHs hJq' hJqt' hJqp'
    he he_inj hde hnd hKH hJe' hu' hfl' hR hE hv hg hgx

/-! ### The end orbit of the solutions -/

/-- *The last level along a free end of the capping family ends at the end orbit of the solutions.*
Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_capping`, let $`u_k` be
$`C^3` solutions on $`S_0` of the Floer equations of the capping data $`K_{L_k}`, $`L_k \ge 0`, for
structures which are $`J_q(t)` beyond the height {lean}`T₀` of the end {lean}`q`, and whose loops
$`t \mapsto u_k(\varphi'_q(s, t))` along the end all converge uniformly to $`e \circ x` as
$`s \to \infty`. Let $`R_k \to \infty`, and suppose that no energy is lost beyond the heights
$`R_k`: for every $`\delta > 0` there is $`\rho` such that the energy of $`u_k \circ \varphi'_q`
over $`(R_k + \rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If
$`e(u_k(\varphi'_q(s + R_k, t))) \to e(g(s, t))` for all large $`s` and $`t \in [0, 1]`, then the
loops of the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_capping
    (hω : ω.IsNondegenerate) (hq : q ≠ one)
    (hH : Periodic (Hb q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s + R k, t)))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  obtain ⟨hJq', hJqt', hJqp', hKH, hJe', hu', hfl'⟩ :=
    cappingData hω hq hJq hJqt hJqp hL hJe hu hfl
  exact tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart hω hH hHs hJq'
    hJqt' hJqp' he he_inj hde hnd hKH hJe' hu' hfl' hux hR hE hg

/-- *Without breaking along a free end, the limit of the capping family keeps the end orbit.* Under
the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_capping`, let $`u_k` be
$`C^3` solutions on $`S_0` of the Floer equations of the capping data $`K_{L_k}`, $`L_k \ge 0`, for
structures which are $`J_q(t)` beyond the height {lean}`T₀` of the end {lean}`q`, and whose loops
$`t \mapsto u_k(\varphi'_q(s, t))` along the end all converge uniformly to $`e \circ x` as
$`s \to \infty`. Suppose that no energy is lost along the end: for every $`\delta > 0` there is
$`\rho` such that the energy of $`u_k \circ \varphi'_q` over $`(\rho, \infty) \times [0, 1]` is
eventually less than $`\delta`. If $`e(u_k(\varphi'_q(s, t))) \to e(v(\varphi'_q(s, t)))` for all
large $`s` and $`t \in [0, 1]`, then the loops $`t \mapsto v(\varphi'_q(s, t))` of the limit along
the end converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart_capping
    (hω : ω.IsNondegenerate) (hq : q ≠ one)
    (hH : Periodic (Hb q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z | equivRealProdCLM.symm z ≠ 0})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 0 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k)
            (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn (fun s t ↦ e (u k (positiveEndChart q (s, t))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
        (u k ∘ positiveEndChart q) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart q (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart q (s, t)))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart q (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  obtain ⟨hJq', hJqt', hJqp', hKH, hJe', hu', hfl'⟩ :=
    cappingData hω hq hJq hJqt hJqp hL hJe hu hfl
  exact tendstoUniformlyOn_positiveEndChart_of_forall_tendstoUniformlyOn_positiveEndChart hω hH
    hHs hJq' hJqt' hJqp' he he_inj hde hnd hKH hJe' hu' hfl' hux hE hv

end TauCeti.SmoothTwoForm.IsNondegenerate
