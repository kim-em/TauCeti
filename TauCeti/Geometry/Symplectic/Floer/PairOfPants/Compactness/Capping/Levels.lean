/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Levels
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Defs
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Chains of levels along the ends of the capping family

The unit property of the pair-of-pants product is proved with the capping family: plumbing the
negative PSS plane with Hamiltonian $`H_1` into the input end at $`1` of the pair of pants
$`S = \mathbb{C} \setminus \{0, 1\}` with Hamiltonians $`H_0`, $`H_1`, $`H_{\infty}`, along a neck
of length $`L`, gives the datum $`K_L`, which is {name}`TauCeti.Floer.plumbedPerturbation` applied
to {name}`Pi.single` $`(\infty, H_1)`, $`H`, $`1` and $`L` on the capped plane
$`S_0 = \mathbb{C} \setminus \{0\}`, a cylinder with the input end at $`0` and the output end at
$`\infty`. Beyond the height $`2` of each of these two ends, $`K_L` is the cylindrical datum
$`H_q(t) dt` for every neck length $`L \ge 0`
({name}`TauCeti.Floer.plumbedPerturbation_eq_smul_endAngularForm_of_ne`): the neck lies in the end
at $`1`. When solutions of the family lose energy along one of these ends, Floer cylinders of $`H_0`
or of $`H_{\infty}` break off there; the first of them is found in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capping.Breaking`. This
file finds the whole chain of them, at both ends at once, with no bound on the neck lengths.

* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping)}`exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping`:
  along a subsequence, the readings of the solutions in the positive end chart $`\varphi'_q` of an
  end $`q \ne 1` ({name}`TauCeti.Floer.positiveEndChart`) converge to a chain of Floer cylinders of
  the end Hamiltonian $`H'_q(t) = \pm H_q(\pm t)` ({name}`TauCeti.Floer.positiveEndHamiltonian`),
  with sphere bubbles allowed: heights at which the energy concentrates, escaping along the end and
  drifting apart, with no energy concentrating far out along the end away from them; levels at these
  heights joined at one-periodic orbits, the last of which is the common end orbit of the solutions;
  and the chain starts at the end orbit of any limit of the solutions far out along the end.
* {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_capping)}`exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_capping`:
  one subsequence carries the chains along both ends, the input end at $`0` and the output end at
  $`\infty`, and so does every further subsequence, so that the chains survive the further
  extractions of Gromov–Floer compactness.

Only the ends of the solutions enter, and the part $`S = \mathbb{C} \setminus \{0, 1\}` of the
capped plane contains them, so the chain along one end is the chain of levels along an end of the
pair of pants
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_strictMono_levels_positiveEndChart)}`exists_pos_forall_exists_strictMono_levels_positiveEndChart`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`), applied to the restrictions of the
solutions to $`S`. The end structures of the capping family are given in the end chart $`\varphi_q`,
so in the positive end chart they are read with the time $`\pm t` of the end. A chain along one end
persists along every further subsequence, with its heights read along it, so the two ends are
extracted one after the other. The constants of each chain depend only on the data of its end, not
on the neck lengths, the solutions or the height beyond which the structures are cylindrical. The
bubbles at the bubbling points of the levels, the limit of the solutions on the capped plane and the
long-neck end $`L \to \infty` are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {Hb : Puncture → ℝ → M → ℝ}
  {e : M → F}

/-- *Solutions of the capping family converge to a chain of levels along an end.* Let {lean}`ω` be a
nondegenerate two-form on a closed manifold {lean}`M`, let {lean}`Hb` be period-one Hamiltonians,
and let $`K_L` be the datum obtained by plumbing the negative plane with Hamiltonian
$`\operatorname{Hb}(1)` into the input end at $`1` of the pair of pants with Hamiltonians
{lean}`Hb`, along a neck of length $`L`, on the capped plane $`S_0 = \mathbb{C} \setminus \{0\}`.
Let $`q \ne 1` be one of its two ends, with {lean}`Hb q` of class $`C^4` and every one-periodic
orbit of the end Hamiltonian $`H'_q(t) = \pm \operatorname{Hb}(q)(\pm t)` of the positive end chart
$`\varphi'_q` nondegenerate, and let $`J_q(t)` be end structures on the tangent spaces of {lean}`M`,
of period one, tamed by {lean}`ω` and $`C^3` in the charts of {lean}`M`. Let $`e : M \to F` be an
injective $`C^1` map with injective differential into a finite-dimensional normed space. Then there
are $`\delta > 0`, $`\mathcal{l} > 0` and $`\kappa > 0` with the following property.

Let $`u_k` be smooth maps on $`S_0` solving the Floer equation of $`K_{L_k}` there for structures
$`J_k`, with $`L_k \ge 0`, where beyond the height $`T_0` of the end {lean}`q` the structures $`J_k`
are the end structures $`J_q(t)` in the end chart $`\varphi_q`, with energy over $`S_0` at most
$`E_0 \ge 0`, and let every $`e(u_k(\varphi'_q(s, 0)))` converge to $`e(x_1(0))` as $`s \to \infty`,
for a one-periodic orbit $`x_1` of $`H'_q`. Write $`T_1 = \max T_0 2 + 1`. Then along a subsequence
$`\varphi` there are heights $`\sigma i n`, $`i < m`, such that:

* the heights drift apart, $`\sigma j n - \sigma i n \to \infty` for $`i < j`, and escape along the
  end, $`\sigma i n \to \infty`, all of them above $`T_1`;
* every window $`(\sigma i n, \sigma i n + \mathcal{l})` of $`u_{\varphi n} \circ \varphi'_q`
  carries energy at least $`\delta` for the datum $`H'_q(t) dt`, and for some $`D` every window
  $`(s, s + \mathcal{l})` with $`s \ge T_1 + D` and $`s` more than $`D` from every height carries
  energy less than $`\delta`;

and there are one-periodic orbits $`\gamma 0, \gamma 1, \ldots, \gamma m = x_1` of $`H'_q`, finite
sets $`Z(i)` of the strip $`\mathbb{R} \times [0, 1)` with $`\#(Z(i)) \cdot \kappa \le E_0`, and
levels $`v(i)` of period one in $`t` such that, writing $`G(i)` for the complement of the translates
$`Z(i) + (0, n)`:

* $`v(i)` is $`C^1` on $`G(i)` and solves there the Floer equation of $`H'_q(t) dt` and
  $`J_q(\pm t)`;
* the translated ends $`z \mapsto u_{\varphi n}(\varphi'_q(z + (\sigma i n, 0)))` converge to
  $`v(i)` on $`G(i)`, locally uniformly after applying {lean}`e`;
* the energy density of $`v(i)` is integrable over the strip, with energy at most $`E_0`;
* the loops $`t \mapsto v i (s, t)` converge to $`\gamma i` as $`s \to -\infty` and to
  $`\gamma (i + 1)` as $`s \to \infty`, pointwise in {lean}`M` and uniformly after applying
  {lean}`e`;
* the chain starts at the end orbit of the limit on $`S_0`: along every further subsequence $`\chi`,
  if $`e(u_{\varphi(\chi(n))}(\varphi'_q(s, 0)))` converges to $`e(v(\varphi'_q(s, 0)))` for all
  large $`s`, and $`e(v(\varphi'_q(s, 0)))` converges to $`e(x(0))` as $`s \to \infty` for a
  one-periodic orbit $`x` of $`H'_q`, then $`\gamma 0 = x`.

With no heights, $`\gamma 0 = x_1`. A level may be stationary, the energy concentrating at its
height having gone into bubbles at the points of $`Z(i)`. -/
theorem exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping
    (hω : ω.IsNondegenerate) {q : Puncture} (hq : q ≠ one) (hH : Periodic (Hb q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ > 0, ∃ ℓ > 0, ∃ κ > 0, ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ L k) →
      (∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq t x) →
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
      ∀ ⦃x₁ : ℝ → M⦄, x₁ ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1 →
      (∀ k, Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z) <
            ENNReal.ofReal δ) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                (Jq (q.endSign * y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1 →
            Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
            γ 0 = x := by
  -- The chain of levels along the end `q` of the pair of pants, for the end structures read in
  -- the positive end chart, `t ↦ J_q(±t)`.
  obtain ⟨δ, hδ, ℓ, hℓ, κ, hκ, hlevels⟩ :=
    hω.exists_pos_forall_exists_strictMono_levels_positiveEndChart (q := q)
      (Jq := fun t ↦ Jq (q.endSign * t)) hH hHs
      (fun α ↦ contDiffOn_almostComplexInChartAt_comp (f := (q.endSign * ·)) (hJq α)
        (contDiff_const.mul contDiff_id) fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
      (fun t x ↦ hJqt _ x) (periodic_comp_endSign_mul hJqp) he he_inj hde hnd
  refine ⟨δ, hδ, ℓ, hℓ, κ, hκ, fun T₀ L u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- The pair of pants `S` lies in the capped plane `S₀`, so the restrictions of the solutions to
  -- `S` are solutions there, with energy at most `E₀`.
  have hS : thricePuncturedSphereReal ⊆ {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 0} :=
    fun z hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).1
  -- Beyond the height `max T₀ 2` of the end `q ≠ 1`, the capping datum is `Hb q (t) dt` and the
  -- structures are `J_q(±t)` in the positive end chart.
  have h := hlevels (T₀ := max T₀ 2)
    (K := fun k ↦ plumbedPerturbation (Pi.single inf (Hb one)) Hb one (L k))
    (fun k w x hw ↦ plumbedPerturbation_eq_smul_endAngularForm_of_ne (by decide) (hL k) hq
      ((le_max_right T₀ 2).trans hw) x)
    (fun k s t x hs ↦ by
      rw [positiveEndChart_mk]
      exact hJe k s _ x ((le_max_left T₀ 2).trans hs))
    (fun k ↦ (hu k).mono hS) (fun k z hz ↦ hfl k z (hS hz)) hE0
    (fun k ↦ (lintegral_mono_set hS).trans (hE k)) hx₁ hux₁
  rwa [max_eq_left (le_max_right T₀ 2)] at h

/-- The chain of levels along the end {lean}`q` of the solutions {lean}`u` along the extraction
{lean}`φ`, with the constants {lean}`δ`, {lean}`ℓ`, {lean}`κ`, as in the conclusion of
{name}`exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping`. -/
private def IsEndChain (ω : SmoothTwoForm I M) (Hb : Puncture → ℝ → M → ℝ)
    (Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)) (e : M → F) (q : Puncture)
    (δ ℓ κ T₀ E₀ : ℝ) (u : ℕ → ℝ × ℝ → M) (x₁ : ℝ → M) (φ : ℕ → ℕ) : Prop :=
  ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
    (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
    (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
    (∀ i n, ENNReal.ofReal δ ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z)) ∧
    (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
      ∫⁻ z in Ioo s (s + ℓ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ n) ∘ positiveEndChart q) z) <
        ENNReal.ofReal δ) ∧
    ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
      γ (Fin.last m) = x₁ ∧
      (∀ j, γ j ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
      (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n ↦ e ∘ fun z ↦ u (φ n) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
          atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq (q.endSign * y.2) (v i y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
              (v i) y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
          (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i) y ≤ E₀ ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
        (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
        TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
        ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
        (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (χ n)) (positiveEndChart q (s, 0)))) atTop
          (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
        ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1 →
        Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) → γ 0 = x

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] in
/-- A chain of levels along an end persists along every further subsequence {lean}`ψ`, with the
heights $`\sigma(i, \psi(n))`. -/
private theorem IsEndChain.comp {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {q : Puncture} {δ ℓ κ T₀ E₀ : ℝ} {u : ℕ → ℝ × ℝ → M} {x₁ : ℝ → M} {φ : ℕ → ℕ}
    (h : IsEndChain ω Hb Jq e q δ ℓ κ T₀ E₀ u x₁ φ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsEndChain ω Hb Jq e q δ ℓ κ T₀ E₀ u x₁ (φ ∘ ψ) := by
  obtain ⟨m, σ, hσ, htop, hb, hheavy, ⟨D, hlight⟩, γ, Z, v, hγm, hγ, hlev, hbase⟩ := h
  refine ⟨m, fun i n ↦ σ i (ψ n), fun i j hij ↦ (hσ i j hij).comp hψ.tendsto_atTop,
    fun i ↦ (htop i).comp hψ.tendsto_atTop, fun i n ↦ hb i (ψ n), fun i n ↦ hheavy i (ψ n),
    ⟨D, fun n s hs hs' ↦ hlight (ψ n) s hs hs'⟩, γ, Z, v, hγm, hγ, fun i ↦ ?_,
    fun χ hχ g hg x hx hgx ↦ hbase (hψ.comp hχ) hg hx hgx⟩
  obtain ⟨hZ, hcard, hvC1, hvper, hconv, hrest⟩ := hlev i
  exact ⟨hZ, hcard, hvC1, hvper, hconv.comp_tendsto hψ.tendsto_atTop, hrest⟩

/-- *Solutions of the capping family converge to chains of levels along both ends at once.* Let
{lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`, let {lean}`Hb` be period-one
Hamiltonians, and let $`K_L` be the datum obtained by plumbing the negative plane with Hamiltonian
$`\operatorname{Hb}(1)` into the input end at $`1` of the pair of pants with Hamiltonians
{lean}`Hb`, along a neck of length $`L`, on the capped plane $`S_0 = \mathbb{C} \setminus \{0\}`.
Suppose that at each of its two ends $`q \ne 1`, the input end at $`0` and the output end at
$`\infty`, the Hamiltonian $`\operatorname{Hb}(q)` is $`C^4`, every one-periodic orbit of the end
Hamiltonian $`H'_q` of the positive end chart is nondegenerate, and the end structures $`J_q(t)` on
the tangent spaces of {lean}`M` are of period one, tamed by {lean}`ω` and $`C^3` in the charts of
{lean}`M`. Let $`e : M \to F` be an injective $`C^1` map with injective differential into a
finite-dimensional normed space. Then there are constants $`\delta q > 0`, $`\mathcal{l} q > 0` and
$`\kappa q > 0`, depending only on the data of the end $`q`, with the following property.

Let $`u_k` be smooth maps on $`S_0` solving the Floer equation of $`K_{L_k}` there for structures
$`J_k`, with $`L_k \ge 0`, where beyond the height $`T_0` of each end $`q \ne 1` the structures
$`J_k` are the end structures $`J_q(t)` in the end chart $`\varphi_q`, with energy over $`S_0` at
most $`E_0 \ge 0`, and let every $`e(u_k(\varphi'_q(s, 0)))` converge to $`e(x_1 q (0))` as
$`s \to \infty`, for a one-periodic orbit $`x_1 q` of $`H'_q`, at each end $`q \ne 1`. Then there is
a subsequence $`\varphi` such that along $`\varphi \circ \psi`, for every further subsequence
$`\psi`, the readings of the solutions in the positive end chart of each end $`q \ne 1` converge to
a chain of levels along that end, ending at $`x_1 q`, with the constants $`\delta q`,
$`\mathcal{l} q`, $`\kappa q` and every property listed in
{name}`exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping`. -/
theorem exists_pos_forall_exists_strictMono_forall_levels_positiveEndChart_capping
    (hω : ω.IsNondegenerate) (hH : ∀ q, q ≠ one → Periodic (Hb q) 1)
    (hHs : ∀ q, q ≠ one → ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (Hb q)))
    {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJq : ∀ q, q ≠ one → ∀ α,
      ContDiffOn ℝ 3 (almostComplexInChartAt I α (Jq q)) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ q, q ≠ one → ∀ t x, (hω.symplecticFormAt x).Tames (Jq q t x))
    (hJqp : ∀ q, q ≠ one → Periodic (Jq q) 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ q, q ≠ one → ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 0 1) (x 0)) :
    ∃ δ ℓ κ : Puncture → ℝ, (∀ q, 0 < δ q) ∧ (∀ q, 0 < ℓ q) ∧ (∀ q, 0 < κ q) ∧
      ∀ ⦃T₀ : ℝ⦄ ⦃L : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃E₀ : ℝ⦄,
      (∀ k, 0 ≤ L k) →
      (∀ q, q ≠ one → ∀ k s t x, T₀ ≤ s → J k (endChart q (q.endSign * s, t)) x = Jq q t x) →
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
      ∀ ⦃x₁ : Puncture → ℝ → M⦄, (∀ q, q ≠ one → x₁ q ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) →
      (∀ q, q ≠ one → ∀ k,
        Tendsto (fun s ↦ e (u k (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x₁ q 0)))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ q, q ≠ one →
        ∃ m : ℕ, ∃ σ : Fin m → ℕ → ℝ,
        (∀ i j, i < j → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
        (∀ i, Tendsto (σ i) atTop atTop) ∧ (∀ i n, max T₀ 2 + 1 < σ i n) ∧
        (∀ i n, ENNReal.ofReal (δ q) ≤ ∫⁻ z in Ioo (σ i n) (σ i n + ℓ q) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
            (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z)) ∧
        (∃ D : ℝ, ∀ n s, max T₀ 2 + 1 + D ≤ s → (∀ i, D < |s - σ i n|) →
          ∫⁻ z in Ioo s (s + ℓ q) ×ˢ Icc 0 1,
            ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (u (φ (ψ n)) ∘ positiveEndChart q) z) <
            ENNReal.ofReal (δ q)) ∧
        ∃ (γ : Fin (m + 1) → ℝ → M) (Z : Fin m → Finset (ℝ × ℝ)) (v : Fin m → ℝ × ℝ → M),
          γ (Fin.last m) = x₁ q ∧
          (∀ j, γ j ∈ periodicSolutions
            (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1) ∧
          (∀ i, (Z i : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ (Z i).card * κ q ≤ E₀ ∧
            ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (v i) {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ s t, v i (s, t + 1) = v i (s, t)) ∧
            TendstoLocallyUniformlyOn
              (fun n ↦ e ∘ fun z ↦ u (φ (ψ n)) (positiveEndChart q (z + (σ i n, 0)))) (e ∘ v i)
              atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i} ∧
            (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z i},
              IsComplexLinearMap (AlmostComplexStructure.product ℝ)
                (Jq q (q.endSign * y.2) (v i y))
                (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb q w.2)
                  (v i) y).toLinearMap) ∧
            IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i)) (univ ×ˢ Ico 0 1) ∧
            ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
              (fun w ↦ positiveEndHamiltonian Hb q w.2) (v i) y ≤ E₀ ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.castSucc) atBot ∧
            (∀ t, Tendsto (fun s ↦ v i (s, t)) atBot (𝓝 (γ i.castSucc t))) ∧
            TendstoUniformly (fun s t ↦ e (v i (s, t))) (e ∘ γ i.succ) atTop ∧
            ∀ t, Tendsto (fun s ↦ v i (s, t)) atTop (𝓝 (γ i.succ t))) ∧
          ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃v : ℝ × ℝ → M⦄,
            (∀ᶠ s in atTop, Tendsto (fun n ↦ e (u (φ (ψ (χ n))) (positiveEndChart q (s, 0)))) atTop
              (𝓝 (e (v (positiveEndChart q (s, 0)))))) →
            ∀ ⦃x : ℝ → M⦄, x ∈ periodicSolutions
              (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb q t)) 1 →
            Tendsto (fun s ↦ e (v (positiveEndChart q (s, 0)))) atTop (𝓝 (e (x 0))) →
            γ 0 = x := by
  -- The chains along the input end at `0` and along the output end at `∞`.
  have h0 : zero ≠ one := by decide
  have hinf : inf ≠ one := by decide
  obtain ⟨δ₀, hδ₀, ℓ₀, hℓ₀, κ₀, hκ₀, hlev₀⟩ :=
    exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping hω h0 (hH zero h0)
      (hHs zero h0) (hJq zero h0) (hJqt zero h0) (hJqp zero h0) he he_inj hde (hnd zero h0)
  obtain ⟨δ₁, hδ₁, ℓ₁, hℓ₁, κ₁, hκ₁, hlev₁⟩ :=
    exists_pos_forall_exists_strictMono_levels_positiveEndChart_capping hω hinf (hH inf hinf)
      (hHs inf hinf) (hJq inf hinf) (hJqt inf hinf) (hJqp inf hinf) he he_inj hde (hnd inf hinf)
  refine ⟨Puncture.rec δ₀ 1 δ₁, Puncture.rec ℓ₀ 1 ℓ₁, Puncture.rec κ₀ 1 κ₁,
    fun q ↦ by cases q <;> simp [hδ₀, hδ₁], fun q ↦ by cases q <;> simp [hℓ₀, hℓ₁],
    fun q ↦ by cases q <;> simp [hκ₀, hκ₁],
    fun T₀ L u J E₀ hL hJe hu hfl hE0 hE x₁ hx₁ hux₁ ↦ ?_⟩
  -- First the chain along the end at `0`, along `φ₀`.
  obtain ⟨φ₀, hφ₀, hc₀⟩ := hlev₀ hL (hJe zero h0) hu hfl hE0 hE (hx₁ zero h0) (hux₁ zero h0)
  -- Then the chain along the end at `∞` of the solutions along `φ₀`, along a further `φ₁`.
  obtain ⟨φ₁, hφ₁, hc₁⟩ := hlev₁ (L := fun n ↦ L (φ₀ n)) (u := fun n ↦ u (φ₀ n))
    (J := fun n ↦ J (φ₀ n)) (fun n ↦ hL _) (fun n ↦ hJe inf hinf (φ₀ n)) (fun n ↦ hu _)
    (fun n ↦ hfl _) hE0 (fun n ↦ hE _) (hx₁ inf hinf) (fun n ↦ hux₁ inf hinf _)
  -- Both conclusions are the chain property `IsEndChain`, unfolded; the chain along `0` persists
  -- along `φ₀ ∘ φ₁`, and both persist along every further subsequence.
  have hc₀' : IsEndChain ω Hb (Jq zero) e zero δ₀ ℓ₀ κ₀ T₀ E₀ u (x₁ zero) φ₀ := hc₀
  have hc₁' : IsEndChain ω Hb (Jq inf) e inf δ₁ ℓ₁ κ₁ T₀ E₀ (fun n ↦ u (φ₀ n)) (x₁ inf) φ₁ := hc₁
  refine ⟨φ₀ ∘ φ₁, hφ₀.comp hφ₁, fun ψ hψ q hq ↦ ?_⟩
  cases q
  · exact (hc₀'.comp hφ₁).comp hψ
  · exact absurd rfl hq
  · exact hc₁'.comp hψ

end TauCeti.SmoothTwoForm.IsNondegenerate
