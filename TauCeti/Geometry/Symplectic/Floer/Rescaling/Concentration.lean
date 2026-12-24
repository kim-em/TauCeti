/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Bubbling
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Limit
import TauCeti.Topology.MetricSpace.SeparatedBalls
import scripts.DocRoles

set_option doc.verso true

/-!
# Bubbles at the points where the energy of Floer solutions concentrates

Gromov–Floer compactness for Floer solutions $`u_n` in a manifold $`M`, with bounded energy, gives a
subsequence converging off a finite set $`Z` of bubbling points, at each of which energy at least a
fixed $`\delta > 0` concentrates; along a further subsequence each $`z \in Z` carries a mass
$`m z \ge \delta`, the energy lost there in the limit (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo)}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo`).
Separately, where the energy densities of a sequence of solutions blow up along points converging to
$`z_0`, rescaling produces a bubble at $`z_0`: a smooth, nonconstant plane, holomorphic for the
structure $`J(z_0, \cdot)` frozen at $`z_0`, whose area is at least a quantum $`\kappa > 0` and at
most the energy concentrating at $`z_0`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂)}`IsNondegenerate.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂`).
This file joins the two: every bubbling point carries a bubble, whose area is at most the mass lost
there.

* *A bubble at every energy concentration point* (in the namespace
  {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration)}`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration`).
  Energy concentration at $`z_0` forces the energy densities to blow up along a subsequence at
  points converging to $`z_0`, with no equation involved
  ({name}`TauCeti.exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball`), and
  the rescaling theorem applies there. The quantum $`\kappa z_0` is chosen before the sequence and
  the open set on which it is defined, from energy quantization for the frozen structure
  $`J(z_0, \cdot)` on the compact set $`K` containing the solutions
  ({name}`TauCeti.SmoothTwoForm.Tames.exists_pos_forall_ofReal_le_lintegral_eval₂_of_ne`).
* *Families of data* (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric)}`exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric`).
  The same holds for data $`K_p`, $`J_p` depending on a parameter $`p`, along solutions for
  parameters $`p_n \to p_0`: the bubble is holomorphic for the structure $`J_{p_0}(z_0, \cdot)`
  frozen at the limit parameter and the bubbling point, through the rescaling theorem over
  converging parameters
  ({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_parametric)}`IsNondegenerate.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_parametric`).
  When every frozen structure $`J_p(z, \cdot)` with $`(p, z) \in W` is a smooth almost complex
  structure, the quanta $`\kappa (p_0, z_0)` can be chosen before the point, the open set and the
  sequence
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric)}`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric`);
  the statement for fixed data is its case of a one-point parameter space.
* *A bubble at a mass point, of area at most the mass* (in the namespace
  {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto)}`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto`).
  If moreover the energies of the discs $`B_r(z_0)` converge to a mass $`m` plus the energy of a map
  $`v` on the punctured disc, the area of the bubble is at most $`m`: the energy of $`v` on the
  punctured discs tends to zero with $`r`
  ({name}`TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`). This bounds the bubble by
  the mass whatever subsequence produced the mass, so that several pieces of a degenerating domain
  can carry bubbles along one common subsequence.
* *Quanta and bubbles on closed discs of an open domain* (in the namespace
  {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_closedBall_subset_forall_exists_rescale_of_concentration)}`exists_forall_closedBall_subset_forall_exists_rescale_of_concentration`).
  In a closed manifold, with the structures uniformly tame and the Hamiltonian vector fields bounded
  only over compact subsets of an open domain $`U`, every $`z \in U` is the centre of a closed disc
  in $`U` on which the bubble at an energy concentration point applies, giving a quantum $`\kappa z`
  and bubbles for energy concentrating at $`z`.
* *Quanta and bubbles near a point of an open set of data* (in the namespace
  {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric)}`exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric`).
  In a closed manifold, with the structures uniformly tame and the Hamiltonian vector fields bounded
  only over compact subsets of an open set $`W` of pairs $`(p, z)`, every $`(p_0, z_0) \in W` has a
  compact neighbourhood
  $`\operatorname{closedBall}(p_0, r) \times \operatorname{closedBall}(z_0, r)` in $`W` on which the
  result for families applies, giving a quantum $`\kappa` and bubbles for energy concentrating at
  $`z_0` along solutions on $`B_r(z_0)` with parameters converging to $`p_0`. This serves domains,
  such as the pair of pants, that are open but not compact; data that do not depend on a parameter
  are the constant family. When the energies of small discs about $`z_0` converge to a mass $`m`
  plus the energy of a limit on the punctured disc, as in the compactness theorems with masses for
  families, the area of the bubble is at most $`m`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_tendsto_parametric)}`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_tendsto_parametric`).
* *Bubbles at the bubbling points of a family on an open domain* (in the namespace
  {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration_parametric)}`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration_parametric`).
  For data on an open set $`W \supseteq C \times \Omega`, with $`\Omega` an open domain, there are
  quanta $`\kappa(p, z) > 0` on $`C \times \Omega` such that the conclusions of an energy theorem at
  a bubbling point $`z \in \Omega` (energy at least $`\delta` concentrating at $`z` along solutions
  on $`\Omega` with parameters $`p_n \to p_0 \in C`, and a mass $`m` lost at $`z`) give a bubble at
  $`z`, holomorphic for $`J_{p_0}(z, \cdot)`, of area at least $`\kappa(p_0, z)` and at most $`m`.
  Unlike the previous result, the frozen structures need to be smooth only over $`C \times \Omega`
  and $`W` need not lie over $`\Omega`. The families of Floer pairs of pants and their capped
  versions reduce their bubbles to this.
* *Compactness with bubbles* (in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_mapsTo)}`exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_mapsTo`).
  In the compactness theorem with masses, every bubbling point $`z \in Z` carries a bubble, along a
  further subsequence, of area at least $`\kappa z` and at most $`m(z)`, by the bubble at a mass
  point.

The bubbles are planes. When $`M` is closed and the frozen structure is tamed by $`\omega` at every
point of $`M` and uniformly tame with respect to an injective differentiable $`e : M \to F`, the
bubbles extend to spheres of $`M` by the removal of their singularity at infinity (in the namespace
{name}`TauCeti.SmoothTwoForm`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiffOn_update_comp_inv`,
in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Compactness.Infinity`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 4.6
  (bubbling off at the points where energy concentrates) and Section 8.1 (bubbles of inhomogeneous
  equations for the frozen structure).
-/

public section

open Filter Function Metric MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ω : SmoothTwoForm I M} {Ks Kt : ℝ × ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {e : M → F}
  {U D : Set (ℝ × ℝ)} {K : Set M}

namespace IsNondegenerate

/-- The quanta of the frozen structures: for every index $`i \in S` at which {lean}`Jf` $`i` is a
smooth almost complex structure tamed by {lean}`ω`, energy quantization bounds the area of
nonconstant {lean}`Jf` $`i`-holomorphic planes with values in the compact set {lean}`K` below by
$`\kappa i > 0`. -/
private theorem exists_forall_pos_forall_ofReal_le_lintegral_eval₂_of_ne {ι : Type*}
    (hω : ω.IsNondegenerate) (hK : IsCompact K) {S : Set ι}
    {Jf : ι → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJt : ∀ i ∈ S, ∀ x, (hω.symplecticFormAt x).Tames (Jf i x))
    (hJ₀ : ∀ i ∈ S, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jf i x v = J₀ x v) :
    ∃ κ : ι → ℝ, (∀ i, 0 < κ i) ∧ ∀ i ∈ S, ∀ ⦃v : ℝ × ℝ → M⦄,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v → (∀ w, v w ∈ K) →
      (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
        Jf i (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) → (∃ w w', v w ≠ v w') →
      ENNReal.ofReal (κ i) ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) := by
  have hquant (i : ι) : ∃ κ > 0, i ∈ S → ∀ ⦃v : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v →
      (∀ w, v w ∈ K) → (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
        Jf i (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) → (∃ w w', v w ≠ v w') →
      ENNReal.ofReal κ ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) := by
    by_cases hi : i ∈ S
    · obtain ⟨J₀, hJ₀i⟩ := hJ₀ i hi
      have hJ₀t : ω.Tames J₀ := hω.tames_iff.2 fun x v hv ↦ by
        simpa [hJ₀i] using hJt i hi x v hv
      obtain ⟨κ, hκ, h⟩ := hJ₀t.exists_pos_forall_ofReal_le_lintegral_eval₂_of_ne hK
      exact ⟨κ, hκ, fun _ v hv hvK hhol ↦ h hv hvK fun w ↦ (hhol w).trans (hJ₀i _ _)⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hi⟩
  choose κ hκ hκq using hquant
  exact ⟨κ, hκ, fun i hi ↦ hκq i hi⟩

/-- *A bubble at every energy concentration point of a family of Floer solutions.* Let the
perturbations $`K_p` and the structures $`J_p(z, x)` depend on a parameter $`p` of a
finite-dimensional space {lean}`P`. Read in the charts at the points of a compact set
$`K \subseteq M`, let the structures and the Hamiltonian vector fields of $`K_{s,p}` and $`K_{t,p}`
be $`C^1` in $`((p, z), x)` on the product of $`W` with the target of the extended chart of $`I` at
$`x` for a set {lean}`W` of parameters and domain points, with each frozen structure
$`J_p(z, \cdot)`, $`(p, z) \in W`, a smooth almost complex structure tamed by {lean}`ω`. Let
$`e : M \to F` be differentiable at the points of {lean}`K` and injective on {lean}`K`, with the
structures uniformly tame with respect to {lean}`e`,
$`c \, \| d e \, v \|^2 \le \omega(v, J_p(z, x) v)` with $`c > 0`, and the pushforwards
$`d e (X_{K_{s,p}})`, $`d e (X_{K_{t,p}})` at most {lean}`B`, for $`(p, z) \in W` and $`x \in K`.
There are quanta $`\kappa (p, z) > 0` with the following property. Let $`u_n` be smooth solutions of
the Floer equation for the data $`K_{p_n}`, $`J_{p_n}` on an open set $`\Omega` of the domain, with
values in {lean}`K` and continuous energy densities, for parameters $`p_n \to p_0` with $`(p_n, z)`
in the interior of {lean}`W` for $`z \in \Omega`, and suppose that energy at least $`\delta > 0`
concentrates at a point $`z_0 \in \Omega` with $`(p_0, z_0)` in the interior of {lean}`W`: every
disc about $`z_0` eventually carries energy at least $`\delta`. Then there are a subsequence
$`\varphi`, centres $`c_n \to z_0`, scales $`\varepsilon_n > 0` with $`\varepsilon_n \to 0`, and a
smooth plane $`v : \mathbb{R} \times \mathbb{R} \to K`, holomorphic for the structure
$`J_{p_0}(z_0, \cdot)` frozen at the limit parameter and the concentration point, such that the
rescaled maps $`w \mapsto u_{\varphi n}(c_n + \varepsilon_n w)` converge to $`v` locally uniformly
through {lean}`e`, and the area $`\int \omega(\partial_s v, \partial_t v)` of $`v` is at least
$`\kappa (p_0, z_0)` and, for every $`r > 0`, at most the lower limit of the Floer energies of the
$`u_{\varphi n}` for the data $`K_{p_{\varphi n}}` over the disc of radius $`r` about $`z_0`. -/
theorem
    exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate) (hK : IsCompact K)
    (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e K)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))}
    (hJ : ∀ x ∈ K, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ K, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ q ∈ W, ∀ x ∈ K, ∀ v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hBs : ∀ q ∈ W, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B)
    (hBt : ∀ q ∈ W, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    (hJ₀ : ∀ q ∈ W, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v) :
    ∃ κ : P × (ℝ × ℝ) → ℝ, (∀ q, 0 < κ q) ∧
      ∀ ⦃p₀ : P⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄,
      (p₀, z₀) ∈ interior W → IsOpen Ω → z₀ ∈ Ω → Tendsto p atTop (𝓝 p₀) →
      (∀ n, ∀ y ∈ Ω, (p n, y) ∈ interior W) → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) → (∀ n, MapsTo (u n) Ω K) →
      (∀ n, ContinuousOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
        (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z₀ r ∩ Ω, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (v : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n w ↦ e (u (φ n) (c' n + ε n • w))) (e ∘ v) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v ∧ (∀ w, v w ∈ K) ∧
        (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
          J p₀ z₀ (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) ∧
        ENNReal.ofReal (κ (p₀, z₀)) ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ∧
        ∀ r > 0, ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ r,
            ENNReal.ofReal (ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y))
            atTop := by
  obtain ⟨κ, hκ, hκq⟩ := exists_forall_pos_forall_ofReal_le_lintegral_eval₂_of_ne hω hK
    (S := W) (Jf := fun q ↦ J q.1 q.2) hJt hJ₀
  refine ⟨κ, hκ, fun p₀ z₀ Ω p u δ hpz₀ hΩ hz₀ hp hpW hδ hu huK hρ hsol hconc ↦ ?_⟩
  -- Energy concentration forces the energy densities to blow up at points converging to `z₀`;
  -- the Haar instance on `ℝ × ℝ` makes `z₀` a null point.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨φ₁, hφ₁, y, -, hy, hblow⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball
      (g := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
      (e := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) hδ (measure_singleton z₀)
      ⟨1, one_pos, measure_ball_lt_top.ne⟩ (fun A ↦ ⟨A, fun _ _ _ h ↦ h⟩) hconc
  -- Rescaling there gives the bubble, on the open set `interior W` of parameters and points.
  obtain ⟨J₀, hJ₀z⟩ := hJ₀ _ (interior_subset hpz₀)
  have hWi (x : M) : interior W ×ˢ (extChartAt I x).target ⊆ W ×ˢ (extChartAt I x).target :=
    prod_mono interior_subset subset_rfl
  obtain ⟨_, -, hbub⟩ := hω.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_parametric
    hK he he_inj isOpen_interior hΩ hz₀ hpz₀ (fun x hx ↦ (hJ x hx).mono (hWi x))
    (fun x hx ↦ (hXs x hx).mono (hWi x)) (fun x hx ↦ (hXt x hx).mono (hWi x))
    (fun q hq ↦ hJt q (interior_subset hq)) hc (fun q hq ↦ hJc q (interior_subset hq))
    (fun q hq ↦ hBs q (interior_subset hq)) (fun q hq ↦ hBt q (interior_subset hq)) hJ₀z
  obtain ⟨φ₂, c', ε, v, hφ₂, hε, hc', hε0, hconv, hv, hvK, hhol, hne, -, harea⟩ :=
    hbub (p := fun n ↦ p (φ₁ n)) (u := fun n ↦ u (φ₁ n)) (hp.comp hφ₁.tendsto_atTop)
      (fun n ↦ hpW _) (fun n ↦ hu _) (fun n ↦ huK _) (fun n ↦ hρ _) (fun n ↦ hsol _) hy hblow
  have hhol' (w : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
      J p₀ z₀ (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal) :=
    (hhol w).trans (hJ₀z _ _).symm
  exact ⟨φ₁ ∘ φ₂, c', ε, v, hφ₁.comp hφ₂, hε, hc', hε0, hconv, hv, hvK, hhol',
    hκq (p₀, z₀) (interior_subset hpz₀) (hv.of_le (by simp)) hvK hhol' hne, harea⟩

/-- *A bubble at every energy concentration point.* Let the structures $`J(z, x)` and the
Hamiltonian vector fields of $`K_s` and $`K_t`, read in the charts at the points of a compact set
$`K \subseteq M`, be $`C^1` on the product of $`U` with the target of the extended chart of $`I` at
$`x` for a set {lean}`U` of the domain, with each frozen structure $`J(z, \cdot)`, $`z \in U`, a
smooth almost complex structure tamed by {lean}`ω`. Let $`e : M \to F` be differentiable at the
points of {lean}`K` and injective on {lean}`K`, with the structures uniformly tame with respect to
{lean}`e`, $`c \, \| d e \, v \|^2 \le \omega(v, J(z, x) v)` with $`c > 0`, and the pushforwards
$`d e (X_{K_s})`, $`d e (X_{K_t})` at most {lean}`B`, on $`U \times K`. There are quanta
$`\kappa z > 0` with the following property. Let $`u_n` be smooth solutions of the Floer equation on
an open set $`\Omega \subseteq U`, with values in {lean}`K` and continuous energy densities, and
suppose that energy at least $`\delta > 0` concentrates at $`z_0 \in \Omega`: every disc about
$`z_0` eventually carries energy at least $`\delta`. Then there are a subsequence $`\varphi`,
centres $`c_n \to z_0`, scales $`\varepsilon_n > 0` with $`\varepsilon_n \to 0`, and a smooth plane
$`v : \mathbb{R} \times \mathbb{R} \to K`, holomorphic for $`J(z_0, \cdot)`, such that the rescaled
maps $`w \mapsto u_{\varphi n}(c_n + \varepsilon_n w)` converge to $`v` locally uniformly through
{lean}`e`, and the area $`\int \omega(\partial_s v, \partial_t v)` of $`v` is at least $`\kappa z_0`
and, for every $`r > 0`, at most the lower limit of the Floer energies of the $`u_{\varphi n}` over
the disc of radius $`r` about $`z_0`. This is the case of a one-point parameter space of
{name}`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric`.
-/
theorem exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration
    (hω : ω.IsNondegenerate) (hK : IsCompact K)
    (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e K)
    (hJ : ∀ x ∈ K,
      ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ K,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ U, ∀ x ∈ K, ∀ v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ U, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ U, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, IsOpen Ω → Ω ⊆ U →
      z₀ ∈ Ω → 0 < δ → (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, MapsTo (u n) Ω K) → (∀ n, ContinuousOn (ω.floerEnergyDensity Ks Kt (u n)) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ r ∩ Ω, ω.floerEnergyDensity Ks Kt (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (v : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n w ↦ e (u (φ n) (c' n + ε n • w))) (e ∘ v) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v ∧ (∀ w, v w ∈ K) ∧
        (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
          J z₀ (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z₀) ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ∧
        ∀ r > 0, ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ r,
            ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u (φ n)) y)) atTop := by
  -- The constant family over the one-point parameter space `Unit`, on `W = univ × U`.
  have hπ (x : M) : MapsTo (fun q : (Unit × (ℝ × ℝ)) × E ↦ (q.1.2, q.2))
      ((univ ×ˢ U) ×ˢ (extChartAt I x).target) (U ×ˢ (extChartAt I x).target) :=
    fun q hq ↦ ⟨hq.1.2, hq.2⟩
  obtain ⟨κ, hκ, h⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric
      (J := fun (_ : Unit) ↦ J) (Ks := fun _ ↦ Ks) (Kt := fun _ ↦ Kt) (W := univ ×ˢ U) hK he
      he_inj (fun x hx ↦ Floer.contDiffOn_almostComplexInChartAt_uncurry_const (hJ x hx) (hπ x))
      (fun x hx ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXs x hx) (hπ x))
      (fun x hx ↦ contDiffOn_hamiltonianVectorFieldInChartAt_uncurry_const (hXt x hx) (hπ x))
      (fun q hq ↦ hJt q.2 hq.2) hc (fun q hq ↦ hJc q.2 hq.2) (fun q hq ↦ hBs q.2 hq.2)
      (fun q hq ↦ hBt q.2 hq.2) (fun q hq ↦ hJ₀ q.2 hq.2)
  refine ⟨fun z ↦ κ ((), z), fun z ↦ hκ _, fun z₀ Ω u δ hΩ hΩU hz₀ hδ hu huK hρ hsol hconc ↦ ?_⟩
  have hint : (univ : Set Unit) ×ˢ Ω ⊆ interior (univ ×ˢ U) :=
    interior_maximal (prod_mono subset_rfl hΩU) (isOpen_univ.prod hΩ)
  exact h (p := fun _ ↦ ()) (hint ⟨mem_univ _, hz₀⟩) hΩ hz₀ tendsto_const_nhds
    (fun _ y hy ↦ hint ⟨mem_univ _, hy⟩) hδ hu huK hρ hsol hconc

/-- *A bubble at a mass point, of area at most the mass.* In the setting of
{name}`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration`, there
are quanta $`\kappa z > 0` with the following property. Let $`u_n` be smooth solutions of the Floer
equation on an open set $`\Omega \subseteq U`, with values in {lean}`K` and continuous energy
densities, and suppose that energy at least $`\delta > 0` concentrates at $`z_0 \in \Omega`. Suppose
moreover that $`z_0` carries a mass $`m`: for small $`\varepsilon > 0` the energies of the $`u_n`
over $`B_{\varepsilon}(z_0)` converge to $`m` plus the energy over the punctured disc of a map $`v`
whose energy density is integrable on some punctured disc about $`z_0`. Then $`z_0` carries a
bubble, along a subsequence: a smooth plane $`w : \mathbb{R} \times \mathbb{R} \to K`, holomorphic
for $`J(z_0, \cdot)`, which is the limit of the rescaled maps
$`y \mapsto u_{\varphi n}(c_n + \varepsilon_n y)` with $`c_n \to z_0` and $`\varepsilon_n \to 0`,
and whose area $`\int \omega(\partial_s w, \partial_t w)` lies between $`\kappa z_0` and the mass
$`m`. The upper bound is {name}`TauCeti.le_ofReal_of_tendsto_setIntegral_ball`. -/
theorem exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto
    (hω : ω.IsNondegenerate) (hK : IsCompact K)
    (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e K)
    (hJ : ∀ x ∈ K,
      ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ K,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ U, ∀ x ∈ K, ∀ v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ U, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ U, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v) :
    ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃z₀ : ℝ × ℝ⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃v : ℝ × ℝ → M⦄ ⦃δ m r : ℝ⦄,
      IsOpen Ω → Ω ⊆ U → z₀ ∈ Ω → 0 < δ → 0 < r →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) → (∀ n, MapsTo (u n) Ω K) →
      (∀ n, ContinuousOn (ω.floerEnergyDensity Ks Kt (u n)) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u n y))
        (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ ε ∩ Ω, ω.floerEnergyDensity Ks Kt (u n) y) →
      IntegrableOn (ω.floerEnergyDensity Ks Kt v) (ball z₀ r \ {z₀}) →
      (∀ᶠ ε in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z₀ ε, ω.floerEnergyDensity Ks Kt (u n) y)
        atTop (𝓝 (m + ∫ y in ball z₀ ε \ {z₀}, ω.floerEnergyDensity Ks Kt v y))) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧ (∀ y, w y ∈ K) ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z₀) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration hK he
      he_inj hJ hXs hXt hJt hc hJc hBs hBt hJ₀
  refine ⟨κ, hκ, fun z₀ Ω u v δ m r hΩ hΩU hz₀ hδ hr hu huK hcont hfl hconc hv hm ↦ ?_⟩
  obtain ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, hwK, hhol, hκw, hwle⟩ :=
    hbub hΩ hΩU hz₀ hδ hu huK hcont hfl hconc
  refine ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, hwK, hhol, hκw, ?_⟩
  -- On a disc whose closure lies in `Ω` the energy densities are continuous, hence integrable,
  -- and nonnegative; their energies along `φ` still converge to `m` plus the punctured energy of
  -- `v`, which bounds the area of the bubble.
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 hΩ z₀ hz₀
  have hcl : closedBall z₀ (ρ / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hρ)).trans hρΩ
  exact le_ofReal_of_tendsto_setIntegral_ball isOpen_ball (mem_ball_self (half_pos hρ)) hr hv
    (fun n ↦ (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      ((hcont (φ n)).mono hcl)).mono_set ball_subset_closedBall)
    (fun n y hy ↦ floerEnergyDensity_nonneg hω (hJt y (hΩU (hcl (ball_subset_closedBall hy))) _)
      (hfl (φ n) y (hcl (ball_subset_closedBall hy))))
    (hm.mono fun ε hε ↦ hε.comp hφ.tendsto_atTop) hwle

/-- *Quanta and bubbles on closed discs of an open domain, in a closed manifold.* Let {lean}`U` be
an open subset of the domain, and let the structures $`J(z, x)` and the Hamiltonian vector fields of
$`K_s` and $`K_t`, read in the chart at every point of the compact manifold {lean}`M`, be $`C^1` on
the sets {lean}`fun x : M ↦ U ×ˢ (extChartAt I x).target`, with each frozen structure
$`J(z, \cdot)`, $`z \in U`, a smooth almost complex structure tamed by {lean}`ω`. Let $`e : M \to F`
be an injective $`C^1` map for which the structures are uniformly tame and the pushforwards of the
Hamiltonian vector fields bounded over every compact subset of {lean}`U`. Then every point
$`z \in U` is the centre of a closed disc of
radius $`r(z) > 0` in {lean}`U`, and there is a quantum $`\kappa z > 0` such that energy at least
$`\delta > 0` concentrating at $`z` along smooth Floer solutions on the open disc of radius $`r(z)`
produces a bubble at $`z`: a smooth plane, holomorphic for the frozen structure $`J(z, \cdot)`,
whose area is at least $`\kappa z` and at most the lower limit of the energies of the discs about
$`z`. This is the bubble at an energy concentration point
({name}`exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration`),
applied on the compact disc about $`z`, where the structures are uniformly tame and the vector
fields bounded; it serves domains, such as the pair of pants, that are open but not compact. -/
theorem exists_forall_closedBall_subset_forall_exists_rescale_of_concentration [CompactSpace M]
    (hω : ω.IsNondegenerate) (hU : IsOpen U)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x,
      ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ z ∈ U, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ r κ : ℝ × ℝ → ℝ, ∀ z ∈ U, 0 < r z ∧ closedBall z (r z) ⊆ U ∧ 0 < κ z ∧
      ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z (r z))) →
      (∀ n, ∀ y ∈ ball z (r z), IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (u n y)) (ω.perturbedMFDeriv Ks Kt (u n) y).toLinearMap) →
      (∀ ρ > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ρ ∩ ball z (r z), ω.floerEnergyDensity Ks Kt (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∀ ρ > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z ρ,
            ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u (φ n)) y)) atTop := by
  have hr : ∀ z ∈ U, ∃ r > 0, closedBall z r ⊆ U := fun z hz ↦
    nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  choose! r hr0 hrU using hr
  -- On the compact disc about `z`, the structures are uniformly tame and the Hamiltonian vector
  -- fields bounded, so the bubble theorem at an energy concentration point applies there.
  have hbub (z : ℝ × ℝ) (hz : z ∈ U) :=
    have hc := hJc _ (isCompact_closedBall z (r z)) (hrU z hz)
    have hBz := hB _ (isCompact_closedBall z (r z)) (hrU z hz)
    have hsub (x : M) : closedBall z (r z) ×ˢ (extChartAt I x).target ⊆
        U ×ˢ (extChartAt I x).target :=
      prod_mono (hrU z hz) subset_rfl
    hω.exists_forall_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration
      (U := closedBall z (r z)) isCompact_univ (fun x _ ↦ he.mdifferentiable one_ne_zero x)
      he_inj.injOn (fun x _ ↦ (hJ x).mono (hsub x)) (fun x _ ↦ (hXs x).mono (hsub x))
      (fun x _ ↦ (hXt x).mono (hsub x)) (fun y hy ↦ hJt y (hrU z hz hy))
      hc.choose_spec.1 (fun y hy x _ v ↦ hc.choose_spec.2 y hy x v)
      (fun y hy x _ ↦ (hBz.choose_spec y hy x).1) (fun y hy x _ ↦ (hBz.choose_spec y hy x).2)
      (fun y hy ↦ hJ₀ y (hrU z hz hy))
  choose! κ hκ hκbub using hbub
  refine ⟨r, fun z ↦ κ z z, fun z hz ↦ ⟨hr0 z hz, hrU z hz, hκ z hz z,
    fun u δ hδ hu hfl hconc ↦ ?_⟩⟩
  have hballU : ball z (r z) ⊆ U := ball_subset_closedBall.trans (hrU z hz)
  obtain ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, -, hhol, hκw, hle⟩ :=
    hκbub z hz isOpen_ball ball_subset_closedBall (mem_ball_self (hr0 z hz)) hδ hu
      (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball
        ((hu n).of_le (by simp))
        (fun α ↦ (hXs α).continuousOn.mono (prod_mono hballU subset_rfl))
        (fun α ↦ (hXt α).continuousOn.mono (prod_mono hballU subset_rfl))) hfl hconc
  exact ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, hhol, hκw, hle⟩

/-- *A bubble at an energy concentration point of a family of Floer solutions.* Let the data $`K_p`,
$`J_p` depend on a parameter $`p` in a finite-dimensional space {lean}`P`, with the structures and
the Hamiltonian vector fields of $`K_{p,s}` and $`K_{p,t}`, read in the charts at the points of a
compact set $`K \subseteq M`, $`C^1` on the product of $`W` with the target of the extended chart of
$`I` at $`x` for an open set {lean}`W` of pairs $`(p, z)`, the structures tamed by {lean}`ω` on
{lean}`W`, uniformly tame with respect to {lean}`e` with constant $`c > 0` and the pushforwards
$`d e (X_{K_{p,s}})`, $`d e (X_{K_{p,t}})` at most {lean}`B` there. Let $`(p_0, z_0) \in W`, with
{lean}`z₀` in an open set {lean}`U` of the domain, and let the structure $`J_{p_0}(z_0, \cdot)`
frozen at $`(p_0, z_0)` be a smooth almost complex structure. There is a quantum $`\kappa > 0` with
the following property. Let $`u_n` be smooth solutions on {lean}`U` of the Floer equation for the
data at parameters $`p_n \to p_0` with $`\{p_n\} \times U \subseteq W`, with values in {lean}`K` and
continuous energy densities, and suppose that energy at least $`\delta > 0` concentrates at
{lean}`z₀`. Then there are a subsequence $`\varphi`, centres $`c_n \to z_0`, scales
$`\varepsilon_n > 0` with $`\varepsilon_n \to 0`, and a smooth plane
$`v : \mathbb{R} \times \mathbb{R} \to K`, holomorphic for $`J_{p_0}(z_0, \cdot)`, such that the
rescaled maps $`w \mapsto u_{\varphi n}(c_n + \varepsilon_n w)` converge to $`v` locally uniformly
through {lean}`e`, and the area $`\int \omega(\partial_s v, \partial_t v)` of $`v` is at least
$`\kappa` and, for every $`r > 0`, at most the lower limit of the Floer energies of the
$`u_{\varphi n}` over the disc of radius $`r` about {lean}`z₀`. -/
theorem exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate) (hK : IsCompact K)
    (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e K)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) (hU : IsOpen U)
    {p₀ : P} {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U) (hpz₀ : (p₀, z₀) ∈ W)
    (hJ : ∀ x ∈ K, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ K, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x)) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ q ∈ W, ∀ x ∈ K, ∀ v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hBs : ∀ q ∈ W, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B)
    (hBt : ∀ q ∈ W, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ∀ x v, J p₀ z₀ x v = J₀ x v) :
    ∃ κ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, Tendsto p atTop (𝓝 p₀) →
      (∀ n, ∀ y ∈ U, (p n, y) ∈ W) → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U) → (∀ n, MapsTo (u n) U K) →
      (∀ n, ContinuousOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) U) →
      (∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
        (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z₀ r ∩ U, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (v : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n w ↦ e (u (φ n) (c' n + ε n • w))) (e ∘ v) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v ∧ (∀ w, v w ∈ K) ∧
        (∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag =
          J p₀ z₀ (v w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)) ∧
        ENNReal.ofReal κ ≤ ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ∧
        ∀ r > 0, ∫⁻ w, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (v w)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ r,
            ENNReal.ofReal (ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y))
            atTop := by
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_parametric hK he he_inj hW hU
      hz₀ hpz₀ hJ hXs hXt hJt hc hJc hBs hBt hJ₀
  refine ⟨κ, hκ, fun p u δ hp hpW hδ hu huK hρ hsol hconc ↦ ?_⟩
  -- Energy concentration forces the energy densities to blow up at points converging to `z₀`;
  -- the Haar instance on `ℝ × ℝ` makes `z₀` a null point.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  obtain ⟨φ₁, hφ₁, y, -, hy, hblow⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball
      (g := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
      (e := fun n ↦ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) hδ (measure_singleton z₀)
      ⟨1, one_pos, measure_ball_lt_top.ne⟩ (fun A ↦ ⟨A, fun _ _ _ h ↦ h⟩) hconc
  -- Rescaling there gives the bubble.
  obtain ⟨φ₂, c', ε, v, hφ₂, hε, hc', hε0, hconv, hv, hvK, hhol, -, hκv, harea⟩ :=
    hbub (p := fun n ↦ p (φ₁ n)) (u := fun n ↦ u (φ₁ n)) (hp.comp hφ₁.tendsto_atTop)
      (fun n ↦ hpW _) (fun n ↦ hu _) (fun n ↦ huK _) (fun n ↦ hρ _) (fun n ↦ hsol _) hy hblow
  exact ⟨φ₁ ∘ φ₂, c', ε, v, hφ₁.comp hφ₂, hε, hc', hε0, hconv, hv, hvK,
    fun w ↦ (hhol w).trans (hJ₀ _ _).symm, hκv, harea⟩

/-- *Quanta and bubbles near a point of a family of Floer solutions in a closed manifold.* Let the
data $`K_p`, $`J_p` depend on a parameter $`p` in a finite-dimensional space {lean}`P`, with the
structures and the Hamiltonian vector fields, read in the chart at every point of the compact
manifold {lean}`M`, $`C^1` on the product of $`W` with the target of the extended chart of $`I` at
$`x` for an open set {lean}`W` of pairs $`(p, z)`, the structures tamed by {lean}`ω` on {lean}`W`,
and let $`e : M \to F` be an injective $`C^1` map for which the structures are uniformly tame and
the pushforwards of the Hamiltonian vector fields bounded over every compact subset of {lean}`W`.
Let $`(p_0, z_0) \in W` be a point at which the frozen structure $`J_{p_0}(z_0, \cdot)` is a smooth
almost complex structure. Then there are a radius $`r > 0` with
$`\operatorname{closedBall}(p_0, r) \times \operatorname{closedBall}(z_0, r) \subseteq W` and a
quantum $`\kappa > 0` such that energy at least $`\delta > 0` concentrating at {lean}`z₀` along
smooth Floer solutions $`u_n` on the disc $`B_r(z_0)`, for the data at parameters $`p_n \to p_0`,
produces a bubble at {lean}`z₀`: a smooth plane, holomorphic for $`J_{p_0}(z_0, \cdot)`, whose area
is at least $`\kappa` and at most the lower limit of the energies of the discs about {lean}`z₀`.
This is the bubble at an energy concentration point
({name}`exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric`),
applied on the compact neighbourhood
$`\operatorname{closedBall}(p_0, r) \times \operatorname{closedBall}(z_0, r)`, where the structures
are uniformly tame and the vector fields bounded, to the tail of the sequence whose parameters lie
in $`B_r(p_0)`; it serves domains, such as the pair of pants, that are open but not compact. -/
theorem exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric
    [CompactSpace M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate) {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {p₀ : P} {z₀ : ℝ × ℝ}
    (hpz₀ : (p₀, z₀) ∈ W) {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : ∀ x v, J p₀ z₀ x v = J₀ x v) :
    ∃ r > 0, closedBall p₀ r ×ˢ closedBall z₀ r ⊆ W ∧ ∃ κ > 0,
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ : ℝ⦄, Tendsto p atTop (𝓝 p₀) → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) (ball z₀ r)) →
      (∀ n, ∀ y ∈ ball z₀ r, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ ρ > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z₀ ρ ∩ ball z₀ r,
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      ∃ (φ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono φ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (φ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J p₀ z₀ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal κ ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∀ ρ > 0, ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤
          liminf (fun n ↦ ∫⁻ y in ball z₀ ρ,
            ENNReal.ofReal (ω.floerEnergyDensity (Ks (p (φ n))) (Kt (p (φ n))) (u (φ n)) y))
            atTop := by
  -- A compact neighbourhood `D = closedBall p₀ r ×ˢ closedBall z₀ r` of `(p₀, z₀)` in `W`, with
  -- the uniform constants there, and the open `W' = B_r(p₀) × B_r(z₀)` inside it.
  obtain ⟨r₀, hr₀, hr₀W⟩ := Metric.isOpen_iff.1 hW _ hpz₀
  have hr : 0 < r₀ / 2 := half_pos hr₀
  have hDW : closedBall p₀ (r₀ / 2) ×ˢ closedBall z₀ (r₀ / 2) ⊆ W := by
    rw [closedBall_prod_same]
    exact (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀W
  have hD : IsCompact (closedBall p₀ (r₀ / 2) ×ˢ closedBall z₀ (r₀ / 2)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨c, hc, hcD⟩ := hJc _ hD hDW
  obtain ⟨B, hBD⟩ := hB _ hD hDW
  have hW'D : ball p₀ (r₀ / 2) ×ˢ ball z₀ (r₀ / 2) ⊆
      closedBall p₀ (r₀ / 2) ×ˢ closedBall z₀ (r₀ / 2) :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  have hsub (x : M) : (ball p₀ (r₀ / 2) ×ˢ ball z₀ (r₀ / 2)) ×ˢ (extChartAt I x).target ⊆
      W ×ˢ (extChartAt I x).target :=
    prod_mono (hW'D.trans hDW) subset_rfl
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_pos_forall_exists_rescale_ofReal_le_lintegral_eval₂_of_concentration_parametric
      (K := univ) isCompact_univ (fun x _ ↦ he.mdifferentiable one_ne_zero x) he_inj.injOn
      (isOpen_ball.prod isOpen_ball) isOpen_ball (mem_ball_self hr)
      ⟨mem_ball_self hr, mem_ball_self hr⟩ (fun x _ ↦ (hJ x).mono (hsub x))
      (fun x _ ↦ (hXs x).mono (hsub x)) (fun x _ ↦ (hXt x).mono (hsub x))
      (fun q hq ↦ hJt q (hDW (hW'D hq))) hc (fun q hq x _ v ↦ hcD q (hW'D hq) x v)
      (fun q hq x _ ↦ (hBD q (hW'D hq) x).1) (fun q hq x _ ↦ (hBD q (hW'D hq) x).2) hJ₀
  refine ⟨r₀ / 2, hr, hDW, κ, hκ, fun p u δ hp hδ hu hfl hconc ↦ ?_⟩
  -- The parameters eventually lie in `B_r(p₀)`, so the bubble theorem applies to a tail.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually (ball_mem_nhds p₀ hr))
  have hpW (n : ℕ) : ∀ y ∈ ball z₀ (r₀ / 2), (p (n + N), y) ∈ W :=
    fun y hy ↦ hDW (hW'D ⟨hN _ (Nat.le_add_left _ _), hy⟩)
  obtain ⟨φ, c', ε, w, hφ, hε, hc', hε0, hconv, hw, -, hhol, hκw, harea⟩ :=
    hbub (p := fun n ↦ p (n + N)) (u := fun n ↦ u (n + N)) ((tendsto_add_atTop_iff_nat N).2 hp)
      (fun n y hy ↦ ⟨hN _ (Nat.le_add_left _ _), hy⟩) hδ (fun n ↦ hu _)
      (fun _ ↦ mapsTo_univ _ _)
      (fun n ↦ ω.continuousOn_floerEnergyDensity_of_continuousOn_inChartAt isOpen_ball
        ((hu _).of_le (by simp))
        (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXs α).continuousOn
          fun q hq ↦ ⟨hpW n q.1 hq.1, hq.2⟩)
        (fun α ↦ continuousOn_hamiltonianVectorFieldInChartAt_of_uncurry (hXt α).continuousOn
          fun q hq ↦ ⟨hpW n q.1 hq.1, hq.2⟩))
      (fun n ↦ hfl _) fun ρ hρ ↦ (tendsto_add_atTop_nat N).eventually (hconc ρ hρ)
  exact ⟨fun n ↦ φ n + N, c', ε, w, fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N, hε, hc', hε0,
    hconv, hw, hhol, hκw, harea⟩

/-- *A bubble below the mass lost at a bubbling point of a family, in a closed manifold.* In the
setting of
{name}`exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric`, let the
open set {lean}`W` of parameters and domain points lie over an open set {lean}`Ω` of the domain, and
let every frozen structure $`J_p(z, \cdot)`, $`(p, z) \in T`, be a smooth almost complex structure,
for a subset {lean}`T` of {lean}`W`. There are quanta $`\kappa q > 0` for $`q \in T` with the
following property. Let $`u_n` be smooth solutions of the Floer equation for the data $`K_{p_n}`,
$`J_{p_n}` on {lean}`Ω`, for parameters $`p_n \to p_0`, with integrable and nonnegative energy
densities $`\rho_n` on {lean}`Ω`. Let energy at least $`\delta > 0` concentrate at a point $`z` with
$`(p_0, z) \in T`, and let it be lost there with mass $`m`: for every small $`\varepsilon > 0`, the
energies of the $`u_n` over the disc $`B_{\varepsilon}(z)` converge to $`m` plus the integral over
the punctured disc of a function $`f`, integrable on {lean}`Ω` off a finite set, such as the energy
density of a limit of the $`u_n` off the bubbling points. Then there are a subsequence $`\psi`,
centres $`c_n \to z`, scales $`\varepsilon_n > 0` with $`\varepsilon_n \to 0` and a smooth plane
$`w`, holomorphic for the structure $`J_{p_0}(z, \cdot)` frozen at the limit parameter and at $`z`,
such that the rescaled maps $`y \mapsto u_{\psi n}(c_n + \varepsilon_n y)` converge to $`w` locally
uniformly through {lean}`e`, and the area $`\int \omega(\partial_s w, \partial_t w)` of $`w` lies
between $`\kappa (p_0, z)` and $`m`. This is the bubble at each bubbling point of the compactness
theorems with masses for families of Floer data. -/
theorem exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_tendsto_parametric
    [CompactSpace M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate)
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hWΩ : ∀ q ∈ W, q.2 ∈ Ω)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    {T : Set (P × (ℝ × ℝ))} (hTW : T ⊆ W)
    (hJ₀ : ∀ q ∈ T, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J q.1 q.2 x v = J₀ x v)
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ κ : P × (ℝ × ℝ) → ℝ, (∀ q ∈ T, 0 < κ q) ∧
      ∀ ⦃p₀ : P⦄ ⦃z : ℝ × ℝ⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃δ m : ℝ⦄ ⦃f : ℝ × ℝ → ℝ⦄
        ⦃Z : Finset (ℝ × ℝ)⦄, (p₀, z) ∈ T → Tendsto p atTop (𝓝 p₀) → 0 < δ →
      (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
        (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      (∀ n, ∀ y ∈ Ω, 0 ≤ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      (∀ ρ > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ y in ball z ρ ∩ Ω, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      IntegrableOn f (Ω \ ↑Z) →
      (∀ᶠ ρ in 𝓝[>] 0, Tendsto
        (fun n ↦ ∫ y in ball z ρ, ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball z ρ \ {z}, f y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J p₀ z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ (p₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  have hloc (q : P × (ℝ × ℝ)) (hq : q ∈ T) :=
    hω.exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric hW hJ
      hXs hXt hJt hJc hB he he_inj (p₀ := q.1) (z₀ := q.2) (hTW hq) (hJ₀ q hq).choose_spec
  choose! r hr0 hrW κ hκ hbub using hloc
  refine ⟨κ, hκ, fun p₀ z p u δ m f Z hpz hp hδ hu hsol hint hρ0 hconc hf hm ↦ ?_⟩
  have hz : z ∈ Ω := hWΩ _ (hTW hpz)
  -- The disc of radius `r (p₀, z)` about `z` lies in `Ω`, and energy at least `δ` concentrates at
  -- `z` within it, so `z` carries a bubble.
  have hballΩ : ball z (r (p₀, z)) ⊆ Ω := fun y hy ↦
    hWΩ _ (hrW _ hpz (mk_mem_prod (mem_closedBall_self (hr0 _ hpz).le) (ball_subset_closedBall hy)))
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub _ hpz hp hδ (fun n ↦ (hu n).mono hballΩ) (fun n y hy ↦ hsol n y (hballΩ hy))
      (forall_eventually_le_setIntegral_ball_inter_of_subset isOpen_ball
        (mem_ball_self (hr0 _ hpz)) hballΩ hint hρ0 hconc)
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, ?_⟩
  -- The area of the bubble is at most the mass lost at `z`.
  exact le_ofReal_of_tendsto_setIntegral_ball_of_integrableOn_sdiff hΩ Z.finite_toSet hz hf
    (fun n ↦ hint _) (fun n ↦ hρ0 _) (hm.mono fun ρ h ↦ h.comp hψ.tendsto_atTop) hwle

/-- *Quanta and a bubble at every bubbling point of a family of Floer solutions on an open domain.*
Let the data $`K_p`, $`J_p` depend on a parameter $`p` in a finite-dimensional space {lean}`P`,
under the hypotheses of
{name}`exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric` on an
open set {lean}`W` of pairs $`(p, z)`, and let {lean}`Ω` be an open domain and {lean}`C` a set of
parameters with $`C \times \Omega \subseteq W`, such that every frozen structure $`J_p(z, \cdot)`,
$`p \in C`, $`z \in \Omega`, is a smooth almost complex structure. There are quanta
$`\kappa(p, z) > 0` for $`p \in C`, $`z \in \Omega` with the following property. Let $`u_n` be
smooth Floer solutions on {lean}`Ω` for parameters $`p_n \in C` converging to $`p_0 \in C`, with
integrable energy densities on {lean}`Ω`, along which energy at least $`\delta > 0` concentrates at
a point $`z \in \Omega`, and let $`z` carry a mass $`m`: the energies of small discs about $`z`
converge to $`m` plus the energy of a map $`v` on the punctured disc, where the energy density of
$`v` for the limit datum is integrable on {lean}`Ω` off a finite set $`Z`. These are the conclusions
of the energy theorems for families on open domains at a bubbling point. Then there are a
subsequence $`\psi`, centres $`c_n \to z`, scales $`\varepsilon_n > 0` with $`\varepsilon_n \to 0`
and a smooth plane $`w`, holomorphic for the frozen structure $`J_{p_0}(z, \cdot)`, such that the
rescaled maps $`y \mapsto u_{\psi n}(c_n + \varepsilon_n y)` converge to $`w` locally uniformly
through {lean}`e`, and the area $`\int \omega(\partial_s w, \partial_t w)` of $`w` lies between
$`\kappa(p_0, z)` and $`m`. The quanta and the bubbles come from
{name}`exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric` on
$`W \cap (P \times \Omega)`, and the upper bound by the mass is
{name}`TauCeti.le_ofReal_of_tendsto_setIntegral_ball`. Unlike
{name}`exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_tendsto_parametric`, the set
{lean}`W` need not lie over {lean}`Ω`. -/
theorem exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_of_concentration_parametric
    [CompactSpace M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hω : ω.IsNondegenerate) {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} {C : Set P} {Ω : Set (ℝ × ℝ)}
    (hW : IsOpen W) (hΩ : IsOpen Ω) (hCW : C ×ˢ Ω ⊆ W)
    (hJ : ∀ x, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt I x (uncurry J))
      (W ×ˢ (extChartAt I x).target))
    (hXs : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x, ContDiffOn ℝ 1 (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (hJt : ∀ q ∈ W, ∀ x, (hω.symplecticFormAt x).Tames (J q.1 q.2 x))
    (hJc : ∀ D, IsCompact D → D ⊆ W → ∃ c > 0, ∀ q ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J q.1 q.2 x v))
    (hB : ∀ D, IsCompact D → D ⊆ W → ∃ B, ∀ q ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks q.1 q.2) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt q.1 q.2) x)‖ ≤ B)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (hJ₀ : ∀ p ∈ C, ∀ z ∈ Ω, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p z x v = J₀ x v) :
    ∃ κ : P × (ℝ × ℝ) → ℝ, (∀ p ∈ C, ∀ z ∈ Ω, 0 < κ (p, z)) ∧
      ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃p₀ : P⦄ ⦃z : ℝ × ℝ⦄ ⦃Z : Set (ℝ × ℝ)⦄ ⦃δ m : ℝ⦄
        ⦃v : ℝ × ℝ → M⦄, (∀ n, p n ∈ C) → p₀ ∈ C → Tendsto p atTop (𝓝 p₀) → z ∈ Ω → Z.Finite →
      0 < δ → (∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) Ω) →
      (∀ n, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      (∀ ρ > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ρ ∩ Ω,
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) →
      IntegrableOn (ω.floerEnergyDensity (Ks p₀) (Kt p₀) v) (Ω \ Z) →
      (∀ᶠ ρ in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z ρ,
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
        (𝓝 (m + ∫ y in ball z ρ \ {z}, ω.floerEnergyDensity (Ks p₀) (Kt p₀) v y))) →
      ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
        (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
        TendstoLocallyUniformly (fun n y ↦ e (u (ψ n) (c' n + ε n • y))) (e ∘ w) atTop ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧
        (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
          J p₀ z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
        ENNReal.ofReal (κ (p₀, z)) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
        ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal m := by
  classical
  -- The radii and quanta at the points of `C × Ω`, on neighbourhoods inside `W ∩ (P × Ω)`, where
  -- the Floer equation holds.
  have hsub (x : M) : (W ∩ univ ×ˢ Ω) ×ˢ (extChartAt I x).target ⊆
      W ×ˢ (extChartAt I x).target :=
    prod_mono inter_subset_left subset_rfl
  have hloc (q : P × (ℝ × ℝ)) (hq : q.1 ∈ C ∧ q.2 ∈ Ω) :=
    hω.exists_pos_closedBall_prod_subset_forall_exists_rescale_of_concentration_parametric
      (J := J) (Ks := Ks) (Kt := Kt) (hW.inter (isOpen_univ.prod hΩ))
      (fun x ↦ (hJ x).mono (hsub x)) (fun x ↦ (hXs x).mono (hsub x))
      (fun x ↦ (hXt x).mono (hsub x)) (fun q hq ↦ hJt q hq.1)
      (fun D hD hDW ↦ hJc D hD (hDW.trans inter_subset_left))
      (fun D hD hDW ↦ hB D hD (hDW.trans inter_subset_left)) he he_inj
      (p₀ := q.1) (z₀ := q.2) ⟨hCW hq, mem_univ _, hq.2⟩ (hJ₀ q.1 hq.1 q.2 hq.2).choose_spec
  choose r hr hrW κ hκ hbub using hloc
  refine ⟨fun q ↦ if h : q.1 ∈ C ∧ q.2 ∈ Ω then κ q h else 1,
    fun p hp z hz ↦ by simpa [hp, hz] using hκ (p, z) ⟨hp, hz⟩,
    fun p u p₀ z Z δ m v hpC hp₀ hp hz hZ hδ hu hfl hint hconc hv hm ↦ ?_⟩
  have hq : (p₀, z).1 ∈ C ∧ (p₀, z).2 ∈ Ω := ⟨hp₀, hz⟩
  have hballΩ : ball z (r (p₀, z) hq) ⊆ Ω := fun y hy ↦
    (hrW _ hq (mk_mem_prod (mem_closedBall_self (hr _ hq).le) (ball_subset_closedBall hy))).2.2
  have hρ0 (n : ℕ) : ∀ y ∈ Ω, 0 ≤ ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y :=
    fun y hy ↦ floerEnergyDensity_nonneg hω (hJt (p n, y) (hCW ⟨hpC n, hy⟩) _) (hfl n y hy)
  -- Energy at least `δ` concentrates at `z` within the disc of radius `r (p₀, z)`, so `z` carries
  -- a bubble for the structure frozen at `(p₀, z)`.
  obtain ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, hκw, hwle⟩ :=
    hbub (p₀, z) hq hp hδ (fun n ↦ (hu n).mono hballΩ) (fun n y hy ↦ hfl n y (hballΩ hy))
      (forall_eventually_le_setIntegral_ball_inter_of_subset isOpen_ball
        (mem_ball_self (hr _ hq)) hballΩ hint hρ0 hconc)
  refine ⟨ψ, c', ε, w, hψ, hε, hc', hε0, hwconv, hw, hhol, by simpa [hp₀, hz] using hκw, ?_⟩
  -- The area of the bubble is at most the mass lost at `z`.
  exact le_ofReal_of_tendsto_setIntegral_ball_of_integrableOn_sdiff hΩ hZ hz hv (fun n ↦ hint _)
    (fun n ↦ hρ0 _) (hm.mono fun ρ h ↦ h.comp hψ.tendsto_atTop) hwle

/-- *Gromov–Floer compactness in a manifold with a bubble at every bubbling point.* In the setting
of the compactness theorem with masses (in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`,
{name}`exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo`),
let moreover every frozen structure $`J(z, \cdot)`, $`z \in D`, be a smooth almost complex
structure. There are $`\delta > 0` and quanta $`\kappa z > 0` such that, for smooth Floer solutions
$`u_n` on an open set $`\Omega \subseteq D` with values in {lean}`K` and energy at most $`A`, the
subsequence $`\varphi`, the bubbling points $`Z`, the limit $`v` and the masses $`m` of that theorem
can be chosen so that, besides its conclusions, every bubbling point $`z \in Z` carries a bubble:
there are a further subsequence $`\psi`, centres $`c_n \to z`, scales $`\varepsilon_n > 0` with
$`\varepsilon_n \to 0` and a smooth plane $`w : \mathbb{R} \times \mathbb{R} \to K`, holomorphic for
the frozen structure $`J(z, \cdot)`, such that the rescaled maps
$`y \mapsto u_{\varphi(\psi n)}(c_n + \varepsilon_n y)` converge to $`w` locally uniformly through
{lean}`e`, and the area $`\int \omega(\partial_s w, \partial_t w)` of $`w` lies between $`\kappa z`
and the mass $`m(z)` lost at $`z`. -/
theorem exists_pos_forall_exists_rescale_lintegral_eval₂_le_subseq_off_finset_of_mapsTo
    (hω : ω.IsNondegenerate) (hU : IsOpen U) (hDU : D ⊆ U) (hD : IsCompact D) (hK : IsCompact K)
    (hJ : ∀ x ∈ K,
      ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I x J) (U ×ˢ (extChartAt I x).target))
    (hXs : ∀ x ∈ K,
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt x Ks) (U ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K,
      ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt x Kt) (U ×ˢ (extChartAt I x).target))
    (hJt : ∀ z ∈ D, ∀ y, (hω.symplecticFormAt y).Tames (J z y))
    (he : ∀ x ∈ K, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : InjOn e K) {c B : ℝ} (hc : 0 < c)
    (hJc : ∀ z ∈ D, ∀ x ∈ K, ∀ v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J z x v))
    (hBs : ∀ z ∈ D, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks z) x)‖ ≤ B)
    (hBt : ∀ z ∈ D, ∀ x ∈ K, ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt z) x)‖ ≤ B)
    (hJ₀ : ∀ z ∈ D, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J z x v = J₀ x v) :
    ∃ δ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ z, 0 < κ z) ∧
      ∀ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃A : ℝ⦄, IsOpen Ω → Ω ⊆ D →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) Ω) → (∀ k, MapsTo (u k) Ω K) →
      (∀ k, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (u k y))
        (ω.perturbedMFDeriv Ks Kt (u k) y).toLinearMap) →
      (∀ k, ContinuousOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, IntegrableOn (ω.floerEnergyDensity Ks Kt (u k)) Ω) →
      (∀ k, ∫ y in Ω, ω.floerEnergyDensity Ks Kt (u k) y ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (m : ℝ × ℝ → ℝ), StrictMono φ ∧
        ↑Z ⊆ Ω ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z r ∩ Ω, ω.floerEnergyDensity Ks Kt (u (φ n)) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop (Ω \ ↑Z) ∧
        (∀ y ∈ Ω \ ↑Z, Tendsto (fun n ↦ u (φ n) y) atTop (𝓝 (v y))) ∧
        (∀ α ∈ K, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘ u (φ n)))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop ((Ω \ ↑Z) ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ Ω \ ↑Z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J y (v y))
          (ω.perturbedMFDeriv Ks Kt v y).toLinearMap) ∧
        TendstoLocallyUniformlyOn (fun n ↦ ω.floerEnergyDensity Ks Kt (u (φ n)))
          (ω.floerEnergyDensity Ks Kt v) atTop (Ω \ ↑Z) ∧
        IntegrableOn (ω.floerEnergyDensity Ks Kt v) (Ω \ ↑Z) ∧
        (∀ z ∈ Z, δ ≤ m z) ∧
        (∀ z ∈ Z, ∀ᶠ ε in 𝓝[>] 0,
          Tendsto (fun n ↦ ∫ y in ball z ε, ω.floerEnergyDensity Ks Kt (u (φ n)) y) atTop
            (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity Ks Kt v y))) ∧
        (∫ y in Ω \ ↑Z, ω.floerEnergyDensity Ks Kt v y) + ∑ z ∈ Z, m z ≤ A ∧
        ∀ z ∈ Z, ∃ (ψ : ℕ → ℕ) (c' : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ → M), StrictMono ψ ∧
          (∀ n, 0 < ε n) ∧ Tendsto c' atTop (𝓝 z) ∧ Tendsto ε atTop (𝓝 0) ∧
          TendstoLocallyUniformly (fun n y ↦ e (u (φ (ψ n)) (c' n + ε n • y))) (e ∘ w) atTop ∧
          ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) w ∧ (∀ y, w y ∈ K) ∧
          (∀ y, mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag =
            J z (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)) ∧
          ENNReal.ofReal (κ z) ≤ ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ∧
          ∫⁻ y, ENNReal.ofReal (SmoothBundleForm.eval₂ ω (w y)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag)) ≤ ENNReal.ofReal (m z) := by
  obtain ⟨δ, hδ, hacc⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_floerEnergyDensity_ball_subseq_off_finset_of_mapsTo
      hU hDU hD hK hJ hXs hXt hJt he he_inj hc hJc hBs hBt
  have hDU' (x : M) : D ×ˢ (extChartAt I x).target ⊆ U ×ˢ (extChartAt I x).target :=
    prod_mono hDU subset_rfl
  obtain ⟨κ, hκ, hbub⟩ :=
    hω.exists_forall_pos_forall_exists_rescale_lintegral_eval₂_le_ofReal_of_tendsto hK he
      he_inj (fun x hx ↦ ((hJ x hx).of_le one_le_two).mono (hDU' x))
      (fun x hx ↦ ((hXs x hx).of_le one_le_two).mono (hDU' x))
      (fun x hx ↦ ((hXt x hx).of_le one_le_two).mono (hDU' x)) hJt hc hJc hBs hBt hJ₀
  refine ⟨δ, hδ, κ, hκ, fun Ω u A hΩ hΩD hu huK hfl hcont hint hA ↦ ?_⟩
  obtain ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hvK, hconv, hpt, hdconv, hveq, hdens, hint_v, hδm, hm,
    hmA⟩ := hacc hΩ hΩD hu huK hfl hcont hint hA
  refine ⟨φ, Z, v, m, hφ, hZΩ, hconc, hv, hvK, hconv, hpt, hdconv, hveq, hdens, hint_v, hδm, hm,
    hmA, fun z hz ↦ ?_⟩
  -- Small punctured discs about `z` avoid the other bubbling points, so the energy density of `v`
  -- is integrable there.
  obtain ⟨r₀, hr₀, -, hr₀S⟩ :=
    exists_pos_ball_subset_and_ball_sdiff_singleton_subset_sdiff hΩ Z.finite_toSet (hZΩ hz)
  exact hbub hΩ hΩD (hZΩ hz) hδ hr₀ (fun n ↦ hu (φ n)) (fun n ↦ huK _) (fun n ↦ hcont _)
    (fun n ↦ hfl _) (hconc z hz) (hint_v.mono_set hr₀S) (hm z hz)

end IsNondegenerate

end TauCeti.SmoothTwoForm
