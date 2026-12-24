/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Breaking
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching
import scripts.DocRoles

set_option doc.verso true

/-!
# Matching the levels along the free ends of plumbed four-punctured spheres with their end orbits

Plumb the output end at $`\infty` of a pair of pants $`S'`, with Hamiltonians $`\mathit{Ha}`, into
the input end $`q \ne \infty` of a pair of pants $`S`, with Hamiltonians
$`\mathit{Hb}(q) = \mathit{Ha}(\infty)`, along a neck of length $`L`. The result is the
four-punctured sphere $`\Sigma_L = \mathbb{C} \setminus \{0, 1, \psi_L(1)\}`, for the plumbing map
$`\psi_L` given by {name}`TauCeti.ThricePuncturedSphere.Puncture.plumbingMap` applied to $`q` and
$`L`, $`\psi_L(w) = c_q + f_L w`, with the plumbed perturbation
{name}`TauCeti.Floer.plumbedPerturbation`. As $`L \to \infty` these domains break into the two pairs
of pants: this is the broken-product end of the one-parameter families of four-punctured spheres
behind the associativity of the pair-of-pants product. Let $`u_k` be Floer solutions on
$`\Sigma_{L_k}` in a closed manifold $`M`. Along the four free ends of $`\Sigma_{L_k}` energy may
escape, and Floer cylinders break off: read at heights $`R_k \to \infty` of a free end, the
solutions converge to a level $`g`
({module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Breaking`). For the
limit configuration to be a broken solution, the levels must be joined at orbits. This file proves
the matching conditions along the four free ends, in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`, assuming that every one-periodic orbit of the end
Hamiltonian is nondegenerate. The matching along the neck between the two pieces is
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.Neck`.

* *The free ends of the receiving pair of pants.* These are the ends $`r \ne q` of $`S`, read in the
  positive end chart $`\varphi'_r`. They do not move with $`L`, and the limit along such an end is a
  map $`v` on the receiving pair of pants, such as the limit of
  {name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Compactness.LimitOrbit")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoUniformly_endChart_atTop_off_finset_plumbedPerturbation_pieces`,
  read through $`\varphi'_r`.
  - If no energy is lost along the neck between the heights $`\rho` and $`R_k - \rho` and the loops
    of $`v` along the end converge to an orbit $`x` as $`s \to \infty`, then the loops of the level
    $`g` at the heights $`R_k` converge to $`x` as $`s \to -\infty`
    ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation)}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`),
    and conversely
    ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_tendstoUniformlyOn_atBot)}`tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_tendstoUniformlyOn_atBot`).
  - If every $`u_k` converges along the end to the same orbit $`x`, and no energy is lost beyond the
    heights $`R_k`, then the loops of $`g` converge to $`x` as $`s \to \infty`
    ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation)}`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`).
  - If every $`u_k` converges along the end to the same orbit $`x`, and no energy is lost along the
    whole end, then the loops of $`v` converge to $`x`
    ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_forall_tendstoUniformlyOn)}`tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_forall_tendstoUniformlyOn`).
* *The inputs of the inserted pair of pants.* These are the ends $`p \ne \infty` of $`S'`, read
  through the plumbing maps as $`u_k \circ \psi_{L_k} \circ \varphi'_p`. They move with $`L_k`, so
  the limit along such an input is a map $`v` of the half-cylinder, the limit of these readings, and
  the same four conditions hold
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation)}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_tendstoUniformlyOn_atBot)}`tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_tendstoUniformlyOn_atBot`,
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation)}`tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`
  and
  {forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_forall_tendstoUniformlyOn)}`tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_forall_tendstoUniformlyOn`).

Convergence is uniform in $`t \in [0, 1]` after applying an injective immersion $`e : M \to F` into
a finite-dimensional normed space, such as a Whitney embedding, and the convergence of the solutions
to $`v` and to $`g` is only assumed pointwise at heights far enough out, as for the limits of
Gromov–Floer compactness off their finitely many bubbling points. Neither the neck lengths nor the
energies of the solutions need to be bounded: beyond the height $`\max T_0 2` of a free end every
plumbed perturbation is the end datum. These are the matching conditions along ends read through
affine maps
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart)}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart`
and its companions in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`), applied to the
identity $`w \mapsto 0 + 1 w` on the free ends of the receiving pair of pants
({name (full := TauCeti.Floer.plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem)}`plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem`)
and to the plumbing maps on the inputs of the inserted one
({name (full := TauCeti.Floer.plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem)}`plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem`),
both in the namespace TauCeti.Floer.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking and the behaviour of necks.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold
open TauCeti.Complex (realChart realChart_zero_add_one_mul realChart_zero_add_one_mul_eq_id)

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ω : SmoothTwoForm I M} {q : Puncture}
  {Ha Hb : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jr Jp : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-! ### The free ends of the receiving pair of pants -/

/-- *The first level along a free end of the receiving pair of pants starts at the end orbit of the
limit.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`. Plumb the output
end of a pair of pants with Hamiltonians {lean}`Ha` into the input end $`q \ne \infty` of a pair of
pants with Hamiltonians {lean}`Hb`, and let $`r \ne q` be one of the other ends of the receiving
pair of pants, with {lean}`Hb r` of period one and $`C^3` and every one-periodic orbit of the
Hamiltonian $`H'_r` of the positive end chart $`\varphi'_r` nondegenerate. Let $`J_r(t)` be
structures on the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in the
charts of {lean}`M`, and $`e : M \to F` an injective $`C^1` map with injective differential into a
finite-dimensional normed space.

Let $`u_k` be $`C^3` solutions on the plumbed spheres
$`\Sigma_{L_k} = \mathbb{C} \setminus \{0, 1, \psi_{L_k}(1)\}`, $`L_k \ge 0`, of the Floer equation
of the plumbed perturbation for structures $`J_k` equal to $`J_r(t)` beyond the height {lean}`T₀` in
$`\varphi'_r`. No bound on the energy of the $`u_k` is assumed. Let $`R_k \to \infty`, and suppose
that no energy is lost along the necks between the heights $`\rho` and $`R_k - \rho` of the end: for
every $`\delta > 0` there is $`\rho` such that the energy of $`u_k \circ \varphi'_r` for the datum
$`H'_r(t) dt` over $`(\rho, R_k - \rho) \times [0, 1]` is eventually less than $`\delta`. Let
$`e(u_k(\varphi'_r(s, t))) \to e(v(\varphi'_r(s, t)))` for all large $`s`, and
$`e(u_k(\varphi'_r(s + R_k, t))) \to e(g(s, t))` for all $`s` close enough to $`-\infty`, for
$`t \in [0, 1]`. If the loops of {lean}`v` along the end converge uniformly to $`e \circ x` as
$`s \to \infty`, then the loops of the level {lean}`g` converge uniformly to $`e \circ x` as
$`s \to -\infty`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (hJr : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
        (u k ∘ positiveEndChart r) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart r (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- Beyond `max T₀ 2` the free end `r`, read through the identity `w ↦ 0 + 1 w`, carries the end
  -- data `Hb r (t) dt` and `J_r(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  refine tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := r) (Jq := Jr) hω hH hHs hJr hJrt hJrp he he_inj hde hnd (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl hR ?_
    (v := fun z ↦ v (positiveEndChart r z)) ?_ ?_ hvx
  -- Read through the identity, the readings are `uₖ ∘ φ'_r` and the limit is `v ∘ φ'_r`.
  · simpa only [realChart_zero_add_one_mul_eq_id, comp_id] using hE
  · simpa only [realChart_zero_add_one_mul] using hv
  · simpa only [realChart_zero_add_one_mul] using hg

/-- *The limit along a free end of the receiving pair of pants ends at the start of the first
level.* Under the hypotheses of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`, if the
loops of the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to -\infty`, then the loops
of the limit {lean}`v` along the end {lean}`r` converge uniformly to $`e \circ x` as
$`s \to \infty`. -/
theorem tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (hJr : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
        (u k ∘ positiveEndChart r) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart r (s, t))))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s + R k, t)))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  -- Beyond `max T₀ 2` the free end `r`, read through the identity `w ↦ 0 + 1 w`, carries the end
  -- data `Hb r (t) dt` and `J_r(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_tendstoUniformlyOn_atBot
    (q := r) (Jq := Jr) hω hH hHs hJr hJrt hJrp he he_inj hde hnd (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl hR ?_
    (v := fun z ↦ v (positiveEndChart r z)) ?_ ?_ hgx
  -- Read through the identity, the readings are `uₖ ∘ φ'_r` and the limit is `v ∘ φ'_r`.
  · simpa only [realChart_zero_add_one_mul_eq_id, comp_id] using hE
  · simpa only [realChart_zero_add_one_mul] using hv
  · simpa only [realChart_zero_add_one_mul] using hg

/-- *The last level along a free end of the receiving pair of pants ends at the end orbit of the
solutions.* Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`, let the
loops $`t \mapsto u_k(\varphi'_r(s, t))` of every solution converge uniformly to $`e \circ x` as
$`s \to \infty`. Let $`R_k \to \infty`, and suppose that no energy is lost beyond the heights
$`R_k`: for every $`\delta > 0` there is $`\rho` such that the energy of $`u_k \circ \varphi'_r`
over $`(R_k + \rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If
$`e(u_k(\varphi'_r(s + R_k, t))) \to e(g(s, t))` for all large $`s` and $`t \in [0, 1]`, then the
loops of the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (hJr : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
        (u k ∘ positiveEndChart r) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s + R k, t)))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the free end `r`, read through the identity `w ↦ 0 + 1 w`, carries the end
  -- data `Hb r (t) dt` and `J_r(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  refine tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := r) (Jq := Jr) hω hH hHs hJr hJrt hJrp he he_inj hde hnd (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl ?_ hR ?_ ?_
  -- Read through the identity, the readings are `uₖ ∘ φ'_r`.
  · simpa only [realChart_zero_add_one_mul] using hux
  · simpa only [realChart_zero_add_one_mul_eq_id, comp_id] using hE
  · simpa only [realChart_zero_add_one_mul] using hg

/-- *Without breaking along a free end of the receiving pair of pants, the limit keeps the end
orbit.* Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_positiveEndChart_plumbedPerturbation`, let the
loops $`t \mapsto u_k(\varphi'_r(s, t))` of every solution converge uniformly to $`e \circ x` as
$`s \to \infty`. Suppose that no energy is lost along the end: for every $`\delta > 0` there is
$`\rho` such that the energy of $`u_k \circ \varphi'_r` over $`(\rho, \infty) \times [0, 1]` is
eventually less than $`\delta`. If $`e(u_k(\varphi'_r(s, t))) \to e(v(\varphi'_r(s, t)))` for all
large $`s` and $`t \in [0, 1]`, then the loops of {lean}`v` along the end converge uniformly to
$`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_positiveEndChart_plumbedPerturbation_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q)
    (hH : Periodic (Hb r) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Hb r)))
    (hJr : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jr) (univ ×ˢ (extChartAt I α).target))
    (hJrt : ∀ t x, (hω.symplecticFormAt x).Tames (Jr t x)) (hJrp : Periodic Jr 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian Hb r t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 ≤ L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart r (s, t)) x = Jr t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian Hb r w.2)
        (u k ∘ positiveEndChart r) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (positiveEndChart r (s, t)))) atTop
        (𝓝 (e (v (positiveEndChart r (s, t)))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (positiveEndChart r (s, t)))) (fun t ↦ e (x t)) atTop
      (Icc 0 1) := by
  -- Beyond `max T₀ 2` the free end `r`, read through the identity `w ↦ 0 + 1 w`, carries the end
  -- data `Hb r (t) dt` and `J_r(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_zero_add_one_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hrq (hL k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_forall_tendstoUniformlyOn
    (q := r) (Jq := Jr) hω hH hHs hJr hJrt hJrp he he_inj hde hnd (c := fun _ ↦ 0) (a := fun _ ↦ 1)
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun _ ↦ one_ne_zero) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl ?_ ?_
    (v := fun z ↦ v (positiveEndChart r z)) ?_
  -- Read through the identity, the readings are `uₖ ∘ φ'_r` and the limit is `v ∘ φ'_r`.
  · simpa only [realChart_zero_add_one_mul] using hux
  · simpa only [realChart_zero_add_one_mul_eq_id, comp_id] using hE
  · simpa only [realChart_zero_add_one_mul] using hv

/-! ### The inputs of the inserted pair of pants -/

/-- *The first level along an input of the inserted pair of pants starts at the end orbit of the
limit.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M`. Plumb the output
end of a pair of pants with Hamiltonians {lean}`Ha` into the input end $`q \ne \infty` of a pair of
pants with Hamiltonians {lean}`Hb`, and let $`p \ne \infty` be an input of the inserted pair of
pants, with {lean}`Ha p` of period one and $`C^3` and every one-periodic orbit of {lean}`Ha p`
nondegenerate. Let $`J_p(t)` be structures on the tangent spaces of {lean}`M`, of period one, tamed
by {lean}`ω` and $`C^2` in the charts of {lean}`M`, and $`e : M \to F` an injective $`C^1` map with
injective differential into a finite-dimensional normed space.

Let $`u_k` be $`C^3` solutions on the plumbed spheres
$`\Sigma_{L_k} = \mathbb{C} \setminus \{0, 1, \psi_{L_k}(1)\}`, $`L_k > 0`, of the Floer equation of
the plumbed perturbation for structures $`J_k` equal to $`J_p(t)` beyond the height {lean}`T₀` in
the chart $`\psi_{L_k} \circ \varphi'_p`, and write $`w_k = u_k \circ \psi_{L_k} \circ \varphi'_p`
for the readings of the input. No bound on the energy of the $`u_k` is assumed. Let
$`R_k \to \infty`, and suppose that no energy is lost along the necks between the heights $`\rho`
and $`R_k - \rho` of the input: for every $`\delta > 0` there is $`\rho` such that the energy of
$`w_k` for the datum $`\mathit{Ha}(p)(t)\, dt` over $`(\rho, R_k - \rho) \times [0, 1]` is
eventually less than $`\delta`. Let $`e(w_k(s, t)) \to e(v(s, t))` for all large $`s`, and
$`e(w_k(s + R_k, t)) \to e(g(s, t))` for all $`s` close enough to $`-\infty`, for $`t \in [0, 1]`.
If the loops of {lean}`v` converge uniformly to $`e \circ x` as $`s \to \infty`, then the loops of
the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to -\infty`. -/
theorem tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha p)))
    (hJp : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 < L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
        ((u k ∘ realChart (q.plumbingMap (L k))) ∘ positiveEndChart p) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
        atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s + R k, t))))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hvx : TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1) := by
  -- Beyond `max T₀ 2` the input `p`, read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`, carries
  -- the end data `Ha p (t) dt` and `J_p(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  refine tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := p) (Jq := Jp) hω hH hHs hJp hJpt hJpp he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hnd)
    (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl hR ?_ ?_ ?_ hvx
  -- In the coordinates of the plumbing maps, the readings are `uₖ ∘ ψ_{Lₖ} ∘ φ'_p`.
  · simpa only [← plumbingMap_eq_endCenter_add_mul,
        positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hE
  · simpa only [← plumbingMap_eq_endCenter_add_mul] using hv
  · simpa only [← plumbingMap_eq_endCenter_add_mul] using hg

/-- *The limit along an input of the inserted pair of pants ends at the start of the first level.*
Under the hypotheses of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`, if
the loops of the level {lean}`g` converge uniformly to $`e \circ x` as $`s \to -\infty`, then the
loops of the limit {lean}`v` of the readings $`u_k \circ \psi_{L_k} \circ \varphi'_p` converge
uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_tendstoUniformlyOn_atBot
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha p)))
    (hJp : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 < L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioo ρ (R k - ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
        ((u k ∘ realChart (q.plumbingMap (L k))) ∘ positiveEndChart p) z) < ENNReal.ofReal δ)
    {v g : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
        atTop (𝓝 (e (v (s, t)))))
    (hg : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s + R k, t))))) atTop (𝓝 (e (g (s, t)))))
    {x : ℝ → M}
    (hgx : TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atBot (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the input `p`, read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`, carries
  -- the end data `Ha p (t) dt` and `J_p(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_tendstoUniformlyOn_atBot
    (q := p) (Jq := Jp) hω hH hHs hJp hJpt hJpp he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hnd)
    (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl hR ?_ ?_ ?_ hgx
  -- In the coordinates of the plumbing maps, the readings are `uₖ ∘ ψ_{Lₖ} ∘ φ'_p`.
  · simpa only [← plumbingMap_eq_endCenter_add_mul,
        positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hE
  · simpa only [← plumbingMap_eq_endCenter_add_mul] using hv
  · simpa only [← plumbingMap_eq_endCenter_add_mul] using hg

/-- *The last level along an input of the inserted pair of pants ends at the end orbit of the
solutions.* Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`,
let the loops $`t \mapsto u_k(\psi_{L_k}(\varphi'_p(s, t)))` of every solution converge uniformly to
$`e \circ x` as $`s \to \infty`. Let $`R_k \to \infty`, and suppose that no energy is lost beyond
the heights $`R_k`: for every $`\delta > 0` there is $`\rho` such that the energy of
$`u_k \circ \psi_{L_k} \circ \varphi'_p` over $`(R_k + \rho, \infty) \times [0, 1]` is eventually
less than $`\delta`. If $`e(u_k(\psi_{L_k}(\varphi'_p(s + R_k, t)))) \to e(g(s, t))` for all large
$`s` and $`t \in [0, 1]`, then the loops of the level {lean}`g` converge uniformly to $`e \circ x`
as $`s \to \infty`. -/
theorem
    tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha p)))
    (hJp : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 < L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi (R k + ρ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
        ((u k ∘ realChart (q.plumbingMap (L k))) ∘ positiveEndChart p) z) < ENNReal.ofReal δ)
    {g : ℝ × ℝ → M}
    (hg : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k))
        (positiveEndChart p (s + R k, t))))) atTop (𝓝 (e (g (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (g (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the input `p`, read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`, carries
  -- the end data `Ha p (t) dt` and `J_p(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  refine tendstoUniformlyOn_atTop_of_forall_tendstoUniformlyOn_realChart_add_mul_positiveEndChart
    (q := p) (Jq := Jp) hω hH hHs hJp hJpt hJpp he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hnd)
    (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl ?_ hR ?_ ?_
  -- In the coordinates of the plumbing maps, the readings are `uₖ ∘ ψ_{Lₖ} ∘ φ'_p`.
  · simpa only [← plumbingMap_eq_endCenter_add_mul] using hux
  · simpa only [← plumbingMap_eq_endCenter_add_mul,
        positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hE
  · simpa only [← plumbingMap_eq_endCenter_add_mul] using hg

/-- *Without breaking along an input of the inserted pair of pants, the limit keeps the end orbit.*
Under the hypotheses on the data of
{name}`tendstoUniformlyOn_atBot_of_tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation`,
let the loops $`t \mapsto u_k(\psi_{L_k}(\varphi'_p(s, t)))` of every solution converge uniformly to
$`e \circ x` as $`s \to \infty`. Suppose that no energy is lost along the input: for every
$`\delta > 0` there is $`\rho` such that the energy of $`u_k \circ \psi_{L_k} \circ \varphi'_p` over
$`(\rho, \infty) \times [0, 1]` is eventually less than $`\delta`. If
$`e(u_k(\psi_{L_k}(\varphi'_p(s, t)))) \to e(v(s, t))` for all large $`s` and $`t \in [0, 1]`, then
the loops of {lean}`v` converge uniformly to $`e \circ x` as $`s \to \infty`. -/
theorem tendstoUniformlyOn_realChart_plumbingMap_plumbedPerturbation_of_forall_tendstoUniformlyOn
    (hω : ω.IsNondegenerate) (hq : q ≠ inf) {p : Puncture} (hp : p ≠ inf)
    (hH : Periodic (Ha p) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (Ha p)))
    (hJp : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jp) (univ ×ˢ (extChartAt I α).target))
    (hJpt : ∀ t x, (hω.symplecticFormAt x).Tames (Jp t x)) (hJpp : Periodic Jp 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (Ha p t)) 0 1) (x 0))
    {T₀ : ℝ} {L : ℕ → ℝ} (hL : ∀ k, 0 < L k)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℕ → ℝ × ℝ → M}
    (hJe : ∀ k s t x, T₀ ≤ s →
      J k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t))) x = Jp t x)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u k) {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧
        equivRealProdCLM.symm z ≠ 1) ∧ equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (hfl : ∀ k, ∀ z ∈ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
        equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1},
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z)) (ω.perturbedMFDeriv
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ plumbedPerturbation Ha Hb q (L k) (equivRealProdCLM.symm z) x Complex.I)
        (u k) z).toLinearMap)
    {x : ℝ → M} (hux : ∀ k, TendstoUniformlyOn
      (fun s t ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
      (fun t ↦ e (x t)) atTop (Icc 0 1))
    (hE : ∀ δ > 0, ∃ ρ, ∀ᶠ k in atTop, ∫⁻ z in Ioi ρ ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ Ha p w.2)
        ((u k ∘ realChart (q.plumbingMap (L k))) ∘ positiveEndChart p) z) < ENNReal.ofReal δ)
    {v : ℝ × ℝ → M}
    (hv : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun k ↦ e (u k (realChart (q.plumbingMap (L k)) (positiveEndChart p (s, t)))))
        atTop (𝓝 (e (v (s, t))))) :
    TendstoUniformlyOn (fun s t ↦ e (v (s, t))) (fun t ↦ e (x t)) atTop (Icc 0 1) := by
  -- Beyond `max T₀ 2` the input `p`, read through the plumbing maps `w ↦ c_q + f_{Lₖ} w`, carries
  -- the end data `Ha p (t) dt` and `J_p(t)`, and lies in the plumbed spheres.
  have hk (k : ℕ) :=
    plumbedPerturbation_endCenter_add_mul_comp_eq_and_eq_and_realChart_positiveEndChart_mem
      (Ha := Ha) (Hb := Hb) hq hp (hL k) (hJe k)
  refine tendstoUniformlyOn_realChart_add_mul_positiveEndChart_of_forall_tendstoUniformlyOn
    (q := p) (Jq := Jp) hω hH hHs hJp hJpt hJpp he he_inj hde
    (by simpa only [positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hnd)
    (c := fun _ ↦ q.endCenter) (a := fun k ↦ q.plumbingFactor (L k))
    (K := fun k ↦ plumbedPerturbation Ha Hb q (L k))
    (U := fun k ↦ {z : ℝ × ℝ | (equivRealProdCLM.symm z ≠ 0 ∧ equivRealProdCLM.symm z ≠ 1) ∧
      equivRealProdCLM.symm z ≠ q.plumbingMap (L k) 1})
    (fun k ↦ q.plumbingFactor_ne_zero (L k)) (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ isOpen_plumbedSphere q (L k)) (fun k ↦ (hk k).2.2) hu hfl ?_ ?_ ?_
  -- In the coordinates of the plumbing maps, the readings are `uₖ ∘ ψ_{Lₖ} ∘ φ'_p`.
  · simpa only [← plumbingMap_eq_endCenter_add_mul] using hux
  · simpa only [← plumbingMap_eq_endCenter_add_mul,
        positiveEndHamiltonian_of_endSign_eq_one Ha (endSign_eq_one hp)] using hE
  · simpa only [← plumbingMap_eq_endCenter_add_mul] using hv

end TauCeti.SmoothTwoForm.IsNondegenerate
