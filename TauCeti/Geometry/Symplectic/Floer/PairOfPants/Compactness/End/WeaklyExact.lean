/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.WeaklyExact
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Breaking
import scripts.DocRoles

set_option doc.verso true

/-!
# Breaking along an end of the pair of pants in a closed weakly exact manifold

Let $`\omega` be a nondegenerate two-form on a closed manifold $`M` that is weakly exact, its
integral over every sphere vanishing ({name}`TauCeti.IsWeaklyExact`), as for the symplectic form of
a closed symplectically aspherical manifold. Let $`u_k` be smooth Floer solutions on the pair of
pants $`S = \mathbb{C} \setminus \{0, 1\}` of bounded energy, whose perturbations and almost complex
structures are the cylindrical data $`H_q(t) dt` and $`J_q(t)` beyond a common height $`T_0` of an
end $`q`. Read in the positive end chart $`\varphi'_q` ({name}`TauCeti.Floer.positiveEndChart`), in
which $`s \to \infty` along the end, the ends $`u_k \circ \varphi'_q` are Floer half-cylinders of
the end Hamiltonian $`H'_q` ({name}`TauCeti.Floer.positiveEndHamiltonian`) beyond the height
$`\max T_0 2 + 1`.

In general, read at heights $`R_k \to \infty`, the translated ends
$`u_k(\varphi'_q(\cdot + (R_k, 0)))` converge off finitely many bubbling points to a Floer cylinder
of the end data
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart)}`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_positiveEndChart`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`). In a weakly exact manifold no
sphere bubbles off the half-cylinders
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_add_subseq_Ici_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_add_subseq_Ici_of_isWeaklyExact`,
in the same namespace), so the translated ends converge on the whole cylinder. This file states the
consequences for the ends of the pair of pants, in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`.

* *Compactness without bubbling along an end*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformly_comp_positiveEndChart_subseq_of_isWeaklyExact)}`exists_tendstoLocallyUniformly_comp_positiveEndChart_subseq_of_isWeaklyExact`).
  Along a subsequence, the translated ends converge in $`C^1` on compact sets, on the whole
  cylinder, to a $`C^2` Floer cylinder of $`H'_q(t) dt` and $`J_q(t)` of energy at most the energy
  bound.
* *Between two orbits*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_periodicSolutions_comp_positiveEndChart_subseq_of_isWeaklyExact)}`exists_mem_periodicSolutions_comp_positiveEndChart_subseq_of_isWeaklyExact`).
  When the one-periodic orbits of $`H'_q` are nondegenerate, the limit runs from an orbit $`x_-` at
  $`s \to -\infty` to an orbit $`x_+` at $`s \to \infty`.

Together with the compactness of the pairs of pants themselves on a weakly exact target
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.WeaklyExact")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendstoLocallyUniformlyOn_comp_subseq_of_cylindrical_of_isWeaklyExact`)
and the matching conditions at the ends
({module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.End.Matching`), these
bubble-free limits at given heights $`R_k` are candidate levels of a broken limit along the ends, as
in Floer's compactness theorem for symplectically aspherical targets. Choosing heights that capture
all the energy along an end, and assembling the levels into a broken configuration, is not done
here.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611 (Floer homology of symplectically aspherical manifolds, where no sphere bubbles occur).
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the compactness of the moduli spaces of pairs of pants up to breaking at
  the ends.
-/

public section

open Complex Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {q : Puncture}

/-- *The translated ends of Floer pairs of pants in a closed weakly exact manifold converge without
bubbling.* Let {lean}`ω` be a nondegenerate two-form on a closed manifold {lean}`M` that is weakly
exact, let $`H_q` be a $`C^3` Hamiltonian of period one for the end {lean}`q` of
$`S = \mathbb{C} \setminus \{0, 1\}`, with end Hamiltonian $`H'_q(t) = \pm H_q(\pm t)` in the
positive end chart $`\varphi'_q` ({name}`TauCeti.Floer.positiveEndHamiltonian`), and let $`J_q(t)`
be structures on the tangent spaces of {lean}`M`, of period one, tamed by {lean}`ω` and $`C^2` in
the charts of {lean}`M`, with every frozen structure $`J_q(t)` a smooth almost complex structure.
Let $`e : M \to F` be an injective $`C^1` map into a normed space, such as the Whitney embedding.

Let $`u_k` be smooth maps on $`S` solving the Floer equation of perturbations $`K_k` there for
structures $`J_k`, where beyond the height {lean}`T₀` of the end {lean}`q` the perturbations $`K_k`
are $`H_q(t) dt` and the structures $`J_k` are $`J_q(t)` in the positive end chart, with energy over
$`S` at most $`E_0 \ge 0`. Let $`R_k \to \infty` be heights. Then there are a subsequence $`\varphi`
and a map $`v` such that, along $`\varphi`, for the translated ends
$`v_k(z) = u_k(\varphi'_q(z + (R_k, 0)))`,

* $`v` is $`C^2` and of period one in $`t`, and the translated ends converge to $`v` on the whole
  cylinder, locally uniformly after applying {lean}`e`, and pointwise in {lean}`M`;
* the convergence holds in $`C^1`: for every $`\alpha \in M`, the derivatives of the coordinate
  expressions $`\operatorname{extChartAt}(I, \alpha) \circ v_{\varphi(n)}` converge to the
  derivative of $`\operatorname{extChartAt}(I, \alpha) \circ v` locally uniformly on the open set of
  points at which $`v` lies in the source of the chart at $`\alpha`;
* $`v` solves the Floer equation $`\partial_s v + J_q(t, v) (\partial_t v - X_{H'_q(t)}(v)) = 0`,
  with integrable energy density over the strip $`\mathbb{R} \times [0, 1)` and energy at most
  {lean}`E₀` there. -/
theorem exists_tendstoLocallyUniformly_comp_positiveEndChart_subseq_of_isWeaklyExact
    (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val) (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (hJq₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {T₀ E₀ : ℝ}
    {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {R : ℕ → ℝ}
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hR : Tendsto R atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    (hE0 : 0 ≤ E₀)
    (hE : ∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly
        (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
          fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
          y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v)
        (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ := by
  -- The readings are smooth for `s > 0` and Floer half-cylinders of the end data beyond
  -- `max T₀ 2 + 1`, with energy at most `E₀` there.
  have hk (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart hω (hKH k) hH
    (hHs.of_le (by norm_num)) hJqt (hJe k) (hu k) (hfl k) hE0 (hE k)
  exact exists_tendstoLocallyUniformly_comp_add_subseq_Ici_of_isWeaklyExact hω hW
    (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq hJqt
    hJqp hJq₀ he he_inj hR (fun k ↦ (hk k).1) (fun k ↦ (hk k).2.1)
    (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2.1) fun k ↦ (hk k).2.2.2.2

/-- *The translated ends of Floer pairs of pants in a closed weakly exact manifold converge to a
Floer cylinder between two orbits.* Under the hypotheses of
{name}`exists_tendstoLocallyUniformly_comp_positiveEndChart_subseq_of_isWeaklyExact`, let moreover
$`H_q` be $`C^4`, the structures $`J_q(t)` be $`C^3` in the charts of {lean}`M`, {lean}`e` have
injective differential into a finite-dimensional normed space, and let every one-periodic orbit of
the end Hamiltonian $`H'_q` in the positive end chart be nondegenerate. Then the subsequence
$`\varphi` and the limit $`v` of that theorem can be chosen so that, besides its conclusions, the
loops $`t \mapsto v(s, t)` converge uniformly after applying {lean}`e`, and pointwise in {lean}`M`,
to a one-periodic orbit $`x_-` of $`H'_q` as $`s \to -\infty` and to a one-periodic orbit $`x_+` of
$`H'_q` as $`s \to \infty`. -/
theorem exists_mem_periodicSolutions_comp_positiveEndChart_subseq_of_isWeaklyExact
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hW : IsWeaklyExact ω.val)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H q)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (hJq₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, Jq t x v = J₀ x v)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0))
    {T₀ E₀ : ℝ} {K : ℕ → ℂ → M → ℂ →L[ℝ] ℝ} {u : ℕ → ℝ × ℝ → M}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {R : ℕ → ℝ}
    (hKH : ∀ k w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K k w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hJe : ∀ k s t x, T₀ ≤ s → J k (positiveEndChart q (s, t)) x = Jq t x)
    (hR : Tendsto R atTop atTop)
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) thricePuncturedSphereReal)
    (hfl : ∀ k, ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z).toLinearMap)
    (hE0 : 0 ≤ E₀)
    (hE : ∀ k, ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K k (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K k (equivRealProdCLM.symm z) x Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → M), StrictMono φ ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 v ∧ (∀ s t, v (s, t + 1) = v (s, t)) ∧
      TendstoLocallyUniformly
        (fun n w ↦ e (u (φ n) (positiveEndChart q (w + (R (φ n), 0))))) (e ∘ v) atTop ∧
      (∀ z, Tendsto (fun n ↦ u (φ n) (positiveEndChart q (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
      (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
          fun w ↦ u (φ n) (positiveEndChart q (w + (R (φ n), 0)))))
        (fderiv ℝ (extChartAt I α ∘ v)) atTop (v ⁻¹' (extChartAt I α).source)) ∧
      (∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v
          y).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v)
        (univ ×ˢ Ico 0 1) ∧
      ∫ y in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2) v y ≤ E₀ ∧
      (∃ x ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
        TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
          ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
      ∃ x ∈ periodicSolutions
          (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1,
        TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
          ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- The readings are smooth for `s > 0` and Floer half-cylinders of the end data beyond
  -- `max T₀ 2 + 1`, with energy at most `E₀` there.
  have hk (k : ℕ) := contMDiffOn_and_floer_and_setIntegral_le_comp_positiveEndChart hω (hKH k) hH
    (hHs.of_le (by norm_num)) hJqt (hJe k) (hu k) (hfl k) hE0 (hE k)
  exact exists_mem_periodicSolutions_comp_add_subseq_Ici_of_isWeaklyExact
    hω hW (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJq
    hJqt hJqp hJq₀ he he_inj hde hnd hR (fun k ↦ (hk k).1)
    (fun k ↦ (hk k).2.1) (fun k ↦ (hk k).2.2.1) (fun k ↦ (hk k).2.2.2.1) fun k ↦ (hk k).2.2.2.2

end TauCeti.SmoothTwoForm.IsNondegenerate
