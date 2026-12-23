/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import TauCeti.Analysis.Distribution.WaveFrontSet.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import TauCeti.Analysis.InnerProductSpace.ProdL2
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Measures on subspaces fail the pullback criterion

A distribution $`T` on an open set of $`E'` has a pullback along a smooth map $`f` when its wave
front set misses the _normal set_ of $`f`, the covectors $`(f x, \eta)` with $`\eta \ne 0` and
$`Df(x)^{T} \eta = 0`
({name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.SmoothMap")}`Distribution.pullback`;
for the inclusion of $`E \times \{0\}`,
{name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Basic")}`Distribution.pullbackInl`).
This file shows that the criterion genuinely excludes the restriction of a measure on a subspace to
that subspace.

If $`f` maps a neighbourhood of $`x` into a subspace $`V`, then $`Df(x)^{T}` vanishes on
$`V^{\perp}` ({name}`TauCeti.adjoint_fderiv_apply_eq_zero_of_eventually_mem`), so the normal set of
$`f` at $`x` contains every nonzero covector conormal to $`V`. The surface measure of $`V` has
exactly these covectors as its wave front set over $`V`
({name}`Distribution.waveFrontSet_ofFun_one_map_subtype`). So, for a proper subspace $`V`, the
criterion fails at every point for every map into $`V`
({forward}`Distribution.not_forall_adjoint_fderiv_apply_ne_zero_ofFun_one_map_subtype`).

The basic instance is $`\delta(x - y)`, the distribution $`\varphi \mapsto \int \varphi(x, x) \, dx`
on $`E \times E` carried by the diagonal. Its wave front set consists of the covectors
$`((x, x), (\eta, -\eta))` with $`\eta \ne 0`, conormal to the diagonal
({forward}`Distribution.waveFrontSet_ofFun_one_map_diagonal`), and the transpose of the derivative
of the diagonal map $`x \mapsto (x, x)` is $`(\xi, \eta) \mapsto \xi + \eta`, which sends each of
them to $`0`
({forward}`Distribution.mem_waveFrontSet_ofFun_one_map_diagonal_and_adjoint_fderiv_apply_eq_zero`).
So the pullback criterion does not allow $`\delta(x - y)` to be restricted to the diagonal.

Without the criterion the limit defining the pullback need not exist. For the surface measure
$`T = 1 \otimes \delta_0` of $`E \times \{0\}`, the values
$`T(\psi \otimes \rho) = (\int \psi) \rho(0)` on the test functions $`(x, y) \mapsto \psi x \rho y`
are unbounded as normalized bumps $`\rho` concentrate at $`0` and $`\int \psi \ne 0`
({forward}`Distribution.tendsto_norm_ofFun_one_map_inl_atTop`), whereas under the criterion they
converge to the pullback
({name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Basic")}`Distribution.tendsto_pullbackInl`).
Any value assigned to such a restriction is therefore a choice, a renormalization, not a limit of
these approximations.

## Main results

* {forward}`Distribution.exists_mem_waveFrontSet_ofFun_one_map_subtype_and_adjoint_fderiv_apply_eq_zero`,
  {forward}`Distribution.not_forall_adjoint_fderiv_apply_ne_zero_ofFun_one_map_subtype`: the surface
  measure of a proper subspace fails the pullback criterion along every map into it.
* {forward}`Distribution.waveFrontSet_ofFun_one_map_diagonal`: the wave front set of
  $`\delta(x - y)`.
* {forward}`Distribution.mem_waveFrontSet_ofFun_one_map_diagonal_and_adjoint_fderiv_apply_eq_zero`:
  $`\delta(x - y)` fails the pullback criterion along the diagonal map at every covector over the
  diagonal.
* {forward}`Distribution.tendsto_norm_ofFun_one_map_inl_atTop`: the approximations of the
  restriction of $`1 \otimes \delta_0` to $`E \times \{0\}` are unbounded.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.4 (the pullback criterion).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, arXiv:1409.7662v2, Proposition 5.1.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace WithLp
open scoped Distributions Topology RealInnerProductSpace ContDiff

namespace Distribution

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-! ### Maps into a subspace -/

section Subspace

variable [CompleteSpace E] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

/-- *The surface measure of a subspace fails the pullback criterion along maps into it.* Let
{lean}`V` be a proper subspace of {lean}`E'`, and {lean}`f` a map sending a neighbourhood of
{lean}`x` into {lean}`V`, with {lean}`f x` in the open set {lean}`Ω'`. Then some covector of the
wave front set of the surface measure of {lean}`V` on {lean}`Ω'` over {lean}`f x` lies in the normal
set of {lean}`f`: the transpose of $`Df(x)` sends it to $`0`. -/
theorem exists_mem_waveFrontSet_ofFun_one_map_subtype_and_adjoint_fderiv_apply_eq_zero
    {V : Submodule ℝ E'} (hV : V ≠ ⊤) {Ω' : Opens E'} {f : E → E'} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, f y ∈ V) (hx : f x ∈ Ω') :
    ∃ η, (f x, η) ∈ (ofFun Ω' 1 (volume.map ((↑) : V → E')) ⊤).waveFrontSet ∧
      (fderiv ℝ f x).adjoint η = 0 := by
  obtain ⟨η, hη, hη0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.orthogonal_eq_bot_iff.not.2 hV)
  refine ⟨η, ?_, TauCeti.adjoint_fderiv_apply_eq_zero_of_eventually_mem hf hη⟩
  rw [waveFrontSet_ofFun_one_map_subtype]
  exact ⟨⟨hx, hf.self_of_nhds⟩, hη, hη0⟩

/-- *The pullback criterion fails for the surface measure of a subspace.* For a proper subspace
{lean}`V` of {lean}`E'` and a map {lean}`f` sending a nonempty open set {lean}`Ω` into
$`V \cap \Omega'`, the wave front set of the surface measure of {lean}`V` on {lean}`Ω'` meets the
normal set of {lean}`f`: the hypothesis of
{name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.SmoothMap")}`Distribution.pullback`
fails. -/
theorem not_forall_adjoint_fderiv_apply_ne_zero_ofFun_one_map_subtype {V : Submodule ℝ E'}
    (hV : V ≠ ⊤) {Ω : Opens E} {Ω' : Opens E'} {f : E → E'} (hfΩ : MapsTo f Ω Ω')
    (hfV : MapsTo f Ω V) (hΩ : (Ω : Set E).Nonempty) :
    ¬ ∀ x ∈ Ω, ∀ η, (f x, η) ∈ (ofFun Ω' 1 (volume.map ((↑) : V → E')) ⊤).waveFrontSet →
      (fderiv ℝ f x).adjoint η ≠ 0 := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨η, hη, h0⟩ :=
    exists_mem_waveFrontSet_ofFun_one_map_subtype_and_adjoint_fderiv_apply_eq_zero hV
      (mem_of_superset (Ω.isOpen.mem_nhds hx) hfV) (hfΩ hx)
  exact fun h ↦ h x hx η hη h0

end Subspace

/-! ### The diagonal delta $`\delta(x - y)` -/

section Diagonal

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (WithLp 2 (E × E))] [BorelSpace (WithLp 2 (E × E))]

/-- *The wave front set of $`\delta(x - y)`.* The distribution
$`\varphi \mapsto \int \varphi(x, x) \, dx` on an open set {lean}`Ω` of $`E \times E`, carried by
the diagonal, is singular exactly at the points $`(x, x)` of the diagonal in {lean}`Ω`, and there
exactly in the nonzero directions $`(\eta, -\eta)`, conormal to the diagonal. -/
theorem waveFrontSet_ofFun_one_map_diagonal (Ω : Opens (WithLp 2 (E × E))) :
    (ofFun Ω 1 (volume.map fun x : E ↦ toLp 2 (x, x)) ⊤).waveFrontSet =
      {q | q.1 ∈ Ω ∧ q.1.fst = q.1.snd ∧ q.2 ≠ 0 ∧ q.2.snd = -q.2.fst} := by
  -- `δ(x - y)` is Lebesgue measure pushed forward along the injective linear map `x ↦ (x, x)`.
  rw [← coe_diagL2 ℝ E, waveFrontSet_ofFun_one_map_of_injective volume
    (fun x y h ↦ by simpa using congrArg WithLp.fst h) Ω]
  ext ⟨p, ζ⟩
  -- A point `q` of the diagonal is `diagL2 ℝ E q.fst`.
  have hq {q : WithLp 2 (E × E)} (hq : q.fst = q.snd) : diagL2 ℝ E q.fst = q :=
    diagL2_apply ℝ E _ ▸ ofLp_injective 2 (Prod.ext rfl hq)
  have hp : (∃ u, diagL2 ℝ E u = p) ↔ p.fst = p.snd :=
    ⟨fun ⟨u, hu⟩ ↦ by simp [← hu], fun h ↦ ⟨p.fst, hq h⟩⟩
  -- Pairing with the points `(u, u)` of the diagonal is orthogonality to the diagonal.
  have hζ : (∀ u, ⟪ζ, diagL2 ℝ E u⟫ = 0) ↔ ζ.snd = -ζ.fst := by
    rw [← mem_orthogonal_diagonal_iff (𝕜 := ℝ), Submodule.mem_orthogonal']
    exact ⟨fun h u hu ↦ hq (mem_diagonal_iff.1 hu) ▸ h u.fst, fun h u ↦ h _ (by simp)⟩
  simp only [mem_ofPred_eq, hp, hζ]

/-- *$`\delta(x - y)` fails the pullback criterion along the diagonal.* At every point $`(x, x)` of
the diagonal in {lean}`Ω` and for every $`\eta \ne 0`, the covector $`(\eta, -\eta)` lies in the
wave front set of $`\delta(x - y)`, and the transpose $`(\xi, \zeta) \mapsto \xi + \zeta` of the
derivative of the diagonal map $`x \mapsto (x, x)` sends it to $`0`. So the wave front set of
$`\delta(x - y)` meets the normal set of the diagonal map at every point of the diagonal, and the
hypothesis of
{name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.SmoothMap")}`Distribution.pullback`
fails. -/
theorem mem_waveFrontSet_ofFun_one_map_diagonal_and_adjoint_fderiv_apply_eq_zero
    {Ω : Opens (WithLp 2 (E × E))} {x : E} (hx : toLp 2 (x, x) ∈ Ω) {η : E} (hη : η ≠ 0) :
    (toLp 2 (x, x), toLp 2 (η, -η)) ∈
        (ofFun Ω 1 (volume.map fun x : E ↦ toLp 2 (x, x)) ⊤).waveFrontSet ∧
      (fderiv ℝ (fun x : E ↦ toLp 2 (x, x)) x).adjoint (toLp 2 (η, -η)) = 0 := by
  refine ⟨?_, TauCeti.adjoint_fderiv_apply_eq_zero_of_eventually_mem (V := diagonal 2 ℝ E)
    (Eventually.of_forall fun y ↦ WithLp.mem_diagonal_iff.2 rfl)
    (mem_orthogonal_diagonal_iff.2 rfl)⟩
  rw [waveFrontSet_ofFun_one_map_diagonal]
  exact ⟨hx, rfl, fun h ↦ hη (by simpa using congrArg WithLp.fst h), rfl⟩

end Diagonal

/-! ### Divergence of the approximations without the criterion -/

section Divergence

variable [FiniteDimensional ℝ E] {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace D] [BorelSpace D]
  [MeasurableSpace (WithLp 2 (E × D))] [BorelSpace (WithLp 2 (E × D))]

/-- *Without the wave front hypothesis the restriction to $`E \times \{0\}` need not exist.* Let
$`T` be the measure $`\varphi \mapsto \int \varphi(x, 0) \, dx` of $`E \times \{0\}`, that is
$`1 \otimes \delta_0`, on an open set {lean}`W` of $`E \times D` with {lean}`D` nontrivial. If
$`\int \psi \ne 0` and $`f(i)` are the test functions $`(x, y) \mapsto \psi x \rho i y` for
normalized bumps $`\rho i` centred at $`0` whose radii tend to zero, then
$`T(f(i)) = (\int \psi) \rho(i)(0)` is unbounded. So, unlike
{name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Basic")}`Distribution.tendsto_pullbackInl`
under the wave front hypothesis, these approximations of the restriction of $`T` to
$`E \times \{0\}` have no limit. Such families exist for every test function {lean}`ψ` on an open
set {lean}`U` with $`U \times \{0\} \subseteq W`
({name (scope := "TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Basic")}`Distribution.exists_seq_tensor_mollifier`).
-/
theorem tendsto_norm_ofFun_one_map_inl_atTop [Nontrivial D] {W : Opens (WithLp 2 (E × D))}
    {ψ : E → ℝ} (hψ : ∫ x, ψ x ≠ 0) {ι : Type*} {l : Filter ι} {σ : ι → ContDiffBump (0 : D)}
    (hσ : Tendsto (fun i ↦ (σ i).rOut) l (𝓝 0)) {f : ι → 𝓓(W, ℝ)}
    (hf : ∀ i p, f i p = ψ p.fst * (σ i).normed volume p.snd) :
    Tendsto (fun i ↦ ‖ofFun W (1 : WithLp 2 (E × D) → ℂ)
      (volume.map fun x : E ↦ toLp 2 (x, (0 : D))) ⊤ (f i)‖) l atTop := by
  set g : E → WithLp 2 (E × D) := fun x ↦ toLp 2 (x, 0)
  have hg : Topology.IsClosedEmbedding g :=
    (show LeftInverse WithLp.fst g from fun _ ↦ rfl).isClosedEmbedding
      (WithLp.continuous_fst 2 E D) (by fun_prop)
  have := Measure.isFiniteMeasureOnCompacts_map_of_isProperMap volume hg.isProperMap
  have hval (i : ι) : ‖ofFun W (1 : WithLp 2 (E × D) → ℂ) (volume.map g) ⊤ (f i)‖ =
      (σ i).normed volume 0 * |∫ x, ψ x| := by
    rw [ofFun_apply (f := 1) ((locallyIntegrable_const 1).locallyIntegrableOn _),
      hg.measurableEmbedding.integral_map]
    simp [g, hf, integral_complex_ofReal, integral_mul_const,
      abs_of_nonneg ((σ i).nonneg_normed 0), mul_comm]
  simp_rw [hval]
  exact (ContDiffBump.tendsto_normed_center_atTop volume hσ).atTop_mul_const (abs_pos.2 hψ)

end Divergence

end Distribution
