/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential convergence at a nondegenerate end in a symplectic chart of a manifold

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M`, such as a closed
symplectic manifold, $`H : \mathbb{R} \to M \to \mathbb{R}` a $`1`-periodic Hamiltonian and $`u` a
solution of the Floer equation

$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0`

on the half-cylinder $`s > a`, with $`1`-periodic loops and finite energy, for the cylindrical
perturbation $`K = H_t dt`. On a manifold the loops of such a half-cylinder converge to a
$`1`-periodic orbit along a sequence $`s_n \to \infty`, and along the whole end at isolated orbits
({module -checked}`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Manifold`). This file shows that,
near a nondegenerate orbit lying in a symplectic chart, the convergence is exponentially fast, in
$`C^1`, as it is for a symplectic vector space target
({module}`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay`).

The chart is a smooth partial diffeomorphism $`\varphi` from $`M` onto an open subset of a
finite-dimensional normed space $`V` (an inner product space for the $`C^1` theorem) with a constant
symplectic form $`\omega_0`, pulling $`\omega_0` back to $`\omega` at the points of a set
$`B \subseteq \operatorname{source}(\varphi)` containing the end of $`u`: a Darboux chart
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Darboux")}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart`)
has this property on its whole source. The Hamiltonian is read in the chart through a Hamiltonian
$`H'` on $`V` with $`H t = H' t \circ \varphi` near every point of $`B`, and the almost complex
structures through structures $`J'` on $`V` with $`d\varphi \circ J = J' \circ d\varphi`. By
{module}`TauCeti.Geometry.Symplectic.Floer.Chart`, the coordinate map $`\varphi \circ u` is then a
Floer half-cylinder in $`(V, \omega_0)` for $`H'` and $`J'`, with the energy density of $`u`, and
$`J'` is tamed by $`\omega_0` where $`J` is tamed by $`\omega`. The three main theorems of the
vector-space file transfer, in the namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`:

* *Exponential decay of the energy*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp)}`IsNondegenerate.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp`):
  if the coordinate loops $`\varphi \circ u(s, \cdot)` converge uniformly to a nondegenerate
  $`1`-periodic orbit $`x` of $`H'`, the Floer energy of $`u` over $`[s, \infty) \times [0, 1]`, an
  intrinsic quantity on $`M`, is eventually at most $`C \exp(-\kappa s)`. The almost complex
  structures may depend on the domain point, with uniform taming constants in the chart.
* *Exponential $`C^0` convergence*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_le_exp)}`IsNondegenerate.exists_pos_eventually_norm_sub_le_exp`):
  if moreover $`\partial_s (\varphi \circ u)` is bounded, eventually
  $`\|\varphi (u (s, t)) - x t\| \le C \exp (-\kappa s)`.
* *Exponential $`C^1` convergence at isolated nondegenerate orbits*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp)}`IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`):
  for a cylindrical end, $`J = J_t(u)` with $`J'_t(y)` of class $`C^2` and $`1`-periodic, whose end
  stays in a compact set $`B` on which the $`1`-periodic orbits of $`H'` are isolated and
  nondegenerate, the coordinate loops converge to one such orbit $`x`, and

  $`\|\varphi (u (s, t)) - x t\| + \|d(\varphi \circ u)(s, t) - dt \otimes X_{H'_t}(x t)\| \le C \exp (-\kappa s)`

  eventually, where $`dt \otimes X_{H'_t}(x t)` is the derivative of the stationary cylinder over
  $`x`. No bound on the derivative of $`u` and no convergence of the loops is assumed.

The $`C^1` estimate in the chart is the asymptotic input of pre-gluing a Floer cylinder at a
nondegenerate orbit (in {module -checked}`TauCeti.Geometry.Symplectic.Floer.Pregluing`,
{name (scope := "TauCeti.Geometry.Symplectic.Floer.Pregluing")}`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglue_le_of_floerOperator_eq_zero`,
applied to the coordinate maps), and the condition under which the end lies in the exponentially
weighted function spaces of its linearized operator.

When the Hamiltonian $`H'` is smooth, any such exponential $`C^1` estimate, for an end in any
parametrisation which eventually lies in a compact set
$`B \subseteq \operatorname{source}(\varphi)`, has a smooth limit orbit in $`\varphi(B)`, hence in
the target of $`\varphi`, and the end eventually lies in the source of $`\varphi`
({forward}`TauCeti.SymplecticForm.contDiff_and_forall_eventually_norm_sub_add_norm_sub_le_of_le_exp`).
The ends of Floer pairs of pants and of PSS planes use this to supply the $`C^1` end hypotheses of
their energy identities at cap classes.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the exponential decay of finite-energy Floer trajectories
  at nondegenerate orbits.
* J. Robbin and D. Salamon, _Asymptotic behaviour of holomorphic strips_, Ann. Inst. H. Poincaré
  Anal. Non Linéaire 18 (2001), 573–612.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {u : ℝ × ℝ → M} {B : Set M}
  {a : ℝ}

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : ℝ → V → ℝ} {x : ℝ → V}

omit [FiniteDimensional ℝ E] in
/-- The energy of {lean}`u` over a measurable subset of the half-cylinder $`s > a` is the energy of
its coordinate map. -/
private theorem setLIntegral_floerEnergyDensity_comp {φ : M → V} {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S)
    (hSa : ∀ z ∈ S, a < z.1)
    (h : ∀ z : ℝ × ℝ, a < z.1 →
      ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) :
    ∫⁻ z in S, ENNReal.ofReal
        (ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z) =
      ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) :=
  setLIntegral_congr_fun hS fun z hz ↦ by rw [h z (hSa z hz)]

/-- The coordinate map $`\varphi \circ u` of a map {lean}`u` of finite energy on the half-cylinder
$`s > a`, with values in {lean}`B ⊆ φ.source`, has finite energy there. -/
private theorem setLIntegral_floerEnergyDensity_comp_ne_top (hω : ω.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 1 (uncurry H'))
    (hBφ : B ⊆ φ.source) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I n u (Ioi a ×ˢ univ))
    (huB : ∀ s, a < s → ∀ t, u (s, t) ∈ B)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z) ≠ ⊤ := by
  rwa [setLIntegral_floerEnergyDensity_comp (measurableSet_Ioi.prod measurableSet_Icc)
    (fun z hz ↦ hz.1) fun z hz ↦
      (hω.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn φ hn hφ hHH' hH' hBφ
        (isOpen_Ioi.prod isOpen_univ) hu ⟨hz, mem_univ _⟩ (huB z.1 hz z.2)).1]

/-- *Exponential decay of the energy at a nondegenerate end in a symplectic chart.* Let {lean}`φ` be
a smooth partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V`, pulling the
symplectic form {lean}`ω₀` back to the nondegenerate form {lean}`ω` at the points of
{lean}`B ⊆ φ.source`, and let {lean}`H'` be a $`C^2` Hamiltonian on {lean}`V` with
$`H t = H' t \circ \varphi` near every point of {lean}`B`. Let {lean}`u` be a $`C^2` solution of the
Floer equation $`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on the half-cylinder $`s > a`,
with $`1`-periodic loops in {lean}`B` and finite energy, for structures $`J(z)` whose readings
$`J'(z)` in the chart, $`d\varphi \circ J(z) = J'(z) \circ d\varphi`, satisfy
$`c \|v\|^2 \le \omega_0(v, J'(z) v)` and $`\|J' z v\| \le M' \|v\|` with $`c > 0`. Suppose that the
coordinate loops $`\varphi \circ u(s, \cdot)` converge uniformly as $`s \to \infty` to a
$`1`-periodic orbit {lean}`x` of {lean}`H'` which is nondegenerate: the propagator of
$`\zeta' = dX_{H'_t}(x(t)) \zeta` has no nonzero fixed vector at time $`1`. Then the energy of
{lean}`u` over $`[s, \infty) \times [0, 1]` is eventually at most $`C \exp(-\kappa s)`, for some
$`\kappa > 0`. -/
theorem exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp (hω : ω.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {J : ℝ × ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    {J' : ℝ × ℝ → AlmostComplexStructure V} {c M' : ℝ}
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 2 (uncurry H'))
    (hBφ : B ⊆ φ.source) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1) (huB : ∀ s, a < s → ∀ t, u (s, t) ∈ B)
    (hJJ' : ∀ z ∈ Ioi a ×ˢ Icc 0 1,
      IsComplexLinearMap (J z (u z)) (J' z) (mvfderiv I φ (u z)).toLinearMap)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω₀ v (J' z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J' z v‖ ≤ M' * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0)
    (hux : TendstoUniformly (fun s t ↦ φ (u (s, t))) x atTop) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∫⁻ z in Ici s ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        ENNReal.ofReal (C * Real.exp (-(κ * s))) := by
  have hH'1 : ContDiff ℝ 1 (uncurry H') := hH'.of_le (by norm_num)
  have hchart (z : ℝ × ℝ) (hz : a < z.1) :=
    hω.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn (n := 2) φ (by simp) hφ hHH'
      hH'1 hBφ (isOpen_Ioi.prod isOpen_univ) hu ⟨hz, mem_univ _⟩ (huB z.1 hz z.2)
  obtain ⟨κ, hκ, C, hdecay⟩ :=
    TauCeti.SymplecticForm.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp
      (ω := ω₀) (u := φ ∘ u) (J := J') hH'
      (φ.contDiffOn_comp_of_contMDiffOn (WithTop.coe_le_coe.2 le_top) hu fun z hz ↦
        hBφ (huB z.1 hz.1 z.2))
    (fun s hs t ↦ congrArg φ (hper s hs t)) hc hJc hJM
    (fun z hz ↦ (hchart z hz.1).2 (hJJ' z hz) (hfloer z hz))
    (setLIntegral_floerEnergyDensity_comp_ne_top hω φ (by simp) hφ hHH' hH'1 hBφ hu huB hE)
    hxper hx hnd hux
  refine ⟨κ, hκ, C, (hdecay.and (eventually_gt_atTop a)).mono fun s ⟨hs, hsa⟩ ↦ ?_⟩
  rwa [setLIntegral_floerEnergyDensity_comp (measurableSet_Ici.prod measurableSet_Icc)
    (fun z hz ↦ hsa.trans_le hz.1) fun z hz ↦ (hchart z hz).1] at hs

/-- *Exponential convergence at a nondegenerate end in a symplectic chart.* Under the hypotheses of
the energy decay
{name}`IsNondegenerate.exists_pos_eventually_setLIntegral_floerEnergyDensity_Ici_le_exp`, suppose
moreover that $`\partial_s (\varphi \circ u)` is bounded by {lean}`L` on the half-cylinder. Then the
coordinate loops $`\varphi \circ u(s, \cdot)` converge to the nondegenerate orbit {lean}`x`
exponentially fast: for some $`\kappa > 0` and $`C`, eventually
$`\|\varphi (u (s, t)) - x(t)\| \le C \exp (-\kappa s)` for every $`t`. -/
theorem exists_pos_eventually_norm_sub_le_exp (hω : ω.IsNondegenerate)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {J : ℝ × ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    {J' : ℝ × ℝ → AlmostComplexStructure V} {c M' L : ℝ}
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 2 (uncurry H'))
    (hBφ : B ⊆ φ.source) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1) (huB : ∀ s, a < s → ∀ t, u (s, t) ∈ B)
    (hJJ' : ∀ z ∈ Ioi a ×ˢ Icc 0 1,
      IsComplexLinearMap (J z (u z)) (J' z) (mvfderiv I φ (u z)).toLinearMap)
    (hc : 0 < c) (hJc : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω₀ v (J' z v))
    (hJM : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ∀ v, ‖J' z v‖ ≤ M' * ‖v‖)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hL : ∀ z ∈ Ioi a ×ˢ Icc 0 1, ‖fderiv ℝ (φ ∘ u) z (1, 0)‖ ≤ L)
    (hxper : Periodic x 1) (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0)
    (hux : TendstoUniformly (fun s t ↦ φ (u (s, t))) x atTop) :
    ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t, ‖φ (u (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)) := by
  have hH'1 : ContDiff ℝ 1 (uncurry H') := hH'.of_le (by norm_num)
  exact TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_le_exp
    (ω := ω₀) (u := φ ∘ u) (J := J') hH'
    (φ.contDiffOn_comp_of_contMDiffOn (WithTop.coe_le_coe.2 le_top) hu fun z hz ↦
      hBφ (huB z.1 hz.1 z.2))
    (fun s hs t ↦ congrArg φ (hper s hs t)) hc hJc hJM
    (fun z hz ↦ (hω.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn (n := 2) φ
      (by simp) hφ hHH' hH'1 hBφ (isOpen_Ioi.prod isOpen_univ) hu ⟨hz.1, mem_univ _⟩
      (huB z.1 hz.1 z.2)).2 (hJJ' z hz) (hfloer z hz))
    (setLIntegral_floerEnergyDensity_comp_ne_top hω φ (by simp) hφ hHH' hH'1 hBφ hu huB hE)
    hL hxper hx hnd hux

end NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : ℝ → V → ℝ}

/-- *Exponential $`C^1` convergence at isolated nondegenerate orbits in a symplectic chart.* Let
{lean}`φ` be a smooth partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V`,
pulling the symplectic form {lean}`ω₀` back to the nondegenerate form {lean}`ω` at the points of a
compact set {lean}`B ⊆ φ.source`. Let {lean}`H'` be a $`C^3`, $`1`-periodic Hamiltonian on {lean}`V`
with $`H t = H' t \circ \varphi` near every point of {lean}`B`, and let $`J'_t(y)` be a
$`1`-periodic family of almost complex structures on {lean}`V`, $`C^2` on an open set
$`W \subseteq \mathbb{R} \times V` containing $`\mathbb{R} \times \varphi(B)`, which reads {lean}`J`
in the chart: $`d\varphi_y \circ J_t(y) = J'_t(\varphi(y)) \circ d\varphi_y` for $`y \in B`, with
$`J_t(y)` tamed by {lean}`ω` there. Let {lean}`u` be a $`C^3` solution of the Floer equation
$`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0` on the half-cylinder $`s > a`, with
$`1`-periodic loops in {lean}`B` and finite energy. Suppose that every $`1`-periodic orbit of
{lean}`H'` in $`\varphi(B)` is isolated and nondegenerate. Then the coordinate loops
$`\varphi \circ u(s, \cdot)` converge to a $`1`-periodic orbit $`x` of {lean}`H'`, exponentially
fast in $`C^1`: for some $`\kappa > 0` and $`C`, eventually

$`\|\varphi (u (s, t)) - x(t)\| + \|d(\varphi \circ u)(s, t) - dt \otimes X_{H'_t}(x(t))\| \le C \exp (-\kappa s)`
for every $`t`. -/
theorem exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    {J : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
    {J' : ℝ → V → AlmostComplexStructure V} {W : Set (ℝ × V)}
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 3 (uncurry H'))
    (hH'per : Periodic H' 1)
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (J t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hB : IsCompact B) (hBφ : B ⊆ φ.source) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (J t y))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Ioi a ×ˢ univ))
    (hper : ∀ s, a < s → Periodic (fun t ↦ u (s, t)) 1) (huB : ∀ s, a < s → ∀ t, u (s, t) ∈ B)
    (hfloer : ∀ z ∈ Ioi a ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Ioi a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤)
    (hiso : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      ∃ ε > 0, ∀ y : ℝ → V, Periodic y 1 →
        (∀ t, HasDerivAt y (ω₀.hamiltonianVectorField (H' t) (y t)) t) →
        dist (y 0) (x 0) < ε → y = x)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) → (∀ t, x t ∈ φ '' B) →
      ∀ v, dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) :
    ∃ x : ℝ → V, Periodic x 1 ∧ (∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) ∧
      ∃ κ > 0, ∃ C, ∀ᶠ s in atTop, ∀ t,
        ‖φ (u (s, t)) - x t‖ + ‖fderiv ℝ (φ ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω₀.hamiltonianVectorField (H' t) (x t))‖ ≤
            C * Real.exp (-(κ * s)) := by
  have hH'1 : ContDiff ℝ 1 (uncurry H') := hH'.of_le (by norm_num)
  -- In the chart, `J'` is tamed by `ω₀` over `ℝ × φ(B)`.
  have hJ't : ∀ t, ∀ y ∈ φ '' B, ω₀.Tames (J' t y) := fun t _ ↦
    hω.tames_of_mem_image φ hφ (hJJ' t) hBφ (hJt t)
  exact TauCeti.SymplecticForm.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp
    (ω := ω₀) (u := φ ∘ u) hH' hH'per hW hJ' hJ'per
    (hB.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono hBφ)) hBW hJ't
    (φ.contDiffOn_comp_of_contMDiffOn (WithTop.coe_le_coe.2 le_top) hu fun z hz ↦
      hBφ (huB z.1 hz.1 z.2))
    (fun s hs t ↦ congrArg φ (hper s hs t))
    (fun s hs t ↦ ⟨u (s, t), huB s hs t, rfl⟩)
    (fun z hz ↦ (hω.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn (n := 3) φ
      (by simp) hφ hHH' hH'1 hBφ (isOpen_Ioi.prod isOpen_univ) hu ⟨hz.1, mem_univ _⟩
      (huB z.1 hz.1 z.2)).2 (hJJ' z.2 _ (huB z.1 hz.1 z.2)) (hfloer z hz))
    (setLIntegral_floerEnergyDensity_comp_ne_top hω φ (by simp) hφ hHH' hH'1 hBφ hu huB hE)
    hiso hnd

end TauCeti.SmoothTwoForm.IsNondegenerate

namespace TauCeti.SymplecticForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *An end with exponential $`C^1` decay in a chart has a smooth limit in the chart.* Let {lean}`φ`
be a smooth partial diffeomorphism from {lean}`M` to {lean}`V`, {lean}`B ⊆ φ.source` a compact set,
and {lean}`y` an orbit of a smooth Hamiltonian {lean}`H'` on {lean}`V` for the symplectic form
{lean}`ω`. Let $`f(s, t)` be an end in {lean}`M` which eventually lies in {lean}`B`, and $`D(s, t)`
a family of derivatives, such that eventually

$`\|\varphi(f(s, t)) - y(t)\| + \|D(s, t) - dt \otimes X_{H'_t}(y(t))\| \le C \exp (-\kappa s)`

for every $`t`, with $`\kappa > 0`. Then {lean}`y` is smooth and lies in $`\varphi(B)`, hence in the
target of {lean}`φ`, the end eventually lies in the source of {lean}`φ`, and for every
$`\varepsilon > 0`, eventually
$`\|\varphi(f(s, t)) - y(t)\| + \|D(s, t) - dt \otimes y'(t)\| \le \varepsilon` for every $`t`. This
turns the exponential decay of the end of a Floer map at a nondegenerate orbit into the $`C^1` end
hypotheses of the energy identities at cap classes, whatever the parametrisation {lean}`f` of the
end. -/
theorem contDiff_and_forall_eventually_norm_sub_add_norm_sub_le_of_le_exp (ω : SymplecticForm V)
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) {B : Set M} (hB : IsCompact B)
    (hBφ : B ⊆ φ.source) {H' : ℝ → V → ℝ}
    (hH' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H')) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H' t) (y t)) t) {f : ℝ × ℝ → M}
    (hfB : ∀ᶠ s in atTop, ∀ t, f (s, t) ∈ B) {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V} {κ C : ℝ}
    (hκ : 0 < κ)
    (hdecay : ∀ᶠ s in atTop, ∀ t, ‖φ (f (s, t)) - y t‖ +
      ‖D (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H' t) (y t))‖ ≤ C * Real.exp (-(κ * s))) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y ∧ (∀ t, y t ∈ φ '' B) ∧ (∀ t, y t ∈ φ.target) ∧
      (∀ᶠ s in atTop, ∀ t, f (s, t) ∈ φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (f (s, t)) - y t‖ +
        ‖D (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ ε := by
  -- The bound `C exp (-κ s)` tends to `0`.
  have hexp := Real.tendsto_const_mul_exp_neg_mul_atTop C hκ
  have hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖φ (f (s, t)) - y t‖ +
      ‖D (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv y t)‖ ≤ ε := fun ε hε ↦ by
    filter_upwards [hdecay, (tendsto_order.1 hexp).2 ε hε] with s hs hsε t
    rw [(hy t).deriv]
    exact (hs t).trans hsε.le
  -- The orbit lies in the compact, hence closed, image `φ(B)`, inside the target of `φ`.
  have hclosed : IsClosed (φ '' B) :=
    (hB.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono hBφ)).isClosed
  have hyB : ∀ t, y t ∈ φ '' B := fun t ↦ by
    refine hclosed.mem_of_tendsto (b := atTop) (f := fun s ↦ φ (f (s, t))) ?_
      (hfB.mono fun s hs ↦ mem_image_of_mem φ (hs t))
    refine Metric.tendsto_nhds.2 fun ε hε ↦ (hconv (ε / 2) (half_pos hε)).mono fun s hs ↦ ?_
    rw [dist_eq_norm]
    linarith [hs t, norm_nonneg (D (s, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv y t))]
  have hyC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y := by
    simpa using ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤) (by simpa using hH') hy
  refine ⟨hyC, hyB, fun t ↦ ?_, hfB.mono fun s hs t ↦ hBφ (hs t), hconv⟩
  obtain ⟨x, hx, hxy⟩ := hyB t
  exact hxy ▸ φ.map_source (hBφ hx)

end TauCeti.SymplecticForm

end
