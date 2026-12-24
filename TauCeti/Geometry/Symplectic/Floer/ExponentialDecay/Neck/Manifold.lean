/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential decay along a long Floer neck in a symplectic chart of a manifold

Let $`\omega` be a nondegenerate two-form on a finite-dimensional manifold $`M`, such as a closed
symplectic manifold, and $`H : \mathbb{R} \to M \to \mathbb{R}` a Hamiltonian. A _neck_ is a finite
cylinder $`[a, b] \times [0, 1]` on which a solution $`u` of the Floer equation

$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0`,

for the cylindrical perturbation $`K = H_t dt`, stays close to a nondegenerate $`1`-periodic orbit.
Necks appear between the levels of a breaking sequence of Floer trajectories, along the ends of a
pair of pants that is about to break, and in the glued solutions near a broken one. For a symplectic
vector space target, {module}`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Neck` shows that
the energy on a neck concentrates exponentially at its two ends and that the neck converges
exponentially, in $`C^1` when its energy is small, to the stationary cylinder over the orbit towards
its middle, with constants that depend neither on the solution nor on the length of the neck. This
file transfers these estimates to a manifold target, for a neck near an orbit lying in a symplectic
chart.

The chart is a smooth partial diffeomorphism $`\varphi` from $`M` onto an open subset of a
finite-dimensional normed space $`V` (an inner product space for the small-energy theorems) with a
constant symplectic form $`\omega_0`, pulling $`\omega_0` back to $`\omega` at the points of a set
$`B` contained in the source of $`\varphi` containing the loops of the neck: a Darboux chart
({name (scope := "TauCeti.Geometry.Symplectic.Manifold.Darboux")}`TauCeti.SmoothTwoForm.IsSymplectic.exists_darbouxChart`)
has this property on its whole source. The Hamiltonian is read in the chart through a Hamiltonian
$`H'` on $`V` with $`H t = H' t \circ \varphi` near every point of $`B`, and the almost complex
structures through structures $`J'` on $`V` with $`d\varphi \circ J = J' \circ d\varphi`. By
{module}`TauCeti.Geometry.Symplectic.Floer.Chart`, the coordinate map $`\varphi \circ u` is then a
Floer solution in $`(V, \omega_0)` for $`H'` and $`J'` with the energy density of $`u`, so the
energy of $`u` over every part of the neck, an intrinsic quantity on $`M`, is that of
$`\varphi \circ u`. The orbit $`x` is an orbit of $`H'` in $`V`, and the closeness of $`u` to the
orbit is measured in the chart.

The five theorems of the vector-space file transfer, in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`. In each, the constants depend only on the chart data,
the orbit and the bounds on the almost complex structures, not on the solution or the length of the
neck, and $`E` is the energy of $`u` over $`[a, b] \times [0, 1]`.

* *The energy concentrates at the ends*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp)}`IsNondegenerate.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp`):
  if the coordinate loops are $`\delta`-close to $`x` on the neck, then for
  $`a \le s_1 \le s_2 \le b` the energy of $`u` over $`[s_1, s_2] \times [0, 1]` is at most
  $`4 E (\exp (-\kappa (b - s_2)) + \exp (-\kappa (s_1 - a)))`. The almost complex structures may
  depend on the domain point, with uniform taming constants in the chart.
* *Exponential $`C^0` convergence*
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_norm_sub_le_mul_exp_min)}`IsNondegenerate.exists_pos_forall_norm_sub_le_mul_exp_min`):
  if moreover $`\|\partial_s (\varphi \circ u)\| \le L`, then
  $`\|\varphi (u (s, t)) - x(t)\| \le (C (1 + \sqrt{E}) + L) \exp (-\kappa \min (s - a, b - s))`.

For a time-dependent family $`J_t(y)`, read in the chart through a $`C^2` family $`J'_t` near the
image of a compact set $`B` on which $`J_t` is tamed by $`\omega`, a neck of small energy
$`E \le \delta` with loops in $`B` decays in $`C^1` without any bound on its derivative being
assumed. Away from collars of a fixed width $`\rho` at the ends of the neck:

* $`\|\partial_s (\varphi \circ u)(s, t)\| \le C \sqrt{E} \exp (-\kappa \min (s - a, b - s))`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min)}`IsNondegenerate.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`);
* $`\|\varphi (u (s, t)) - x(t)\| \le C \exp (-\kappa \min (s - a, b - s))`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le)}`IsNondegenerate.exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le`);
* $`\|\varphi (u (s, t)) - x(t)\| + \|d(\varphi \circ u)(s, t) - dt \otimes X_{H'_t}(x(t))\| \le C \exp (-\kappa \min (s - a, b - s))`
  ({forward (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min)}`IsNondegenerate.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min`),
  where $`dt \otimes X_{H'_t}(x(t))` is the derivative of the stationary cylinder over $`x`.

These are the neck counterparts in a manifold of the end estimates of
{module -checked}`TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Manifold`. On a vector-space
target the $`C^1` neck estimate is the a priori input of the comparison between solutions near a
broken trajectory and pre-glued maps
({module -checked}`TauCeti.Geometry.Symplectic.Floer.Pregluing.APriori`); in a closed manifold it
controls, in a symplectic chart around the breaking orbit, the long necks of a sequence of solutions
that breaks.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on exponential decay at nondegenerate orbits and the
  compactness and gluing of Floer trajectories.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Chapter 4,
  on long cylinders of small energy in the bubbling analysis.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {B : Set M}

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : ℝ → V → ℝ} {x : ℝ → V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [IsManifold I (⊤ : ℕ∞) M] in
/-- The coordinate map of a $`C^k` map {lean}`u` on an open set
$`U \supseteq [a, b] \times \mathbb{R}`, whose loops on $`[a, b]` lie in {lean}`B ⊆ φ.source`, is
$`C^k` on the open set
$`U \cap u^{-1}(\operatorname{source}(\varphi)) \supseteq [a, b] \times \mathbb{R}`. -/
private theorem isOpen_and_contDiffOn_comp_and_subset {k : WithTop ℕ∞}
    (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞)) (hk : k ≤ (⊤ : ℕ∞)) {u : ℝ × ℝ → M}
    {U : Set (ℝ × ℝ)} {a b : ℝ} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I k u U)
    (hab : Icc a b ×ˢ univ ⊆ U) (huB : ∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) (hBφ : B ⊆ φ.source) :
    IsOpen (U ∩ u ⁻¹' φ.source) ∧ ContDiffOn ℝ k (φ ∘ u) (U ∩ u ⁻¹' φ.source) ∧
      Icc a b ×ˢ univ ⊆ U ∩ u ⁻¹' φ.source :=
  ⟨hu.continuousOn.isOpen_inter_preimage hU φ.open_source,
    φ.contDiffOn_comp_of_contMDiffOn hk (hu.mono inter_subset_left) fun _ hz ↦ hz.2,
    fun z hz ↦ ⟨hab hz, hBφ (huB z.1 hz.1 z.2)⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The energy of {lean}`u` over $`[a, b] \times [0, 1]` is the energy of its coordinate map when
the two energy densities agree there. -/
private theorem setIntegral_floerEnergyDensity_comp {u : ℝ × ℝ → M} {φ : M → V} (a b : ℝ)
    (h : ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1,
      ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) :
    ∫ z in Icc a b ×ˢ Icc 0 1, ω₀.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) (φ ∘ u) z =
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z :=
  setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) h

/-- *The energy on a neck in a symplectic chart concentrates at its ends.* Let {lean}`φ` be a smooth
partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V`, pulling the symplectic form
{lean}`ω₀` back to the nondegenerate form {lean}`ω` at the points of {lean}`B ⊆ φ.source`, and let
{lean}`H'` be a $`C^2` Hamiltonian on {lean}`V` with $`H t = H' t \circ \varphi` near every point of
{lean}`B`. Let {lean}`x` be an orbit of the Hamiltonian vector field of {lean}`H'` with
{lean}`x 1 = x 0` which is nondegenerate: the propagator of $`\zeta' = dX_{H'_t}(x(t)) \zeta` has no
nonzero fixed vector at time $`1`. Let $`c > 0` and {lean}`M'` be tameness constants. Then there are
$`\delta > 0` and $`\kappa > 0`, depending only on these data, with the following property. Let $`u`
be $`C^2` on an open set containing $`[a, b] \times \mathbb{R}`, with loops $`u(s, \cdot)` in
{lean}`B` and $`u(s, 1) = u(s, 0)` for $`s \in [a, b]`, solving the Floer equation
$`\partial_s u + J (\partial_t u - X_{H_t}(u)) = 0` on $`[a, b] \times [0, 1]` for structures
$`J(z)` whose readings $`J'(z)` in the chart, $`d\varphi \circ J(z) = J'(z) \circ d\varphi`, satisfy
$`c \|v\|^2 \le \omega_0(v, J'(z) v)` and $`\|J' z v\| \le M' \|v\|` there, and $`\delta`-close to
{lean}`x` in the chart there: $`\|\varphi (u (s, t)) - x(t)\| \le \delta`. Then for
$`a \le s_1 \le s_2 \le b` the energy of $`u` over $`[s_1, s_2] \times [0, 1]` is at most
$`4 E (\exp (-\kappa (b - s_2)) + \exp (-\kappa (s_1 - a)))`, where {lean}`E` is the energy of $`u`
over $`[a, b] \times [0, 1]`. -/
theorem exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 2 (uncurry H'))
    (hBφ : B ⊆ φ.source)
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) (c M' : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ κ > 0, ∀ {u : ℝ × ℝ → M}
      {J : ℝ × ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
      {J' : ℝ × ℝ → AlmostComplexStructure V} {U : Set (ℝ × ℝ)} {a b : ℝ},
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) → (∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1,
        IsComplexLinearMap (J z (u z)) (J' z) (mvfderiv I φ (u z)).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω₀ v (J' z v)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, ‖J' z v‖ ≤ M' * ‖v‖) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      ∀ ⦃s₁ s₂ : ℝ⦄, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
        ∫ z in Icc s₁ s₂ ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤
          4 * (∫ z in Icc a b ×ˢ Icc 0 1,
            ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) *
            (Real.exp (-(κ * (b - s₂))) + Real.exp (-(κ * (s₁ - a)))) := by
  obtain ⟨δ, hδ, κ, hκ, hdecay⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp
      (ω := ω₀) hH' hx hx1 hnd c M' hc
  refine ⟨δ, hδ, κ, hκ, fun {u J J' U a b} hU hu hab huB hper hJJ' hJc hJM hfloer hclose
    s₁ s₂ h₁ h₁₂ h₂ ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hω.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn (n := 2) φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  have h := hdecay (u := φ ∘ u) (J := J') hU' hcd hsub (fun s hs ↦ congrArg φ (hper s hs)) hJc
    hJM (fun z hz ↦ (hchart z hz).2 (hJJ' z hz) (hfloer z hz)) hclose h₁ h₁₂ h₂
  rwa [setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1,
    setIntegral_floerEnergyDensity_comp s₁ s₂ fun z hz ↦
      (hchart z ⟨⟨h₁.trans hz.1.1, hz.1.2.trans h₂⟩, hz.2⟩).1] at h

/-- *The loops on a neck in a symplectic chart converge to the orbit exponentially.* Under the
hypotheses of
{name}`IsNondegenerate.exists_pos_forall_setIntegral_floerEnergyDensity_le_mul_exp_add_exp`, there
are $`\delta > 0`, $`\kappa > 0` and $`C`, depending only on the chart data, {lean}`x`, {lean}`c`
and {lean}`M'`, with the following property. Let $`u` be a $`C^2` solution of the Floer equation on
$`[a, b] \times [0, 1]` which is $`\delta`-close to {lean}`x` in the chart there, under the
hypotheses of that theorem, and suppose that $`\|\partial_s (\varphi \circ u)\| \le L` there. Then
for $`s \in [a, b]` and $`t \in [0, 1]`

$`\|\varphi (u (s, t)) - x(t)\| \le (C (1 + \sqrt{E}) + L) \exp (-\kappa \min (s - a, b - s))`,

where {lean}`E` is the energy of $`u` over $`[a, b] \times [0, 1]`. -/
theorem exists_pos_forall_norm_sub_le_mul_exp_min
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 2 (uncurry H'))
    (hBφ : B ⊆ φ.source)
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) (c M' : ℝ) (hc : 0 < c) :
    ∃ δ > 0, ∃ κ > 0, ∃ C, ∀ {u : ℝ × ℝ → M}
      {J : ℝ × ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
      {J' : ℝ × ℝ → AlmostComplexStructure V} {U : Set (ℝ × ℝ)} {a b L : ℝ},
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) → (∀ s ∈ Icc a b, u (s, 1) = u (s, 0)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1,
        IsComplexLinearMap (J z (u z)) (J' z) (mvfderiv I φ (u z)).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, c * ‖v‖ ^ 2 ≤ ω₀ v (J' z v)) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ∀ v, ‖J' z v‖ ≤ M' * ‖v‖) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖fderiv ℝ (φ ∘ u) z (1, 0)‖ ≤ L) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (u (s, t)) - x t‖ ≤
        (C * (1 + √(∫ z in Icc a b ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)) + L) *
          Real.exp (-(κ * min (s - a) (b - s))) := by
  obtain ⟨δ, hδ, κ, hκ, C, hloop⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min
      (ω := ω₀) hH' hx hx1 hnd c M' hc
  refine ⟨δ, hδ, κ, hκ, C, fun {u J J' U a b L} hU hu hab huB hper hJJ' hJc hJM hfloer hclose
    hL s hs t ht ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hω.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn (n := 2) φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  have h := hloop (u := φ ∘ u) (J := J') hU' hcd hsub (fun s hs ↦ congrArg φ (hper s hs)) hJc
    hJM (fun z hz ↦ (hchart z hz).2 (hJJ' z hz) (hfloer z hz)) hclose hL s hs t ht
  rwa [setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1] at h

end NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω₀ : SymplecticForm V} {H' : ℝ → V → ℝ}
  {J : ℝ → (y : M) → AlmostComplexStructure (TangentSpace I y)}
  {J' : ℝ → V → AlmostComplexStructure V} {W : Set (ℝ × V)} {x : ℝ → V}

/-- *$`\partial_s` of a neck in a symplectic chart decays exponentially towards its middle.* Let
{lean}`φ` be a smooth partial diffeomorphism from {lean}`M` onto an open subset of {lean}`V`,
pulling the symplectic form {lean}`ω₀` back to the nondegenerate form {lean}`ω` at the points of a
compact set {lean}`B ⊆ φ.source`. Let {lean}`H'` be a $`C^3`, $`1`-periodic Hamiltonian on {lean}`V`
with $`H t = H' t \circ \varphi` near every point of {lean}`B`, and let $`J'_t(y)` be a
$`1`-periodic family of almost complex structures on {lean}`V`, $`C^2` on an open set
$`W \subseteq \mathbb{R} \times V` containing $`\mathbb{R} \times \varphi(B)`, which reads {lean}`J`
in the chart: $`d\varphi_y \circ J_t(y) = J'_t(\varphi(y)) \circ d\varphi_y` for $`y \in B`, with
$`J_t(y)` tamed by {lean}`ω` there. Let {lean}`x` be a nondegenerate orbit of the Hamiltonian vector
field of {lean}`H'` with {lean}`x 1 = x 0`. Then there are $`\delta > 0`, $`\rho > 0`, $`\kappa > 0`
and $`C`, depending only on these data, with the following property. Let $`u` be $`C^3` on an open
set containing $`[a, b] \times \mathbb{R}`, with $`1`-periodic loops $`t \mapsto u(s, t)` in
{lean}`B` for $`s \in [a, b]`, solving the Floer equation
$`\partial_s u + J_t(u) (\partial_t u - X_{H_t}(u)) = 0` on $`[a, b] \times [0, 1]`, $`\delta`-close
to {lean}`x` in the chart there, and of energy $`E \le \delta` over $`[a, b] \times [0, 1]`. Then
for $`s \in [a + \rho, b - \rho]` and every $`t`

$`\|\partial_s(\varphi \circ u)(s, t)\| \le C \sqrt{E} \exp (-\kappa \min (s - a, b - s))`. -/
theorem exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 3 (uncurry H'))
    (hH'per : Periodic H' 1)
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (J t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hB : IsCompact B) (hBφ : B ⊆ φ.source) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (J t y))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃a b : ℝ⦄,
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, Periodic (fun t ↦ u (s, t)) 1) → (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t, ‖fderiv ℝ (φ ∘ u) (s, t) (1, 0)‖ ≤
        C * √(∫ z in Icc a b ×ˢ Icc 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) *
          Real.exp (-(κ * min (s - a) (b - s))) := by
  -- In the chart, `φ(B)` is compact and `J'` is tamed by `ω₀` over `ℝ × φ(B)`.
  have hK := hB.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono hBφ)
  have hJ't : ∀ t, ∀ y ∈ φ '' B, ω₀.Tames (J' t y) := fun t _ ↦
    hω.tames_of_mem_image φ hφ (hJJ' t) hBφ (hJt t)
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hderiv⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min
      (ω := ω₀) hH' hH'per hW hJ' hJ'per hK hBW hJ't hx hx1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, C, fun u U a b hU hu hab hper huB hfloer hclose hE s hs t ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hω.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn (n := 3) φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  have hEq := setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1
  have h := hderiv hU' hcd hsub (fun s hs t ↦ congrArg φ (hper s hs t))
    (fun s hs t ↦ ⟨u (s, t), huB s hs t, rfl⟩)
    (fun z hz ↦ (hchart z hz).2 (hJJ' z.2 _ (huB z.1 hz.1 z.2)) (hfloer z hz)) hclose
    (hEq.trans_le hE) s hs t
  rwa [hEq] at h

/-- *On a neck of small energy in a symplectic chart the loops converge to the orbit exponentially.*
Under the hypotheses of
{name}`IsNondegenerate.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`, there
are $`\delta > 0`, $`\rho > 0`, $`\kappa > 0` and $`C`, depending only on the chart data, {lean}`J`
and {lean}`x`, with the following property. Let $`u` be a $`C^3` solution of the Floer equation on
$`[a, b] \times [0, 1]`, with $`1`-periodic loops in {lean}`B`, which is $`\delta`-close to
{lean}`x` in the chart there and has energy at most $`\delta` over $`[a, b] \times [0, 1]`. Then for
$`s \in [a + \rho, b - \rho]` and $`t \in [0, 1]`

$`\|\varphi (u (s, t)) - x(t)\| \le C \exp (-\kappa \min (s - a, b - s))`.

No bound on the derivative of $`u` is assumed: the small energy of the neck supplies one away from
its ends. -/
theorem exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 3 (uncurry H'))
    (hH'per : Periodic H' 1)
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (J t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hB : IsCompact B) (hBφ : B ⊆ φ.source) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (J t y))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃a b : ℝ⦄,
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, Periodic (fun t ↦ u (s, t)) 1) → (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t ∈ Icc (0 : ℝ) 1,
        ‖φ (u (s, t)) - x t‖ ≤ C * Real.exp (-(κ * min (s - a) (b - s))) := by
  -- In the chart, `φ(B)` is compact and `J'` is tamed by `ω₀` over `ℝ × φ(B)`.
  have hK := hB.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono hBφ)
  have hJ't : ∀ t, ∀ y ∈ φ '' B, ω₀.Tames (J' t y) := fun t _ ↦
    hω.tames_of_mem_image φ hφ (hJJ' t) hBφ (hJt t)
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hloop⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_norm_sub_le_mul_exp_min_of_setIntegral_le
      (ω := ω₀) hH' hH'per hW hJ' hJ'per hK hBW hJ't hx hx1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, C, fun u U a b hU hu hab hper huB hfloer hclose hE ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hω.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn (n := 3) φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  exact hloop hU' hcd hsub (fun s hs t ↦ congrArg φ (hper s hs t))
    (fun s hs t ↦ ⟨u (s, t), huB s hs t, rfl⟩)
    (fun z hz ↦ (hchart z hz).2 (hJJ' z.2 _ (huB z.1 hz.1 z.2)) (hfloer z hz)) hclose
    ((setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1).trans_le hE)

/-- *A neck of small energy in a symplectic chart converges to the orbit exponentially in $`C^1`.*
Under the hypotheses of
{name}`IsNondegenerate.exists_pos_forall_norm_fderiv_apply_one_zero_le_mul_sqrt_mul_exp_min`, there
are $`\delta > 0`, $`\rho > 0`, $`\kappa > 0` and $`C`, depending only on the chart data, {lean}`J`
and {lean}`x`, with the following property. Let $`u` be a $`C^3` solution of the Floer equation on
$`[a, b] \times [0, 1]`, with $`1`-periodic loops in {lean}`B`, which is $`\delta`-close to
{lean}`x` in the chart there and has energy at most $`\delta` over $`[a, b] \times [0, 1]`. Then for
$`s \in [a + \rho, b - \rho]` and $`t \in [0, 1]`

$`\|\varphi (u (s, t)) - x(t)\| + \|d(\varphi \circ u)(s, t) - dt \otimes X_{H'_t}(x(t))\| \le C \exp (-\kappa \min (s - a, b - s))`,

where $`dt \otimes X_{H'_t}(x(t))`, the map $`(\sigma, \tau) \mapsto \tau X_{H'_t}(x(t))`, is the
derivative of the stationary cylinder $`(s, t) \mapsto x(t)`. This is the neck counterpart of
{name (scope := "TauCeti.Geometry.Symplectic.Floer.ExponentialDecay.Manifold")}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`
at a cylindrical end, with constants that do not depend on the solution or the length of the neck.
-/
theorem exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min
    (hω : ω.IsNondegenerate) (φ : PartialDiffeomorph I 𝓘(ℝ, V) M V (⊤ : ℕ∞))
    (hφ : ∀ y ∈ B, ∀ v w : TangentSpace I y,
      ω.eval₂ y v w = ω₀ (mvfderiv I φ y v) (mvfderiv I φ y w))
    (hHH' : ∀ t, ∀ y ∈ B, H t =ᶠ[𝓝 y] H' t ∘ φ) (hH' : ContDiff ℝ 3 (uncurry H'))
    (hH'per : Periodic H' 1)
    (hJJ' : ∀ t, ∀ y ∈ B, IsComplexLinearMap (J t y) (J' t (φ y)) (mvfderiv I φ y).toLinearMap)
    (hW : IsOpen W)
    (hJ' : ContDiffOn ℝ 2 (fun p : ℝ × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) W)
    (hJ'per : Periodic J' 1) (hB : IsCompact B) (hBφ : B ⊆ φ.source) (hBW : univ ×ˢ (φ '' B) ⊆ W)
    (hJt : ∀ t, ∀ y ∈ B, (hω.symplecticFormAt y).Tames (J t y))
    (hx : ∀ t, HasDerivAt x (ω₀.hamiltonianVectorField (H' t) (x t)) t) (hx1 : x 1 = x 0)
    (hnd : ∀ v,
      dysonSeriesLeft (fun t ↦ fderiv ℝ (ω₀.hamiltonianVectorField (H' t)) (x t)) 1 v = v →
        v = 0) :
    ∃ δ > 0, ∃ ρ > 0, ∃ κ > 0, ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄ ⦃U : Set (ℝ × ℝ)⦄ ⦃a b : ℝ⦄,
      IsOpen U → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u U → Icc a b ×ˢ univ ⊆ U →
      (∀ s ∈ Icc a b, Periodic (fun t ↦ u (s, t)) 1) → (∀ s ∈ Icc a b, ∀ t, u (s, t) ∈ B) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap) →
      (∀ z ∈ Icc a b ×ˢ Icc 0 1, ‖φ (u z) - x z.2‖ ≤ δ) →
      ∫ z in Icc a b ×ˢ Icc 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ δ →
      ∀ s ∈ Icc (a + ρ) (b - ρ), ∀ t ∈ Icc (0 : ℝ) 1, ‖φ (u (s, t)) - x t‖ +
        ‖fderiv ℝ (φ ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω₀.hamiltonianVectorField (H' t) (x t))‖ ≤
          C * Real.exp (-(κ * min (s - a) (b - s))) := by
  -- In the chart, `φ(B)` is compact and `J'` is tamed by `ω₀` over `ℝ × φ(B)`.
  have hK := hB.image_of_continuousOn (φ.contMDiffOn.continuousOn.mono hBφ)
  have hJ't : ∀ t, ∀ y ∈ φ '' B, ω₀.Tames (J' t y) := fun t _ ↦
    hω.tames_of_mem_image φ hφ (hJJ' t) hBφ (hJt t)
  obtain ⟨δ, hδ, ρ, hρ, κ, hκ, C, hC1⟩ :=
    TauCeti.SymplecticForm.exists_pos_forall_norm_sub_add_norm_fderiv_sub_smulRight_le_mul_exp_min
      (ω := ω₀) hH' hH'per hW hJ' hJ'per hK hBW hJ't hx hx1 hnd
  refine ⟨δ, hδ, ρ, hρ, κ, hκ, C, fun u U a b hU hu hab hper huB hfloer hclose hE ↦ ?_⟩
  obtain ⟨hU', hcd, hsub⟩ :=
    isOpen_and_contDiffOn_comp_and_subset φ (WithTop.coe_le_coe.2 le_top) hU hu hab huB hBφ
  have hchart (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    hω.floerEnergyDensity_comp_and_isComplexLinearMap_of_contMDiffOn (n := 3) φ (by simp) hφ hHH'
      (hH'.of_le (by norm_num)) hBφ hU hu (hab ⟨hz.1, mem_univ _⟩) (huB z.1 hz.1 z.2)
  exact hC1 hU' hcd hsub (fun s hs t ↦ congrArg φ (hper s hs t))
    (fun s hs t ↦ ⟨u (s, t), huB s hs t, rfl⟩)
    (fun z hz ↦ (hchart z hz).2 (hJJ' z.2 _ (huB z.1 hz.1 z.2)) (hfloer z hz)) hclose
    ((setIntegral_floerEnergyDensity_comp a b fun z hz ↦ (hchart z hz).1).trans_le hE)

end TauCeti.SmoothTwoForm.IsNondegenerate

end
