/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cutoff
public import TauCeti.Geometry.Symplectic.Floer.Neck
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The cutoff and neck-stretching family of Hamiltonian perturbations

The comparison between the pair-of-pants product and the quantum product deforms the unperturbed
(pseudoholomorphic) problem on a sphere into broken Floer configurations through a one-parameter
family of perturbation data $`K_R`, $`R \ge 0`. For $`0 \le R \le 1` the perturbation is switched
on, $`K_R = \rho(R) K`, by a cutoff $`\rho` with $`\rho(R) = R` near $`0` and $`\rho = 1` near $`1`.
For $`R \ge 1` a cylindrical neck of length $`L(R)` is inserted, where $`L` vanishes near $`1` and
$`L(R) = R - 1` for large $`R`. Both phases are one formula,

$`K_R = \rho(R) K \circ (\sigma_{L(R)} \times id)`,

with $`\sigma_L` given by {name}`TauCeti.Floer.neckCollapse` at $`c` and $`L`, the neck-collapsing
map at the line $`s = c` ({forward}`TauCeti.Floer.cutoffNeckFamily`). On the collar where
$`\rho = 1` and $`L = 0` the family is constant, equal to $`K`, so the two phases fit together
smoothly.

The endpoint $`R = 0` is the zero perturbation, and as $`R \to \infty` the neck becomes arbitrarily
long. Compactness for this family needs an energy bound that is uniform in $`R`. Let $`\omega` be a
smooth two-form on a manifold, such as a closed symplectic manifold. If $`K` is cylindrical near the
line $`s = c` ($`K_s = 0` and $`K_t` independent of $`s` there), then for every $`R` with
$`\rho(R) \in [0, 1]` and $`L(R) \ge 0` the integrated curvature of $`K_R` over the stretched
rectangle is at most $`\int (|R_K| + |\{K_s, K_t\}| / 4)` over the original rectangle. This combines
the bound for scaled perturbations
({name}`TauCeti.SmoothTwoForm.abs_hamiltonianCurvature_const_mul_le`) with the vanishing of
curvature along a cylindrical neck
({name}`TauCeti.SmoothTwoForm.integral_abs_hamiltonianCurvature_neckStretch_le`). For a
nondegenerate form the energy identity then shows that the Floer energy differs from its topological
part by at most the same constant, given the integrability hypotheses of the energy identity on a
manifold. A symplectic vector space is the case of the constant form
{name}`TauCeti.SymplecticForm.constSmooth`, and there the energy estimate needs no integrability
hypotheses.

The file also fixes one choice of $`\rho` and $`L`: {forward}`TauCeti.Floer.comparisonCutoff` and
{forward}`TauCeti.Floer.comparisonNeckLength`, built from {name}`Real.smoothTransition`.

The neck cannot be switched on at $`R = 1` with constant speed. For $`L(R) = \max(R - 1, 0)` and a
cutoff $`\rho` differentiable and nonzero at $`R = 1`, the family is not differentiable in $`R` at
$`R = 1` at each point $`(s, t)` beyond the neck where $`\sigma \mapsto K(\sigma, t)` has nonzero
derivative at $`s - L(1)`: there the family is $`\rho(R) K(s - L(R), t)`, and $`L` has derivative
$`0` from the left and $`1` from the right
({forward}`TauCeti.Floer.not_differentiableAt_cutoffNeckFamily_max_sub_one`). More generally, a
corner of the neck length at $`R_0` is a corner of the family at such points beyond the neck,
whenever $`\rho` is differentiable at $`R_0` with $`\rho(R_0) \ne 0`
({forward}`TauCeti.Floer.not_differentiableAt_cutoffNeckFamily_of_hasDerivWithinAt`).

The domain here is a coordinate rectangle with a single neck: this is the model near one neck. The
matching almost complex structures are in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.ComparisonFamily.AlmostComplex`, and the family
on the sphere with three necks is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Capped")}`TauCeti.Floer.cappedComparisonPerturbation`.

## Main definitions

* {forward_lean}`TauCeti.Floer.cutoffNeckFamily ρ L c K R`: the datum
  $`\rho(R) K \circ (\sigma_{L(R)} \times id)`.
* {forward}`TauCeti.Floer.comparisonCutoff`: the cutoff $`\rho(R) = R + (1 - R) \beta(3R - 1)`.
* {forward}`TauCeti.Floer.comparisonNeckLength`: the neck length $`L(R) = (R - 1) \beta(2R - 3)`.

## Main results

* {forward}`TauCeti.Floer.contMDiff_cutoffNeckFamily`: the family is smooth jointly in $`R`, the
  domain point and the point of a manifold target;
  {forward}`TauCeti.Floer.contDiff_cutoffNeckFamily` is the vector-space case.
* {forward}`TauCeti.Floer.cutoffNeckFamily_comparison_zero`,
  {forward}`TauCeti.Floer.cutoffNeckFamily_comparison_of_mem_Icc`,
  {forward}`TauCeti.Floer.cutoffNeckFamily_comparison_of_two_le`: for the chosen $`\rho` and $`L`,
  the family is the zero perturbation at $`R = 0`, equals $`K` on the collar $`2/3 \le R \le 3/2`,
  and has a neck of length $`R - 1` for $`R \ge 2`.
* {forward}`TauCeti.Floer.not_differentiableAt_cutoffNeckFamily_max_sub_one`: for a cutoff
  differentiable and nonzero at $`1`, the neck length {forward_lean}`max (R - 1) 0` gives a family
  that is not differentiable in $`R` at $`R = 1` at points beyond the neck where
  $`\sigma \mapsto K(\sigma, t)` has nonzero derivative.
* {forward}`TauCeti.SmoothTwoForm.hamiltonianCurvature_cutoffNeckFamily`: the curvature of $`K_R`.
* {forward}`TauCeti.SmoothTwoForm.integral_abs_hamiltonianCurvature_cutoffNeckFamily_le`: the
  integrated curvature bound, uniform over the family.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.abs_integral_floerEnergyDensity_cutoffNeckFamily_sub_le`:
  the resulting energy estimate, uniform over the family.
* {forward}`TauCeti.SymplecticForm.hamiltonianCurvature_cutoffNeckFamily`,
  {forward}`TauCeti.SymplecticForm.integral_abs_hamiltonianCurvature_cutoffNeckFamily_le`,
  {forward}`TauCeti.SymplecticForm.abs_integral_floerEnergyDensity_cutoffNeckFamily_sub_le`: the
  same for a symplectic vector space.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on
  the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1, on the
  curvature of Hamiltonian perturbations and the resulting energy bounds.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti

namespace Floer

section Choice

open Real

/-- The cutoff $`\rho(R) = R + (1 - R) \beta(3R - 1)`, with
{forward_lean}`β = Real.smoothTransition`, which switches on a perturbation: $`\rho(R) = R` for
$`R \le 1/3` and $`\rho(R) = 1` for $`R \ge 2/3`. -/
noncomputable def comparisonCutoff (R : ℝ) : ℝ :=
  R + (1 - R) * smoothTransition (3 * R - 1)

theorem comparisonCutoff_def (R : ℝ) :
    comparisonCutoff R = R + (1 - R) * smoothTransition (3 * R - 1) :=
  (rfl)

theorem comparisonCutoff_of_le {R : ℝ} (hR : R ≤ 1 / 3) : comparisonCutoff R = R := by
  rw [comparisonCutoff_def, smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem comparisonCutoff_of_ge {R : ℝ} (hR : 2 / 3 ≤ R) : comparisonCutoff R = 1 := by
  rw [comparisonCutoff_def, smoothTransition.one_of_one_le (by linarith)]
  ring

@[simp]
theorem comparisonCutoff_zero : comparisonCutoff 0 = 0 :=
  comparisonCutoff_of_le (by norm_num)

/-- The cutoff takes values in $`[0, 1]` for $`R \ge 0`. -/
theorem comparisonCutoff_mem_Icc {R : ℝ} (hR : 0 ≤ R) : comparisonCutoff R ∈ Icc (0 : ℝ) 1 := by
  rcases le_total (2 / 3) R with h | h
  · rw [comparisonCutoff_of_ge h]
    exact ⟨zero_le_one, le_rfl⟩
  · have h₀ := smoothTransition.nonneg (3 * R - 1)
    have h₁ := smoothTransition.le_one (3 * R - 1)
    rw [comparisonCutoff_def]
    constructor <;> nlinarith

/-- The cutoff has absolute value at most $`1` for $`R \ge -1`: it is {lean}`R` itself on
$`[-1, 0]`. -/
theorem abs_comparisonCutoff_le_one {R : ℝ} (hR : -1 ≤ R) : |comparisonCutoff R| ≤ 1 := by
  rcases le_total 0 R with h | h
  · obtain ⟨h₀, h₁⟩ := comparisonCutoff_mem_Icc h
    exact abs_le.2 ⟨by linarith, h₁⟩
  · rw [comparisonCutoff_of_le (by linarith)]
    exact abs_le.2 ⟨hR, by linarith⟩

theorem contDiff_comparisonCutoff {n : ℕ∞} : ContDiff ℝ n comparisonCutoff :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The neck length $`L(R) = (R - 1) \beta(2R - 3)`, with {forward_lean}`β = Real.smoothTransition`:
it vanishes for $`R \le 3/2` and equals $`R - 1` for $`R \ge 2`. -/
noncomputable def comparisonNeckLength (R : ℝ) : ℝ :=
  (R - 1) * smoothTransition (2 * R - 3)

theorem comparisonNeckLength_def (R : ℝ) :
    comparisonNeckLength R = (R - 1) * smoothTransition (2 * R - 3) :=
  (rfl)

theorem comparisonNeckLength_of_le {R : ℝ} (hR : R ≤ 3 / 2) : comparisonNeckLength R = 0 := by
  rw [comparisonNeckLength_def, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem comparisonNeckLength_of_ge {R : ℝ} (hR : 2 ≤ R) : comparisonNeckLength R = R - 1 := by
  rw [comparisonNeckLength_def, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem comparisonNeckLength_nonneg (R : ℝ) : 0 ≤ comparisonNeckLength R := by
  rcases le_total R (3 / 2) with h | h
  · rw [comparisonNeckLength_of_le h]
  · exact mul_nonneg (by linarith) (smoothTransition.nonneg _)

/-- The neck length is at most {lean}`max (R - 1) 0`: it vanishes for $`R \le 3/2`, and is at most
$`R - 1` beyond. -/
theorem comparisonNeckLength_le_max (R : ℝ) : comparisonNeckLength R ≤ max (R - 1) 0 := by
  rcases le_total R (3 / 2) with h | h
  · rw [comparisonNeckLength_of_le h]
    exact le_max_right _ _
  · rw [comparisonNeckLength_def]
    exact (mul_le_of_le_one_right (by linarith) (smoothTransition.le_one _)).trans
      (le_max_left _ _)

theorem contDiff_comparisonNeckLength {n : ℕ∞} : ContDiff ℝ n comparisonNeckLength :=
  (contDiff_id.sub contDiff_const).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

end Choice

section Family

variable {X : Type*} {ρ L : ℝ → ℝ} {c R : ℝ}

/-- The one-parameter family $`K_R = \rho(R) K \circ (\sigma_{L(R)} \times id)`: the datum {lean}`K`
scaled by $`\rho(R)`, with a neck of length $`L(R)` inserted at the line $`s = c`
({name}`TauCeti.Floer.neckStretch`). -/
def cutoffNeckFamily (ρ L : ℝ → ℝ) (c : ℝ) (K : ℝ × ℝ → X → ℝ) (R : ℝ) (z : ℝ × ℝ) (x : X) :
    ℝ :=
  ρ R * neckStretch c (L R) K z x

@[simp]
theorem cutoffNeckFamily_apply (K : ℝ × ℝ → X → ℝ) (z : ℝ × ℝ) (x : X) :
    cutoffNeckFamily ρ L c K R z x = ρ R * K (neckCollapse c (L R) z.1, z.2) x := by
  rw [cutoffNeckFamily, neckStretch_apply]

/-- Each member of the family is the scaled datum $`\rho(R) K` with a neck inserted. -/
theorem cutoffNeckFamily_eq_neckStretch (K : ℝ × ℝ → X → ℝ) :
    cutoffNeckFamily ρ L c K R = neckStretch c (L R) fun w y ↦ ρ R * K w y := by
  funext z x
  rw [cutoffNeckFamily_apply, neckStretch_apply]

/-- Where the cutoff vanishes, the family is the zero perturbation. -/
theorem cutoffNeckFamily_of_cutoff_eq_zero (K : ℝ × ℝ → X → ℝ) (h : ρ R = 0) :
    cutoffNeckFamily ρ L c K R = 0 := by
  funext z x
  simp [h]

/-- Where the neck length vanishes, the family is the scaled datum $`\rho(R) K`. -/
theorem cutoffNeckFamily_of_neckLength_eq_zero (K : ℝ × ℝ → X → ℝ) (h : L R = 0) :
    cutoffNeckFamily ρ L c K R = fun w y ↦ ρ R * K w y := by
  rw [cutoffNeckFamily_eq_neckStretch, h, neckStretch_zero]

/-- Where the cutoff is $`1`, the family is the datum {lean}`K` with a neck of length $`L(R)`. -/
theorem cutoffNeckFamily_of_cutoff_eq_one (K : ℝ × ℝ → X → ℝ) (h : ρ R = 1) :
    cutoffNeckFamily ρ L c K R = neckStretch c (L R) K := by
  funext z x
  simp [h]

/-- Beyond the neck, at $`(s, t)` with $`c \le s` and $`c + L(R) < s`, the family is the datum
{lean}`K` scaled by $`\rho(R)` and translated back by the neck length: $`\rho(R) K(s - L(R), t)`. -/
theorem cutoffNeckFamily_of_add_lt {K : ℝ × ℝ → X → ℝ} {x : X} {s t : ℝ} (hc : c ≤ s)
    (hs : c + L R < s) :
    cutoffNeckFamily ρ L c K R (s, t) x = ρ R * K (s - L R, t) x := by
  rw [cutoffNeckFamily_apply, neckCollapse_def, min_eq_right hc, max_eq_left (by linarith)]
  congr 3
  ring

/-- *Smoothness of the family, for a manifold target.* For smooth {lean}`ρ` and $`L \ge 0`, and a
smooth datum {lean}`K` on the product of the domain with a manifold {lean}`M` which is independent
of $`s` near the line $`s = c`, the family is smooth jointly in the parameter $`R`, the domain point
and the point of {lean}`M`. -/
theorem contMDiff_cutoffNeckFamily {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : WithTop ℕ∞} (hρ : ContDiff ℝ n ρ) (hL : ContDiff ℝ n L) (hL₀ : ∀ R, 0 ≤ L R)
    {K : ℝ × ℝ → M → ℝ} (hK : ∀ᶠ s in 𝓝 c, ∀ t, K (s, t) = K (c, t))
    (hKd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) n (uncurry K)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod I)) 𝓘(ℝ) n
      fun q : ℝ × (ℝ × ℝ) × M ↦ cutoffNeckFamily ρ L c K q.1 q.2.1 q.2.2 :=
  (hρ.contMDiff.comp contMDiff_fst).smul (contMDiff_neckStretch_family hL hL₀ hK hKd)

/-- *Smoothness of the family.* For smooth {lean}`ρ` and $`L \ge 0`, and a smooth datum {lean}`K`
which is independent of $`s` near the line $`s = c`, the family is smooth jointly in the parameter
$`R`, the domain point and the target point. -/
theorem contDiff_cutoffNeckFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (hρ : ContDiff ℝ n ρ) (hL : ContDiff ℝ n L) (hL₀ : ∀ R, 0 ≤ L R)
    {K : ℝ × ℝ → E → ℝ} (hK : ∀ᶠ s in 𝓝 c, ∀ t, K (s, t) = K (c, t))
    (hKd : ContDiff ℝ n (uncurry K)) :
    ContDiff ℝ n fun q : ℝ × (ℝ × ℝ) × E ↦ cutoffNeckFamily ρ L c K q.1 q.2.1 q.2.2 :=
  (hρ.comp contDiff_fst).mul (contDiff_neckStretch_family hL hL₀ hK hKd)

/-- For the chosen cutoff and neck length, the family starts at the zero perturbation. -/
@[simp]
theorem cutoffNeckFamily_comparison_zero (K : ℝ × ℝ → X → ℝ) :
    cutoffNeckFamily comparisonCutoff comparisonNeckLength c K 0 = 0 :=
  cutoffNeckFamily_of_cutoff_eq_zero K comparisonCutoff_zero

/-- For the chosen cutoff and neck length, the family is constant, equal to {lean}`K`, on the collar
$`2/3 \le R \le 3/2` joining the cutoff phase to the neck-stretching phase. -/
theorem cutoffNeckFamily_comparison_of_mem_Icc (K : ℝ × ℝ → X → ℝ)
    (hR : R ∈ Icc (2 / 3 : ℝ) (3 / 2)) :
    cutoffNeckFamily comparisonCutoff comparisonNeckLength c K R = K := by
  rw [cutoffNeckFamily_of_cutoff_eq_one K (comparisonCutoff_of_ge hR.1),
    comparisonNeckLength_of_le hR.2, neckStretch_zero]

/-- For the chosen cutoff and neck length, for $`R \ge 2` the family is {lean}`K` with a neck of
length $`R - 1`. -/
theorem cutoffNeckFamily_comparison_of_two_le (K : ℝ × ℝ → X → ℝ) (hR : 2 ≤ R) :
    cutoffNeckFamily comparisonCutoff comparisonNeckLength c K R = neckStretch c (R - 1) K := by
  rw [cutoffNeckFamily_of_cutoff_eq_one K (comparisonCutoff_of_ge (by linarith)),
    comparisonNeckLength_of_ge hR]

/-- A datum that is independent of $`s` near the line $`s = c` stays so after scaling. -/
private theorem eventually_const_mul_eq {Y : Type*} {K : ℝ × ℝ → Y → ℝ} (r : ℝ)
    (hK : ∀ᶠ s in 𝓝 c, ∀ t, K (s, t) = K (c, t)) :
    ∀ᶠ s in 𝓝 c, ∀ t, (fun y ↦ r * K (s, t) y) = fun y ↦ r * K (c, t) y := by
  filter_upwards [hK] with s hs t
  rw [hs t]

/-- A datum that vanishes near the line $`s = c` stays so after scaling. -/
private theorem eventually_const_mul_eq_zero {Y : Type*} {K : ℝ × ℝ → Y → ℝ} (r : ℝ)
    (hK : ∀ᶠ s in 𝓝 c, ∀ t, K (s, t) = 0) :
    ∀ᶠ s in 𝓝 c, ∀ t, (fun y ↦ r * K (s, t) y) = 0 := by
  filter_upwards [hK] with s hs t
  funext y
  simp [hs t]

end Family

section Corner

variable {X : Type*} {ρ L : ℝ → ℝ} {K : ℝ × ℝ → X → ℝ} {x : X} {c s t a b d R₀ : ℝ}

/-- *A corner of the neck length is a corner of the family.* Let the neck length {lean}`L` have left
derivative {lean}`a` and right derivative $`b \ne a` at {lean}`R₀`, let the cutoff {lean}`ρ` be
differentiable at {lean}`R₀` with $`\rho(R_0) \ne 0`, and let $`(s, t)` lie beyond the neck,
$`c \le s` and $`c + L(R_0) < s`, at a point where $`\sigma \mapsto K(\sigma, t)` at the target
point {lean}`x` has nonzero derivative {lean}`d` at $`s - L(R_0)`. Then the family at $`(s, t)` and
{lean}`x` is not differentiable in $`R` at {lean}`R₀`: the one-sided derivatives of
$`R \mapsto K(s - L(R), t)` at {lean}`R₀` are {lean}`-d * a` and {lean}`-d * b`. -/
theorem not_differentiableAt_cutoffNeckFamily_of_hasDerivWithinAt
    (hρ : DifferentiableAt ℝ ρ R₀) (hρ₀ : ρ R₀ ≠ 0) (hLl : HasDerivWithinAt L a (Iic R₀) R₀)
    (hLr : HasDerivWithinAt L b (Ici R₀) R₀) (hab : a ≠ b) (hc : c ≤ s) (hs : c + L R₀ < s)
    (hK : HasDerivAt (fun σ ↦ K (σ, t) x) d (s - L R₀)) (hd : d ≠ 0) :
    ¬ DifferentiableAt ℝ (fun R ↦ cutoffNeckFamily ρ L c K R (s, t) x) R₀ := by
  intro hf
  have hLc : ContinuousAt L R₀ :=
    continuousAt_iff_continuous_left_right.2 ⟨hLl.continuousWithinAt, hLr.continuousWithinAt⟩
  -- Near `R₀` the point stays beyond the neck and the cutoff stays nonzero, so dividing the
  -- family by the cutoff leaves the translated datum `K(s - L(R), t)`, differentiable at `R₀`.
  have hφ : DifferentiableAt ℝ (fun R ↦ K (s - L R, t) x) R₀ := by
    refine (hf.div hρ hρ₀).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_const.add hLc).eventually_lt continuousAt_const hs,
      hρ.continuousAt.eventually_ne hρ₀] with R hR hR₀
    rw [Pi.div_apply, cutoffNeckFamily_of_add_lt hc hR, mul_div_cancel_left₀ _ hR₀]
  -- Its one-sided derivatives are given by the chain rule, and they must agree.
  have hl := hK.comp_hasDerivWithinAt R₀ ((hasDerivWithinAt_const R₀ (Iic R₀) s).sub hLl)
  have hr := hK.comp_hasDerivWithinAt R₀ ((hasDerivWithinAt_const R₀ (Ici R₀) s).sub hLr)
  have el := (uniqueDiffWithinAt_Iic R₀).eq_deriv _ hφ.hasDerivAt.hasDerivWithinAt hl
  have er := (uniqueDiffWithinAt_Ici R₀).eq_deriv _ hφ.hasDerivAt.hasDerivWithinAt hr
  exact hab (by linarith [mul_left_cancel₀ hd (el.symm.trans er)])

/-- *The neck length $`R - 1` for all $`R \ge 1` is excluded.* If the neck is switched on at
$`R = 1` with constant speed, $`L(R) = \max(R - 1, 0)`, then for every cutoff {lean}`ρ`
differentiable at $`1` with $`\rho(1) \ne 0`, such as {name}`TauCeti.Floer.comparisonCutoff`, which
is $`1` near $`1`, the family is not differentiable in $`R` at $`R = 1` at every point $`(s, t)`
with $`c < s` at which $`\sigma \mapsto K(\sigma, t)` has nonzero derivative at {lean}`s`: the neck
length has derivative $`0` from the left and $`1` from the right. The neck length
{name}`TauCeti.Floer.comparisonNeckLength`, which vanishes near $`1` and is $`R - 1` only for
$`R \ge 2`, gives a smooth family instead for a smooth {lean}`K` independent of {lean}`s` near
$`s = c` ({name}`TauCeti.Floer.contDiff_cutoffNeckFamily`). -/
theorem not_differentiableAt_cutoffNeckFamily_max_sub_one (hρ : DifferentiableAt ℝ ρ 1)
    (hρ₁ : ρ 1 ≠ 0) (hs : c < s) (hK : HasDerivAt (fun σ ↦ K (σ, t) x) d s) (hd : d ≠ 0) :
    ¬ DifferentiableAt ℝ (fun R ↦ cutoffNeckFamily ρ (fun R ↦ max (R - 1) 0) c K R (s, t) x) 1 :=
  not_differentiableAt_cutoffNeckFamily_of_hasDerivWithinAt hρ hρ₁
    ((hasDerivWithinAt_const 1 (Iic 1) 0).congr
      (fun R hR ↦ max_eq_right (by linarith [mem_Iic.1 hR])) (by norm_num))
    ((((hasDerivAt_id (1 : ℝ)).sub_const 1).hasDerivWithinAt (s := Ici 1)).congr
      (fun R hR ↦ max_eq_left (by linarith [mem_Ici.1 hR])) (by norm_num))
    zero_ne_one hs.le (by norm_num [hs]) (by simpa using hK) hd

end Corner

end Floer

/-! ### Manifold targets -/

namespace SmoothTwoForm

open Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {Ks Kt : ℝ × ℝ → M → ℝ} {ρ L : ℝ → ℝ} {c R : ℝ}

/-- *Curvature of the family.* For a smooth two-form on a manifold, if the datum is independent of
$`s` near the line $`s = c` and $`L(R) \ge 0`, the curvature of $`K_R` at {lean}`z` is the curvature
of the scaled datum $`\rho(R) K` at $`(\sigma s, t)`, namely
$`\rho(R) R_K + (\rho(R) - \rho(R)^2) \{K_s, K_t\}` there. -/
theorem hamiltonianCurvature_cutoffNeckFamily (ω : SmoothTwoForm I M) (hL : 0 ≤ L R)
    (hKs : ∀ᶠ s in 𝓝 c, ∀ t, Ks (s, t) = Ks (c, t))
    (hKt : ∀ᶠ s in 𝓝 c, ∀ t, Kt (s, t) = Kt (c, t)) (z : ℝ × ℝ) (x : M) :
    ω.hamiltonianCurvature (cutoffNeckFamily ρ L c Ks R) (cutoffNeckFamily ρ L c Kt R) z x =
      ρ R * ω.hamiltonianCurvature Ks Kt (neckCollapse c (L R) z.1, z.2) x +
        (ρ R - ρ R ^ 2) * ω.poissonBracket (Ks (neckCollapse c (L R) z.1, z.2))
          (Kt (neckCollapse c (L R) z.1, z.2)) x := by
  rw [cutoffNeckFamily_eq_neckStretch, cutoffNeckFamily_eq_neckStretch,
    ω.hamiltonianCurvature_neckStretch hL (eventually_const_mul_eq _ hKs)
      (eventually_const_mul_eq _ hKt), hamiltonianCurvature_const_mul]

/-- *Uniform curvature bound for the family.* Let {lean}`ω` be a smooth two-form on a manifold, let
$`K` be cylindrical near the line $`s = c`, that is $`K_s = 0` and $`K_t` independent of $`s` there,
and let {lean}`M₀` bound $`|R_K| + |\{K_s, K_t\}| / 4` pointwise over the rectangle
$`[a_1, b_1] \times [a_2, b_2]` containing that line. Then for every {lean}`R` with
$`\rho(R) \in [0, 1]` and $`L(R) \ge 0`, and every map {lean}`u`, the integrated curvature of $`K_R`
along {lean}`u` over the stretched rectangle $`[a_1, b_1 + L(R)] \times [a_2, b_2]` is at most
$`\int M_0` over the original rectangle. -/
theorem integral_abs_hamiltonianCurvature_cutoffNeckFamily_le (ω : SmoothTwoForm I M)
    (hρ : ρ R ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L R) (hKs : ∀ᶠ s in 𝓝 c, ∀ t, Ks (s, t) = 0)
    (hKt : ∀ᶠ s in 𝓝 c, ∀ t, Kt (s, t) = Kt (c, t)) (u : ℝ × ℝ → M) {M₀ : ℝ × ℝ → ℝ}
    {a b : ℝ × ℝ} (hac : a.1 ≤ c) (hcb : c ≤ b.1)
    (hM : ∀ z ∈ Icc a b, ∀ x,
      |ω.hamiltonianCurvature Ks Kt z x| + |ω.poissonBracket (Ks z) (Kt z) x| / 4 ≤ M₀ z)
    (hMi : IntegrableOn M₀ (Icc a b)) :
    ∫ z in Icc a (b.1 + L R, b.2),
        |ω.hamiltonianCurvature (cutoffNeckFamily ρ L c Ks R) (cutoffNeckFamily ρ L c Kt R) z
          (u z)| ≤
      ∫ z in Icc a b, M₀ z := by
  rw [cutoffNeckFamily_eq_neckStretch, cutoffNeckFamily_eq_neckStretch]
  exact ω.integral_abs_hamiltonianCurvature_neckStretch_le hL (eventually_const_mul_eq_zero _ hKs)
    (eventually_const_mul_eq _ hKt) u hac hcb
    (fun z hz x ↦ (ω.abs_hamiltonianCurvature_const_mul_le hρ z x).trans (hM z hz x)) hMi

/-- *Uniform energy estimate for the family.* Let {lean}`ω` be a nondegenerate two-form on a
manifold. Under the hypotheses of {name}`integral_abs_hamiltonianCurvature_cutoffNeckFamily_le`, for
$`C^1` data $`K` and a map {lean}`u` that is $`C^1` near the stretched rectangle, and if the energy
density and the curvature of $`K_R` along {lean}`u` are integrable over the stretched rectangle, the
Floer energy of {lean}`u` for $`K_R` differs from its symplectic area plus the boundary integral of
the pulled-back one-form $`K_R(u)` by at most $`\int M_0` over the original rectangle, for every
{lean}`R` with $`\rho(R) \in [0, 1]` and $`L(R) \ge 0`. -/
theorem IsNondegenerate.abs_integral_floerEnergyDensity_cutoffNeckFamily_sub_le
    [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} (hω : ω.IsNondegenerate)
    (hρ : ρ R ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L R) (hKs : ∀ᶠ s in 𝓝 c, ∀ t, Ks (s, t) = 0)
    (hKt : ∀ᶠ s in 𝓝 c, ∀ t, Kt (s, t) = Kt (c, t))
    (hKsd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKtd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt)) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) {M₀ : ℝ × ℝ → ℝ}
    {a b : ℝ × ℝ} (hac : a.1 ≤ c) (hcb : c ≤ b.1) (hab : a.2 ≤ b.2)
    (habU : Icc a (b.1 + L R, b.2) ⊆ U)
    (hE : IntegrableOn (ω.floerEnergyDensity (cutoffNeckFamily ρ L c Ks R)
      (cutoffNeckFamily ρ L c Kt R) u) (Icc a (b.1 + L R, b.2)))
    (hR : IntegrableOn (fun z ↦ ω.hamiltonianCurvature (cutoffNeckFamily ρ L c Ks R)
      (cutoffNeckFamily ρ L c Kt R) z (u z)) (Icc a (b.1 + L R, b.2)))
    (hM : ∀ z ∈ Icc a b, ∀ x,
      |ω.hamiltonianCurvature Ks Kt z x| + |ω.poissonBracket (Ks z) (Kt z) x| / 4 ≤ M₀ z)
    (hMi : IntegrableOn M₀ (Icc a b)) :
    |(∫ z in Icc a (b.1 + L R, b.2),
        ω.floerEnergyDensity (cutoffNeckFamily ρ L c Ks R) (cutoffNeckFamily ρ L c Kt R) u z) -
      ((∫ z in Icc a (b.1 + L R, b.2), (SmoothBundleForm.eval₂ ω (u z)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) +
        ((∫ s in a.1..b.1 + L R, cutoffNeckFamily ρ L c Ks R (s, a.2) (u (s, a.2))) +
          (∫ t in a.2..b.2, cutoffNeckFamily ρ L c Kt R (b.1 + L R, t) (u (b.1 + L R, t))) -
          (∫ s in a.1..b.1 + L R, cutoffNeckFamily ρ L c Ks R (s, b.2) (u (s, b.2))) -
          ∫ t in a.2..b.2, cutoffNeckFamily ρ L c Kt R (a.1, t) (u (a.1, t))))| ≤
      ∫ z in Icc a b, M₀ z := by
  have hK {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) :
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry fun w y ↦ ρ R * K w y) :=
    contMDiff_const.mul hK
  rw [cutoffNeckFamily_eq_neckStretch, cutoffNeckFamily_eq_neckStretch] at hE hR ⊢
  exact hω.abs_integral_floerEnergyDensity_neckStretch_sub_le hL
    (eventually_const_mul_eq_zero _ hKs) (eventually_const_mul_eq _ hKt) (hK hKsd) (hK hKtd) hU hu
    hac hcb hab habU hE hR
    (fun z hz x ↦ (ω.abs_hamiltonianCurvature_const_mul_le hρ z x).trans (hM z hz x)) hMi

end SmoothTwoForm

/-! ### Symplectic vector spaces

The curvature statements for a symplectic vector space are the case of the constant form
{name}`TauCeti.SymplecticForm.constSmooth`. -/

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ks Kt : ℝ × ℝ → V → ℝ} {ρ L : ℝ → ℝ} {c R : ℝ}

/-- *Curvature of the family.* If the datum is independent of $`s` near the line $`s = c` and
$`L(R) \ge 0`, the curvature of $`K_R` at {lean}`z` is the curvature of the scaled datum
$`\rho(R) K` at $`(\sigma s, t)`, namely $`\rho(R) R_K + (\rho(R) - \rho(R)^2) \{K_s, K_t\}` there.
-/
theorem hamiltonianCurvature_cutoffNeckFamily (ω : SymplecticForm V) (hL : 0 ≤ L R)
    (hKs : ∀ᶠ s in 𝓝 c, ∀ t, Ks (s, t) = Ks (c, t))
    (hKt : ∀ᶠ s in 𝓝 c, ∀ t, Kt (s, t) = Kt (c, t)) (z : ℝ × ℝ) (x : V) :
    ω.hamiltonianCurvature (cutoffNeckFamily ρ L c Ks R) (cutoffNeckFamily ρ L c Kt R) z x =
      ρ R * ω.hamiltonianCurvature Ks Kt (neckCollapse c (L R) z.1, z.2) x +
        (ρ R - ρ R ^ 2) * ω.poissonBracket (Ks (neckCollapse c (L R) z.1, z.2))
          (Kt (neckCollapse c (L R) z.1, z.2)) x := by
  simpa only [hamiltonianCurvature_constSmooth, poissonBracket_constSmooth] using
    ω.constSmooth.hamiltonianCurvature_cutoffNeckFamily hL hKs hKt z x

/-- *Uniform curvature bound for the family.* Let $`K` be cylindrical near the line $`s = c`, that
is $`K_s = 0` and $`K_t` independent of $`s` there, and let {lean}`M` bound
$`|R_K| + |\{K_s, K_t\}| / 4` pointwise over the rectangle $`[a_1, b_1] \times [a_2, b_2]`
containing that line. Then for every {lean}`R` with $`\rho(R) \in [0, 1]` and $`L(R) \ge 0`, and
every map {lean}`u`, the integrated curvature of $`K_R` along {lean}`u` over the stretched rectangle
$`[a_1, b_1 + L(R)] \times [a_2, b_2]` is at most $`\int M` over the original rectangle. -/
theorem integral_abs_hamiltonianCurvature_cutoffNeckFamily_le (ω : SymplecticForm V)
    (hρ : ρ R ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L R) (hKs : ∀ᶠ s in 𝓝 c, ∀ t, Ks (s, t) = 0)
    (hKt : ∀ᶠ s in 𝓝 c, ∀ t, Kt (s, t) = Kt (c, t)) (u : ℝ × ℝ → V) {M : ℝ × ℝ → ℝ}
    {a b : ℝ × ℝ} (hac : a.1 ≤ c) (hcb : c ≤ b.1)
    (hM : ∀ z ∈ Icc a b, ∀ x,
      |ω.hamiltonianCurvature Ks Kt z x| + |ω.poissonBracket (Ks z) (Kt z) x| / 4 ≤ M z)
    (hMi : IntegrableOn M (Icc a b)) :
    ∫ z in Icc a (b.1 + L R, b.2),
        |ω.hamiltonianCurvature (cutoffNeckFamily ρ L c Ks R) (cutoffNeckFamily ρ L c Kt R) z
          (u z)| ≤
      ∫ z in Icc a b, M z := by
  simpa only [hamiltonianCurvature_constSmooth] using
    ω.constSmooth.integral_abs_hamiltonianCurvature_cutoffNeckFamily_le hρ hL hKs hKt u hac hcb
      (fun z hz x ↦ by
        simpa only [hamiltonianCurvature_constSmooth, poissonBracket_constSmooth] using hM z hz x)
      hMi

/-- *Uniform energy estimate for the family.* Under the hypotheses of
{name}`integral_abs_hamiltonianCurvature_cutoffNeckFamily_le`, for $`C^1` data $`K` and a map
{lean}`u` that is $`C^1` near the stretched rectangle, the Floer energy of {lean}`u` for $`K_R`
differs from its symplectic area plus the boundary integral of the pulled-back one-form $`K_R(u)` by
at most $`\int M` over the original rectangle, for every {lean}`R` with $`\rho(R) \in [0, 1]` and
$`L(R) \ge 0`. -/
theorem abs_integral_floerEnergyDensity_cutoffNeckFamily_sub_le (ω : SymplecticForm V)
    (hρ : ρ R ∈ Icc (0 : ℝ) 1) (hL : 0 ≤ L R) (hKs : ∀ᶠ s in 𝓝 c, ∀ t, Ks (s, t) = 0)
    (hKt : ∀ᶠ s in 𝓝 c, ∀ t, Kt (s, t) = Kt (c, t)) (hKsd : ContDiff ℝ 1 (uncurry Ks))
    (hKtd : ContDiff ℝ 1 (uncurry Kt)) {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u U) {M : ℝ × ℝ → ℝ} {a b : ℝ × ℝ} (hac : a.1 ≤ c) (hcb : c ≤ b.1)
    (hab : a.2 ≤ b.2) (habU : Icc a (b.1 + L R, b.2) ⊆ U)
    (hM : ∀ z ∈ Icc a b, ∀ x,
      |ω.hamiltonianCurvature Ks Kt z x| + |ω.poissonBracket (Ks z) (Kt z) x| / 4 ≤ M z)
    (hMi : IntegrableOn M (Icc a b)) :
    |(∫ z in Icc a (b.1 + L R, b.2),
        ω.floerEnergyDensity (cutoffNeckFamily ρ L c Ks R) (cutoffNeckFamily ρ L c Kt R) u z) -
      ((∫ z in Icc a (b.1 + L R, b.2),
          ω (fderiv ℝ u z stdComplexLineReal) (fderiv ℝ u z stdComplexLineImag)) +
        ((∫ s in a.1..b.1 + L R, cutoffNeckFamily ρ L c Ks R (s, a.2) (u (s, a.2))) +
          (∫ t in a.2..b.2, cutoffNeckFamily ρ L c Kt R (b.1 + L R, t) (u (b.1 + L R, t))) -
          (∫ s in a.1..b.1 + L R, cutoffNeckFamily ρ L c Ks R (s, b.2) (u (s, b.2))) -
          ∫ t in a.2..b.2, cutoffNeckFamily ρ L c Kt R (a.1, t) (u (a.1, t))))| ≤
      ∫ z in Icc a b, M z := by
  rw [cutoffNeckFamily_eq_neckStretch, cutoffNeckFamily_eq_neckStretch]
  exact ω.abs_integral_floerEnergyDensity_neckStretch_sub_le hL
    (eventually_const_mul_eq_zero _ hKs) (eventually_const_mul_eq _ hKt) (contDiff_const.mul hKsd)
    (contDiff_const.mul hKtd) hU hu hac hcb hab habU
    (fun z hz x ↦ (ω.abs_hamiltonianCurvature_const_mul_le hρ z x).trans (hM z hz x)) hMi

end SymplecticForm

end TauCeti
