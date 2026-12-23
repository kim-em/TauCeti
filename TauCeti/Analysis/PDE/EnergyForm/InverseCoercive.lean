/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.EnergyForm.Garding
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalizing inverse-coercive coefficients in the $`H^1` energy form

Let $`a` be a measurable coefficient field which is uniformly elliptic on $`\Omega` in the
almost-everywhere inverse-coercive sense ({name}`TauCeti.PDE.IsUniformlyEllipticAE`) with constants
$`\lambda, \Lambda`. Dividing $`a`, together with a drift $`b` and a mass coefficient $`c`, by
$`\lambda` multiplies the energy form $`a(u, v)` on $`H^1(\Omega)` by $`\lambda^{-1}` and normalizes
the ellipticity constants to $`(1, \Lambda / \lambda)`; changing the principal part on a null set
gives a field satisfying the pointwise operator-bound predicate
{name}`TauCeti.PDE.UniformlyEllipticOn` everywhere on $`\Omega`, without changing the energy form.
This lets estimates proved for the operator-bound predicate be applied to inverse-coercive
coefficients, with constants depending only on $`\Lambda / \lambda`.

* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq`: the
  normalized field, with constants $`1` and any bound $`\mathrm{ratio}` for $`\Lambda / \lambda`,
  and the identity $`a'(u, v) = \lambda^{-1} a(u, v)`, where the lower-order coefficients $`b, c` of
  $`a` become $`\lambda^{-1} b, \lambda^{-1} c` in $`a'`.
* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq_zero`: a
  weak solution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0` is a weak
  solution of the equation with coefficients $`(a', \lambda^{-1} b, \lambda^{-1} c)` for a
  measurable field $`a'` satisfying the operator bound with constants $`1` and any bound
  $`\mathrm{ratio}` for $`\Lambda / \lambda`.
* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_nonpos` and
  {forward}`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_nonneg`: the
  same for weak subsolutions and supersolutions.
* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq_divergence`:
  a weak solution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = \partial_i F^i`
  solves the normalized equation with datum $`\lambda^{-1} F`.
* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence`:
  the same for the right-hand side $`f + \partial_i F^i`, with both data divided by $`\lambda`, and,
  in the same namespace,
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_setIntegral_sub_setIntegral_le_energyFormH1)}`exists_uniformlyEllipticOn_setIntegral_sub_setIntegral_le_energyFormH1`
  for weak supersolutions with that right-hand side.

The normalization transfers the drift-free diagonal lower bounds to inverse-coercive $`a`, for a
drift vanishing almost everywhere and almost everywhere bounds on the mass coefficient:

* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.div_mul_norm_sq_le_energyFormH1_self_of_zero_drift`:
  $`\lambda/(P^2 + 1) \|u\|^2_{H^1} \le a(u, u)` when $`c \ge 0`, under a Poincaré inequality
  $`\|u\| \le P \|\nabla u\|`;
* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.min_mul_norm_sq_le_energyFormH1_self_of_zero_drift`:
  $`\min(\lambda, \delta) \|u\|^2_{H^1} \le a(u, u)` when $`c \ge \delta`.

With lower-order terms bounded almost everywhere, $`\|b\| \le \beta` and $`|c| \le \gamma` with no
sign condition, the energy form is bounded and satisfies Gårding's inequality with the constants of
Evans, §6.2.2, Theorem 2, without normalizing $`a`:

* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.memLp_energyIntegrand`: the energy density is
  essentially bounded by $`\Lambda + \beta + \gamma`;
* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.norm_energyFormH1_le`:
  $`|a(u, v)| \le (\Lambda + \beta + \gamma) \|u\|_{H^1} \|v\|_{H^1}`, with the inverse-coercive
  $`\Lambda`;
* {forward}`TauCeti.PDE.IsUniformlyEllipticAE.garding_energyFormH1_self_norm_of_norm_le`:
  $`(\lambda/2)\|u\|^2_{H^1} - (\lambda/2 + \gamma + \beta^2/(2\lambda))\|u\|^2_{L^2} \le a(u, u)`,
  and {forward}`TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le`, the same
  bound for pointwise operator-bound ellipticity, derived from it.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}

namespace IsUniformlyEllipticAE

/-- *Normalizing an inverse-coercive coefficient field.* For a measurable field {lean}`a` which is
inverse-coercive on $`\Omega` with constants $`\lambda, \Lambda`, and any {lean}`ratio` with
$`\Lambda \le \mathrm{ratio} \cdot \lambda` (for instance $`\mathrm{ratio} = \Lambda / \lambda`),
there is a measurable field $`a'` satisfying the pointwise operator-bound predicate on $`\Omega`
with constants $`1` and {lean}`ratio` such that, for every drift $`b` and mass coefficient $`c`, the
energy form of $`a'` with the lower-order coefficients $`\lambda^{-1} b` and $`\lambda^{-1} c` is
$`\lambda^{-1}` times that of {lean}`a` with $`b` and $`c` on $`H^1(\Omega)`. So the operators with
coefficients $`(a, b, c)` and $`(a', \lambda^{-1} b, \lambda^{-1} c)` have the same weak solutions,
subsolutions and supersolutions. (The construction takes $`a'` equal to $`\lambda^{-1} a` almost
everywhere on $`\Omega`.) -/
theorem exists_uniformlyEllipticOn_energyFormH1_eq
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega)) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι → ℝ)
        (u v : W1p mu Omega 2),
        energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u v = lam⁻¹ * energyFormH1 a b c u v := by
  obtain ⟨a', haa', h'⟩ := (h.const_smul (inv_pos.2 h.pos)).exists_ae_eq_uniformlyEllipticOn
  rw [inv_mul_cancel₀ h.pos.ne', inv_mul_eq_div] at h'
  refine ⟨a', (h'.mono_set (subset_univ _)).mono_constants one_pos le_rfl
    ((div_le_iff₀ h.pos).2 hratio), (ha.const_smul lam⁻¹).congr haa', fun b c u v => ?_⟩
  rw [← energyFormH1_smul_coefficients]
  exact energyFormH1_congr_ae haa'.symm .rfl .rfl u v

/-- *Weak solutions for a normalized coefficient field.* Let {lean}`a` be measurable and
inverse-coercive on $`\Omega` with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`. A weak solution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0`, that is $`a(u, v) = 0` for every
$`v \in H^1_0(\Omega)`, is also a weak solution of the equation with drift $`\lambda^{-1} b` and
mass coefficient $`\lambda^{-1} c` for a measurable field $`a'` satisfying the pointwise
operator-bound predicate on $`\Omega` with constants $`1` and {lean}`ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_eq_zero
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2,
        energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) = 0 := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  exact ⟨a', h', ha', fun v => by rw [heq, hu v, mul_zero]⟩

/-- *Weak subsolutions for a normalized coefficient field.* Let {lean}`a` be measurable and
inverse-coercive on $`\Omega` with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`. A weak subsolution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \le 0`, that is $`a(u, v) \le 0` for
every nonnegative $`v \in H^1_0(\Omega)`, is also a weak subsolution of the equation with drift
$`\lambda^{-1} b` and mass coefficient $`\lambda^{-1} c` for a measurable field $`a'` satisfying the
pointwise operator-bound predicate on $`\Omega` with constants $`1` and {lean}`ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_nonpos
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) ≤ 0 := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  exact ⟨a', h', ha', fun v hv => by
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h.pos.le) (hu v hv)⟩

/-- *Weak supersolutions for a normalized coefficient field.* Let {lean}`a` be measurable and
inverse-coercive on $`\Omega` with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`. A weak supersolution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \ge 0`, that is $`a(u, v) \ge 0` for
every nonnegative $`v \in H^1_0(\Omega)`, is also a weak supersolution of the equation with drift
$`\lambda^{-1} b` and mass coefficient $`\lambda^{-1} c` for a measurable field $`a'` satisfying the
pointwise operator-bound predicate on $`\Omega` with constants $`1` and {lean}`ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_nonneg
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2)) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  exact ⟨a', h', ha', fun v hv => by
    rw [heq]
    exact mul_nonneg (inv_nonneg.2 h.pos.le) (hu v hv)⟩

/-- *Divergence-form equations for a normalized coefficient field.* Let {lean}`a` be measurable and
inverse-coercive on $`\Omega` with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`. A weak solution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = \partial_i F^i`, that is
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in H^1_0(\Omega)`, is a weak
solution of
$`-\partial_i(a'^{ij} \partial_j u) + \lambda^{-1} b^i \partial_i u + \lambda^{-1} c u = \partial_i(\lambda^{-1} F)^i`
for a measurable field $`a'` satisfying the pointwise operator-bound predicate on $`\Omega` with
constants $`1` and {lean}`ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_eq_divergence
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) =
        -∫ x in Omega, ⟪lam⁻¹ • F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  refine ⟨a', h', ha', fun v => ?_⟩
  simp only [heq, hu v, inner_smul_left, RCLike.conj_to_real, integral_const_mul, mul_neg]

/-- *Weak solutions with a right-hand side for a normalized coefficient field.* Let {lean}`a` be
measurable and inverse-coercive on $`\Omega` with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`. A weak solution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = f + \partial_i F^i`, that is
$`a(u, v) = \int_\Omega f v - \int_\Omega \langle F, \nabla v \rangle` for every
$`v \in H^1_0(\Omega)`, is a weak solution of
$`-\partial_i(a'^{ij} \partial_j u) + \lambda^{-1} b^i \partial_i u + \lambda^{-1} c u = \lambda^{-1} f + \partial_i(\lambda^{-1} F^i)`
for a measurable field $`a'` satisfying the pointwise operator-bound predicate on $`\Omega` with
constants $`1` and {lean}`ratio`. -/
theorem exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
        ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2, energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) =
        ∫ x in Omega, (lam⁻¹ • f) x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪(lam⁻¹ • F) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  refine ⟨a', h', ha', fun v => ?_⟩
  simp only [heq, hu v, Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc,
    integral_const_mul, mul_sub]

/-- *Weak supersolutions with a right-hand side for a normalized coefficient field.* Let {lean}`a`
be measurable and inverse-coercive on $`\Omega` with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`. A weak supersolution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \ge f + \partial_i F^i`, that is
$`\int_\Omega f v - \int_\Omega \langle F, \nabla v \rangle \le a(u, v)` for every nonnegative
$`v \in H^1_0(\Omega)`, is a weak supersolution of
$`-\partial_i(a'^{ij} \partial_j u) + \lambda^{-1} b^i \partial_i u + \lambda^{-1} c u \ge \lambda^{-1} f + \partial_i(\lambda^{-1} F^i)`
for a measurable field $`a'` satisfying the pointwise operator-bound predicate on $`\Omega` with
constants $`1` and {lean}`ratio`. -/
theorem exists_uniformlyEllipticOn_setIntegral_sub_setIntegral_le_energyFormH1
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam) {ratio : ℝ}
    (hratio : Lam ≤ ratio * lam) (ha : AEStronglyMeasurable a (mu.restrict Omega))
    {u : W1p mu Omega 2} {f : EuclideanSpace ℝ ι → ℝ}
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu ≤
            energyFormH1 a b c u (v : W1p mu Omega 2)) :
    ∃ a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ,
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a' 1 ratio ∧
      AEStronglyMeasurable a' (mu.restrict Omega) ∧
      ∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, (lam⁻¹ • f) x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪(lam⁻¹ • F) x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu ≤
              energyFormH1 a' (lam⁻¹ • b) (lam⁻¹ • c) u (v : W1p mu Omega 2) := by
  obtain ⟨a', h', ha', heq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq hratio ha
  refine ⟨a', h', ha', fun v hv => ?_⟩
  simp only [heq, Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_assoc, integral_const_mul,
    ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hu v hv) (inv_nonneg.2 h.pos.le)

/-! ## Diagonal lower bounds without drift -/

/-- The drift-free energy dominates the Dirichlet energy:
$`\lambda \|\nabla u\|^2_{L^2} \le a(u, u)` for every $`u \in H^1(\Omega)`, under the hypotheses of
the two bounds below. -/
private theorem mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) (u : W1p mu Omega 2) :
    lam * ‖W1p.gradient u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  -- Normalize `a` to a pointwise uniformly elliptic field `a'` with constant `1` and
  -- `a'(u, v) = λ⁻¹ a(u, v)`.
  obtain ⟨a', ha', ha'm, ha'eq⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq
    (ratio := Lam / lam) (by rw [div_mul_cancel₀ _ h.pos.ne']) ha
  have hgrad := ha'.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (b := 0) (c := 0)
    (gamma := 0) ha'm aestronglyMeasurable_const (fun _ _ => rfl) (fun _ _ => by simp)
    (fun _ _ => le_rfl) u
  have h0 := ha'eq 0 0 u u
  rw [smul_zero, smul_zero] at h0
  rw [h0, one_mul, ← energyFormH1_congr_ae .rfl hb .rfl u u] at hgrad
  calc lam * ‖W1p.gradient u‖ ^ 2 ≤ lam * (lam⁻¹ * energyFormH1 a b 0 u u) :=
        mul_le_mul_of_nonneg_left hgrad h.pos.le
    _ = energyFormH1 a b 0 u u := mul_inv_cancel_left₀ h.pos.ne' _
    _ ≤ energyFormH1 a b c u u :=
        energyFormH1_le_energyFormH1_of_mass_nonneg_ae hcoeff hc hc_nonneg u

/-- *An $`H^1`-norm lower bound from a Poincaré inequality, for an inverse-coercive principal
coefficient.* For a measurable inverse-coercive principal coefficient {lean}`a` with lower constant
$`\lambda`, a drift vanishing almost everywhere on $`\Omega` and an essentially bounded mass
coefficient $`c \ge 0` almost everywhere on $`\Omega`, if $`\|u\|_{L^2} \le P \|\nabla u\|_{L^2}`,
then

$`\lambda/(P^2 + 1) \cdot \|u\|^2_{H^1} \le a(u, u)`. -/
theorem div_mul_norm_sq_le_energyFormH1_self_of_zero_drift {P : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0)
    (hc_nonneg : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x) {u : W1p mu Omega 2}
    (hu : ‖W1p.value u‖ ≤ P * ‖W1p.gradient u‖) :
    lam / (P ^ 2 + 1) * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  have key := h.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift ha hcoeff hc hb
    hc_nonneg u
  simpa using W1p.mul_norm_sq_le_of_gradient_sub_value_bound (P := P) (by simpa using h.pos.le)
    (A := lam) (B := 0) (by simpa using key) hu

/-- *An $`H^1`-norm lower bound from a mass floor, for an inverse-coercive principal coefficient.*
For a measurable inverse-coercive principal coefficient {lean}`a` with lower constant $`\lambda`, a
drift vanishing almost everywhere on $`\Omega` and an essentially bounded mass coefficient with
$`\delta \le c` almost everywhere on $`\Omega`,

$`\min(\lambda, \delta) \cdot \|u\|^2_{H^1} \le a(u, u)`

for every $`u \in H^1(\Omega)`: the ellipticity floor controls the gradient and the mass floor
controls the value. For $`\delta > 0` this is coercivity on all of $`H^1(\Omega)`, with no Poincaré
inequality and no boundary condition. -/
theorem min_mul_norm_sq_le_energyFormH1_self_of_zero_drift {delta : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega))
    (hc : MemLp c ⊤ (mu.restrict Omega)) (hb : b =ᵐ[mu.restrict Omega] 0)
    (hc_lower : ∀ᵐ x ∂mu.restrict Omega, delta ≤ c x) (u : W1p mu Omega 2) :
    min lam delta * ‖u‖ ^ 2 ≤ energyFormH1 a b c u u := by
  -- Split off the mass floor: `a(u, u) = a_{c - δ}(u, u) + δ ‖u‖²_{L²}`, where the shifted mass
  -- `c - δ` is nonnegative almost everywhere, so the shifted form dominates `λ ‖∇u‖²`.
  have hgrad := h.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift ha
    (memLp_energyIntegrand_mass_sub_const hcoeff delta) (hc.sub (memLp_top_const delta)) hb
    (hc_lower.mono fun x hx => sub_nonneg.2 hx) u
  rw [energyFormH1_mass_sub_const hcoeff delta, real_inner_self_eq_norm_sq] at hgrad
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  nlinarith [min_le_left lam delta, min_le_right lam delta, sq_nonneg ‖W1p.value u‖,
    sq_nonneg ‖W1p.gradient u‖]

/-! ### Boundedness and Gårding's inequality with lower-order terms -/

variable {beta gamma : ℝ}

omit [mu.IsAddHaarMeasure] in
/-- *Inverse-coercive coefficients have an essentially bounded energy density.* For a measurable
inverse-coercive principal coefficient {lean}`a` with upper constant $`\Lambda` and measurable
lower-order coefficients with $`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere on
$`\Omega`, the pointwise energy forms are bounded by $`\Lambda + \beta + \gamma` almost everywhere
on $`\Omega`. -/
theorem memLp_energyIntegrand
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) :
    MemLp (fun x => energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) :=
  memLp_energyIntegrand_of_ae_bounds (h.pos.le.trans h.le) ha hb hc h.ae_upper_bound hb_bound
    hc_bound

/-- *Boundedness of the energy form for inverse-coercive coefficients.* For an inverse-coercive
principal coefficient with upper constant $`\Lambda` and lower-order coefficients with
$`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere on $`\Omega`,

$`|a(u, v)| \le (\Lambda + \beta + \gamma) \|u\|_{H^1} \|v\|_{H^1}`

for all $`u, v \in H^1(\Omega)`. The constant is the inverse-coercive $`\Lambda` itself, through the
mixed bound $`|\eta \cdot a(x) \xi| \le \Lambda \|\eta\| \|\xi\|`
({name}`TauCeti.PDE.IsUniformlyEllipticAE.ae_upper_bound`). -/
theorem norm_energyFormH1_le
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) (u v : W1p mu Omega 2) :
    ‖energyFormH1 a b c u v‖ ≤ (Lam + beta + gamma) * (‖u‖ * ‖v‖) :=
  norm_energyFormH1_le_of_bounds (h.pos.le.trans h.le) h.ae_upper_bound hb_bound hc_bound u v

/-- *Gårding's inequality for inverse-coercive coefficients.* For a measurable inverse-coercive
principal coefficient {lean}`a` with lower constant $`\lambda`, not necessarily symmetric, and
measurable lower-order coefficients with $`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere
on $`\Omega`, of either sign,

$`(\lambda/2)\|u\|^2_{H^1} - (\lambda/2 + \gamma + \beta^2/(2\lambda))\|u\|^2_{L^2} \le a(u, u)`

for every $`u \in H^1(\Omega)`, in particular on $`H^1_0(\Omega)`. The lower constant enters through
$`\lambda\|\xi\|^2 \le \xi \cdot a(x) \xi` alone; the upper constant only makes the energy density
bounded. -/
theorem garding_energyFormH1_self_norm_of_norm_le
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta)
    (hc_bound : ∀ᵐ x ∂mu.restrict Omega, ‖c x‖ ≤ gamma) (u : W1p mu Omega 2) :
    lam / 2 * ‖u‖ ^ 2 - (lam / 2 + gamma + beta ^ 2 / (2 * lam)) * ‖W1p.value u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  have key := garding_energyFormH1_self_of_mass_lower_bound_with_parameter (delta := -gamma)
    (h.memLp_energyIntegrand ha hb hc hb_bound hc_bound) (h.ae_bounds.mono fun _ hx => hx.1)
    hb_bound (hc_bound.mono fun _ hx => neg_le_of_abs_le ((Real.norm_eq_abs _).symm.trans_le hx))
    (half_pos h.pos) u
  have hconst : beta ^ 2 / (4 * (lam / 2)) = beta ^ 2 / (2 * lam) := by ring
  rw [hconst] at key
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  linarith

end IsUniformlyEllipticAE

/-- *Gårding's inequality in $`H^1`-norm form, without a sign condition on {lean}`c`.* For a
uniformly elliptic principal coefficient with lower constant $`\lambda` and a mass coefficient
bounded by $`\gamma`, of either sign,

$`(\lambda/2)\|u\|^2_{H^1} - (\lambda/2 + \gamma + \beta^2/2\lambda)\|u\|^2_{L^2} \le a(u,u)`.

This is the inverse-coercive version
{name}`TauCeti.PDE.IsUniformlyEllipticAE.garding_energyFormH1_self_norm_of_norm_le`, whose constants
do not involve the upper ellipticity constant. -/
theorem UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) (u : W1p mu Omega 2) :
    lam / 2 * ‖u‖ ^ 2 - (lam / 2 + gamma + beta ^ 2 / (2 * lam)) * ‖W1p.value u‖ ^ 2
      ≤ energyFormH1 a b c u u := by
  have hΩ := Omega.isOpen.measurableSet
  have hAE := h.isUniformlyEllipticAE (mu := mu) hΩ.nullMeasurableSet
  exact hAE.garding_energyFormH1_self_norm_of_norm_le ha hb hc
    ((ae_restrict_mem hΩ).mono hb_bound) ((ae_restrict_mem hΩ).mono hc_bound) u

end TauCeti.PDE
